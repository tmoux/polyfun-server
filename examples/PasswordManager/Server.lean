module

public import PolyFunServer.Http
public import PolyFunServer.Auth.Http
public import PolyFunServer.Throttle.Http
public import PasswordManager.Store
public import PasswordManager.Proofs

/-!
# Password manager HTTP server assembly

Composes all layers of `polyfun-server` into a runnable concurrent HTTP/1.1 service:
1. Persistent SQLite `VaultStore` (`users`, `vault_entries`, `spent_nullifiers`, `token_counter`),
   pruning expired nullifiers on startup.
2. Stateless `publicApi` (`GET /health`, `POST /register`) via `httpServer`.
3. Stateful `vaultApi` (`authApi :<|> entriesApi :<|> vaultLifecycleApi`) compiled with `compile` +
   `bearerServerMiddleware` + `mkServerBackend` (HMAC-SHA256 `vaultSealer`, SQLite
   `nullifierHandler` & `issueHandler`, wall-clock seconds).
4. Mounted together via `mountPublicAndSession`.
5. Wrapped in outer `httpThrottle` backed by `mkConcurrentFixedWindow` (exempting `/health`,
   charging higher weight on auth endpoints, extracting client IPs via `extractClientIp`, and
   returning `429 Too Many Requests` with RFC 9110 `Retry-After` delta-seconds).
6. Served over TCP via `PolyFunServer.Http.serveBlocking` / `withServer`.
-/

@[expose] public section

namespace PasswordManager

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Throttle PolyFunServer.Http
open scoped PolyFunServer.Api.Notation

/-- Runtime configuration for the password manager HTTP server. -/
structure VaultServerConfig where
  /-- Underlying TCP/HTTP server configuration. -/
  http : ServerConfig := {}
  /-- Path to the persistent SQLite database file. -/
  dbPath : System.FilePath := "vault.db"
  /-- HMAC-SHA256 signing secret for session tokens. -/
  signingSecret : ByteArray
  /-- Session token time-to-live in seconds (defaults to 1 hour). -/
  tokenTtlSeconds : Nat := 3600
  /-- Maximum rate-limit units per window per client IP. -/
  rateLimitPerWindow : Nat := 120
  /-- Cost charged for KDF/auth endpoints (`/register`, `/auth/login`, `/auth/mfa`,
  `/vault/unlock`, `/vault/step-up`). -/
  authRequestCost : Nat := 10
  /-- Rate-limit window duration in milliseconds (defaults to 60 seconds). -/
  rateLimitWindowMs : Nat := 60000
  /-- Wall-clock seconds provider for token expiry and MFA time steps. -/
  wallClockSec : IO Nat := systemSecondsClock
  /-- Monotonic millisecond clock for rate limiting. -/
  monoClockMs : IO Nat := monotonicMillisClock
  /-- Bearer header transport configuration. -/
  bearer : BearerConfig := {}

/-- Verify `req.masterPassword` for `uid`, returning `.error .invalidCredentials` on mismatch. -/
def verifyUnlock (store : VaultStore) (uid : String) (req : UnlockReq) :
    IO (Except VaultError Unit) := do
  if (← store.verifyUserPassword uid req.masterPassword) then
    pure (.ok ())
  else
    pure (.error .invalidCredentials)

/-- Public API handlers backed by `VaultStore`. -/
def publicHandlers (store : VaultStore) : publicApi.ServerT IO :=
  (pure (PlainText.mk "ok") : IO PlainText)
    :<|> store.registerUser

/-- Authentication sub-API handlers (`login`, `mfa`, `logout`). -/
def authHandlers (store : VaultStore) (wallClockSec : IO Nat) : authApi.ServerT IO :=
  -- POST /auth/login
  (fun req ↦ do
    if (← store.verifyUserPassword req.username req.masterPassword) then
      pure (.ok ⟨req.username, true⟩)
    else
      pure (.error .invalidCredentials))
  :<|>
  -- POST /auth/mfa
  (fun (uid, _attemptsLeft) req ↦ do
    let now ← wallClockSec
    if (← store.verifyUserMfa uid req.code (now / 30)) then
      pure (.ok ⟨uid⟩)
    else
      pure (.error .invalidMfa))
  :<|>
  -- POST /auth/logout
  (fun _uid ↦ (pure () : IO Unit))

/-- Vault entries CRUD sub-API handlers (`list`, `create`, `get`, `update`, `delete`). -/
def entriesHandlers (store : VaultStore) : entriesApi.ServerT IO :=
  store.listEntries
    :<|> store.createEntry
    :<|> store.getEntry
    :<|> store.updateEntry
    :<|> store.deleteEntry

/-- Vault lifecycle sub-API handlers (`lock`, `unlock`, `step-up`, `export`). -/
def vaultLifecycleHandlers (store : VaultStore) : vaultLifecycleApi.ServerT IO :=
  (fun _uid ↦ (pure () : IO Unit))
    :<|> verifyUnlock store
    :<|> verifyUnlock store
    :<|> store.exportVault

/-- Stateful vault session handlers composed from the three sub-API handler groups. -/
def vaultHandlers (store : VaultStore) (wallClockSec : IO Nat) : vaultApi.ServerT IO :=
  authHandlers store wallClockSec
    :<|> entriesHandlers store
    :<|> vaultLifecycleHandlers store

/-- Classify per-request rate-limit cost: authentication/KDF endpoints cost `authCost`, all other
keyed endpoints cost `1`. -/
def requestRateCost (authCost : Nat) (req : HttpRequest HttpBody) : Nat :=
  match req.path with
  | ["register"] | ["auth", "login"] | ["auth", "mfa"]
  | ["vault", "unlock"] | ["vault", "step-up"] => authCost
  | _ => 1

/-- Build the full HTTP `Handler IO (HttpWire HttpBody)` for the password manager from an open
`VaultStore` and `VaultServerConfig`. -/
def buildVaultHandler (store : VaultStore) (cfg : VaultServerConfig) :
    IO (Handler IO (HttpWire HttpBody)) := do
  let nowSec ← cfg.wallClockSec
  let _ ← store.pruneExpiredNullifiers nowSec
  let pubHandler : Handler IO (HttpWire HttpBody) :=
    (httpServer publicApi).apply (publicHandlers store).toPFunctorHandler
  let sealer := vaultSealer cfg.signingSecret
  let appSrv : vaultProto.Server IO := (vaultHandlers store cfg.wallClockSec).toServer
  let authBackend := mkServerBackend
    (WithCtx.ignoring (Option (TokenClaims SessionState Nat Nat)) appSrv)
    ⟨fun _ ↦ cfg.wallClockSec⟩
    store.nullifierHandler
    (store.issueHandler sealer)
    ⟨fun tok ↦ pure (sealer.verify tok)⟩
  let authCfg : AuthConfig SessionState Nat := AuthConfig.ofTtl fun
    | .mfaPending _ _ => some (min cfg.tokenTtlSeconds 300)
    | .stepUp _ => some (min cfg.tokenTtlSeconds 120)
    | .closed => some 60
    | _ => some cfg.tokenTtlSeconds
  let sessionHandler : Handler IO (HttpWire HttpBody) :=
    ((bearerServerMiddleware vaultApi cfg.bearer TokenTextCodec.sealedToken).andThen
      (compile authCfg vaultCodec)).apply authBackend
  let mounted : Handler IO (HttpWire HttpBody) :=
    mountPublicAndSession publicApi vaultApi pubHandler sessionHandler
  let windowMs := max 1 cfg.rateLimitWindowMs
  let windowCfg : FixedWindowConfig Nat Nat := {
    limit := cfg.rateLimitPerWindow
    windowOf := fun t ↦ t / windowMs
    windowEnd := fun w ↦ (w + 1) * windowMs
  }
  let limiter ← mkConcurrentFixedWindow windowCfg cfg.monoClockMs delaySecondsFromMillis
  let throttleCfg : HttpThrottleConfig String Nat := {
    key := fun req ↦
      if req.method == .get && req.path == ["health"] then none
      else some (extractClientIp req.remoteAddr)
    cost := requestRateCost cfg.authRequestCost
    retryAfterHeader := fun delaySec ↦ toString (max 1 delaySec)
    message := "Rate limit exceeded"
  }
  pure ((httpThrottle throttleCfg).apply (Handler.sum mounted limiter))

/-- Open `cfg.dbPath`, construct the password manager handler, and serve until shutdown. -/
def serveVault (cfg : VaultServerConfig) : IO Unit := do
  let store ← VaultStore.openDb cfg.dbPath
  let handler ← buildVaultHandler store cfg
  serveBlocking cfg.http handler

/-- Open `cfg.dbPath`, start the password manager server, run `action`, and always shut down
cleanly before returning. -/
def withVaultServer {α : Type} (cfg : VaultServerConfig)
    (action : Std.Http.Server → IO α) : IO α := do
  let store ← VaultStore.openDb cfg.dbPath
  let handler ← buildVaultHandler store cfg
  withServer cfg.http handler action

end PasswordManager
