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
3. Stateful `vaultApi` compiled with `compile` + `bearerServerMiddleware` + `mkServerBackend`
   (HMAC-SHA256 `vaultSealer`, SQLite `nullifierHandler` & `issueHandler`, wall-clock seconds).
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

/-- Public API handler backed by `VaultStore`. -/
def publicHandlers (store : VaultStore) : publicApi.ServerT IO :=
  ⟨(pure (PlainText.mk "ok") : IO PlainText),
   fun req ↦ store.registerUser req⟩

/-- Stateful vault session handlers backed by `VaultStore` and `wallClockSec`. -/
def vaultHandlers (store : VaultStore) (wallClockSec : IO Nat) : vaultApi.ServerT IO :=
  ⟨-- POST /auth/login
   fun req ↦ do
     if (← store.verifyUserPassword req.username req.masterPassword) then
       pure (.ok ⟨req.username, true⟩)
     else
       pure (.error .invalidCredentials),
   ⟨-- POST /auth/mfa
    fun (uid, _attemptsLeft) req ↦ do
      let now ← wallClockSec
      if (← store.verifyUserMfa uid req.code (now / 30)) then
        pure (.ok ⟨uid⟩)
      else
        pure (.error .invalidMfa),
    ⟨-- GET /vault/entries
     fun uid ↦ store.listEntries uid,
     ⟨-- POST /vault/entries
      fun uid req ↦ store.createEntry uid req,
      ⟨-- GET /vault/entries/:id
       fun uid entryId ↦ store.getEntry uid entryId,
       ⟨-- PUT /vault/entries/:id
        fun uid entryId req ↦ store.updateEntry uid entryId req,
        ⟨-- DELETE /vault/entries/:id
         fun uid entryId ↦ store.deleteEntry uid entryId,
         ⟨-- POST /vault/lock
          fun _uid ↦ (pure () : IO Unit),
          ⟨-- POST /vault/unlock
           fun uid req ↦ do
             if (← store.verifyUserPassword uid req.masterPassword) then
               pure (.ok ())
             else
               pure (.error .invalidCredentials),
           ⟨-- POST /vault/step-up
            fun uid req ↦ do
              if (← store.verifyUserPassword uid req.masterPassword) then
                pure (.ok ())
              else
                pure (.error .invalidCredentials),
            ⟨-- POST /vault/export
             fun uid ↦ store.exportVault uid,
             -- POST /auth/logout
             fun _uid ↦ (pure () : IO Unit)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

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
