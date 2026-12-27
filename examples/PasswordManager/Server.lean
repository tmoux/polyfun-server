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
2. Stateless `publicRoutes` (`GET /health`, `POST /register`) via `httpServer` and
   `ApiGroup.toPFunctorHandler`.
3. Stateful `vaultRoutes` (`auth`, `entries`, `lifecycle`) compiled with `compile`,
   `bearerServerMiddleware` (`TokenTextCodec.keyedToken`), and `AuthInfra` (key-rotating
   HMAC-SHA256 `vaultSealer`, SQLite `nullifierHandler` & `issueHandler`, wall-clock seconds).
4. Mounted together via `mountPublicAndSession` with `cfg.bearer`.
5. Wrapped in outer `httpThrottle` backed by bounded, evicting `mkConcurrentFixedWindow`
   (exempting `/health`, charging higher weight on auth endpoints, extracting client IPs via
   `extractClientIp`, and returning `429 Too Many Requests` with RFC 9110 `Retry-After`
   delta-seconds).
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
  /-- HMAC-SHA256 signing key ring supporting zero-downtime `kid` rotation. -/
  keyRing : KeyRing
  /-- Session token time-to-live in seconds (defaults to 1 hour). -/
  tokenTtlSeconds : Nat := 3600
  /-- Maximum rate-limit units per window per client IP. -/
  rateLimitPerWindow : Nat := 120
  /-- Cost charged for KDF/auth endpoints (`/register`, `/auth/login`, `/auth/mfa`,
  `/vault/unlock`, `/vault/step-up`). -/
  authRequestCost : Nat := 10
  /-- Rate-limit window duration in milliseconds (defaults to 60 seconds). -/
  rateLimitWindowMs : Nat := 60000
  /-- Maximum distinct client IP keys tracked concurrently by the rate limiter. -/
  maxRateLimitKeys : Nat := defaultMaxLimiterKeys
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

/-- Named public API handlers backed by `VaultStore`. -/
def publicHandlers (store : VaultStore) : ApiGroup.Server IO publicRoutes :=
  { health := (pure (PlainText.mk "ok") : IO PlainText)
    register := store.registerUser }

/-- Named stateful vault session handlers backed by `VaultStore`. -/
def vaultHandlers (store : VaultStore) (wallClockSec : IO Nat) :
    ApiGroup.Server IO vaultRoutes :=
  { auth :=
      { login := fun req ↦ do
          if (← store.verifyUserPassword req.username req.masterPassword) then
            pure (.ok ⟨req.username, true⟩)
          else
            pure (.error .invalidCredentials)
        mfa := fun (uid, _attemptsLeft) req ↦ do
          let now ← wallClockSec
          if (← store.verifyUserMfa uid req.code (now / 30)) then
            pure (.ok ⟨uid⟩)
          else
            pure (.error .invalidMfa)
        logout := fun _uid ↦ (pure () : IO Unit) }
    entries :=
      { list := store.listEntries
        create := store.createEntry
        get := store.getEntry
        update := store.updateEntry
        delete := store.deleteEntry }
    lifecycle :=
      { lock := fun _uid ↦ (pure () : IO Unit)
        unlock := verifyUnlock store
        stepUp := verifyUnlock store
        exportVault := store.exportVault } }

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
    (httpServer publicApi).apply (ApiGroup.toPFunctorHandler (publicHandlers store))
  let sealer := vaultSealer cfg.keyRing
  let infra : AuthInfra IO SessionState Nat Nat KeyedToken (SealError DecodeError) := {
    clock := ⟨fun _ ↦ cfg.wallClockSec⟩
    nullifier := store.nullifierHandler
    issue := store.issueHandler sealer
    verify := ⟨fun tok ↦ pure (sealer.verify tok)⟩
  }
  let authBackend := infra.withServer (ApiGroup.toServer (vaultHandlers store cfg.wallClockSec))
  let authCfg : AuthConfig SessionState Nat := AuthConfig.ofTtl fun
    | .mfaPending _ _ => some (min cfg.tokenTtlSeconds 300)
    | .stepUp _ => some (min cfg.tokenTtlSeconds 120)
    | .closed => some 60
    | _ => some cfg.tokenTtlSeconds
  let sessionHandler : Handler IO (HttpWire HttpBody) :=
    ((bearerServerMiddleware vaultApi cfg.bearer TokenTextCodec.keyedToken).andThen
      (compile authCfg vaultCodec)).apply authBackend
  let mounted : Handler IO (HttpWire HttpBody) :=
    mountPublicAndSession publicApi vaultApi pubHandler sessionHandler cfg.bearer
  let windowMs := max 1 cfg.rateLimitWindowMs
  let windowCfg : FixedWindowConfig Nat Nat := {
    limit := cfg.rateLimitPerWindow
    windowOf := fun t ↦ t / windowMs
    windowEnd := fun w ↦ (w + 1) * windowMs
  }
  let limiter ← mkConcurrentFixedWindow windowCfg cfg.monoClockMs delaySecondsFromMillis
    cfg.maxRateLimitKeys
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
