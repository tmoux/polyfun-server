module

public import PolyFunServer.Http
public import PolyFunServer.Auth.Http
public import PolyFunServer.Throttle.Http
public import PasswordManager.Store
public import PasswordManager.Proofs

/-!
# Password manager HTTP server assembly

Separates pure configuration/policies, application handlers, infrastructure backends, and each
HTTP middleware layer so `buildVaultHandler` reads as a direct composition of layers:

1. **Configuration & policies** (`VaultServerConfig`, `vaultAuthConfig`, `requestRateCost`,
   `vaultWindowConfig`, `vaultThrottleConfig`).
2. **Application handlers** (`verifyUnlock`, `publicHandlers`, `vaultHandlers`).
3. **Infrastructure backends** (`vaultAuthInfra`, `mkVaultRateLimiter`).
4. **HTTP middleware layers** (innermost to outermost):
   - Layer 1 — `publicHttpHandler`: stateless public routes (`GET /health`, `POST /register`).
   - Layer 2 — `sessionHttpHandler`: bearer token transport + session compilation over
     `vaultAuthInfra`.
   - Layer 3 — `mountedHttpHandler`: `mountPublicAndSession` combining layers 1 and 2.
   - Layer 4 — `withVaultThrottle`: outer per-IP weighted `httpThrottle` (`429 Retry-After`).
5. **Assembly & lifecycle** (`buildVaultHandler`, `serveVault`, `withVaultServer`).
-/

@[expose] public section

namespace PasswordManager

open PFunctor PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Throttle PolyFunServer.Http

/-! ## Configuration and policies -/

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

/-- Per-state token time-to-live policy (`mfaPending` capped at 5 min, `stepUp` at 2 min,
`closed` at 1 min, all other states use `tokenTtlSeconds`). -/
def vaultAuthConfig (tokenTtlSeconds : Nat) : AuthConfig SessionState Nat :=
  AuthConfig.ofTtl fun
    | .mfaPending _ _ => some (min tokenTtlSeconds 300)
    | .stepUp _ => some (min tokenTtlSeconds 120)
    | .closed => some 60
    | _ => some tokenTtlSeconds

/-- Classify per-request rate-limit cost: authentication/KDF endpoints cost `authCost`, all other
keyed endpoints cost `1`. -/
def requestRateCost (authCost : Nat) (req : HttpRequest HttpBody) : Nat :=
  match req.path with
  | ["register"] | ["auth", "login"] | ["auth", "mfa"]
  | ["vault", "unlock"] | ["vault", "step-up"] => authCost
  | _ => 1

/-- Fixed-window configuration for `limit` units per `windowMs` milliseconds (clamped to at least
`1` ms). -/
def vaultWindowConfig (limit windowMs : Nat) : FixedWindowConfig Nat Nat :=
  let window := max 1 windowMs
  { limit := limit
    windowOf := fun t ↦ t / window
    windowEnd := fun w ↦ (w + 1) * window }

/-- Outer HTTP throttling policy: exempts `GET /health`, keys all other requests by client IP,
charges `requestRateCost authCost`, and formats RFC 9110 `Retry-After` delta-seconds. -/
def vaultThrottleConfig (authCost : Nat) : HttpThrottleConfig String Nat :=
  { key := fun req ↦
      if req.method == .get && req.path == ["health"] then none
      else some (extractClientIp req.remoteAddr)
    cost := requestRateCost authCost
    retryAfterHeader := fun delaySec ↦ toString (max 1 delaySec)
    message := "Rate limit exceeded" }

/-! ## Application handlers -/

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

/-! ## Infrastructure backends -/

/-- Assemble the authentication effect handlers (`clock`, SQLite `nullifier` & `issue`, and
key-rotating `vaultSealer` verification) for `Auth.compile`. -/
def vaultAuthInfra (store : VaultStore) (keyRing : KeyRing) (wallClockSec : IO Nat) :
    AuthInfra IO SessionState Nat Nat KeyedToken (SealError DecodeError) :=
  let sealer := vaultSealer keyRing
  { clock := ⟨fun _ ↦ wallClockSec⟩
    nullifier := store.nullifierHandler
    issue := store.issueHandler sealer
    verify := ⟨fun tok ↦ pure (sealer.verify tok)⟩ }

/-- Allocate a thread-safe, bounded, evicting fixed-window rate limiter for the vault server. -/
def mkVaultRateLimiter (windowCfg : FixedWindowConfig Nat Nat) (monoClockMs : IO Nat)
    (maxKeys : Nat := defaultMaxLimiterKeys) :
    IO (Handler IO (RateLimitE String Nat)) :=
  mkConcurrentFixedWindow windowCfg monoClockMs delaySecondsFromMillis maxKeys

/-! ## HTTP middleware layers (innermost to outermost) -/

/-- **Layer 1 (public routes):** Stateless HTTP handler for `publicApi` (`GET /health`,
`POST /register`). -/
def publicHttpHandler (store : VaultStore) : Handler IO (HttpWire HttpBody) :=
  (httpServer publicApi).apply (ApiGroup.toPFunctorHandler (publicHandlers store))

/-- **Layer 2 (session routes):** Stateful `vaultApi` wrapped in `Auth.compile` and
`bearerServerMiddleware` (`TokenTextCodec.keyedTokenBounded`), backed by `vaultAuthInfra`. -/
def sessionHttpHandler (store : VaultStore) (keyRing : KeyRing) (wallClockSec : IO Nat)
    (tokenTtlSeconds : Nat) (bearer : BearerConfig := {}) :
    Handler IO (HttpWire HttpBody) :=
  let app := ApiGroup.toServer (vaultHandlers store wallClockSec)
  let backend := (vaultAuthInfra store keyRing wallClockSec).withServer app
  let middleware :=
    (bearerServerMiddleware vaultApi bearer (TokenTextCodec.keyedTokenBounded)).andThen
      (compile (vaultAuthConfig tokenTtlSeconds) vaultCodec)
  middleware.apply backend

/-- **Layer 3 (route mounting):** Dispatches public routes to `publicHandler` and all other
routes (plus merged `405 Allow` responses) to `sessionHandler`. -/
def mountedHttpHandler (publicHandler sessionHandler : Handler IO (HttpWire HttpBody))
    (bearer : BearerConfig := {}) : Handler IO (HttpWire HttpBody) :=
  mountPublicAndSession publicApi vaultApi publicHandler sessionHandler bearer

/-- **Layer 4 (rate limiting):** Wraps an inner HTTP handler with outer per-IP weighted
`httpThrottle` backed by `limiter`. -/
def withVaultThrottle (authCost : Nat) (limiter : Handler IO (RateLimitE String Nat))
    (inner : Handler IO (HttpWire HttpBody)) : Handler IO (HttpWire HttpBody) :=
  (httpThrottle (vaultThrottleConfig authCost)).apply (Handler.sum inner limiter)

/-! ## Server assembly and lifecycle -/

/-- Build the full HTTP `Handler IO (HttpWire HttpBody)` for the password manager from an open
`VaultStore` and `VaultServerConfig`: prunes expired nullifiers on startup, allocates the rate
limiter, and composes layers 1–4. -/
def buildVaultHandler (store : VaultStore) (cfg : VaultServerConfig) :
    IO (Handler IO (HttpWire HttpBody)) := do
  let nowSec ← cfg.wallClockSec
  let _ ← store.pruneExpiredNullifiers nowSec
  let windowCfg := vaultWindowConfig cfg.rateLimitPerWindow cfg.rateLimitWindowMs
  let limiter ← mkVaultRateLimiter windowCfg cfg.monoClockMs cfg.maxRateLimitKeys
  let pub := publicHttpHandler store
  let sess := sessionHttpHandler store cfg.keyRing cfg.wallClockSec cfg.tokenTtlSeconds cfg.bearer
  let mounted := mountedHttpHandler pub sess cfg.bearer
  pure (withVaultThrottle cfg.authRequestCost limiter mounted)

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
