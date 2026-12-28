module

public import PolyFunServer.Http
public import PolyFunServer.Auth.Http
public import PolyFunServer.Throttle.Http
public import PasswordManager.Store
public import PasswordManager.Api

/-!
# Password manager HTTP server assembly

Composes `VaultService`, `VaultStore`, `ThrottlePolicy`, and `HttpApp` with minimal glue.
-/

@[expose] public section

namespace PasswordManager

open PFunctor PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Throttle PolyFunServer.Http
open PolyFunServer.Crypto

/-- Runtime configuration for the password manager HTTP server. -/
structure VaultServerConfig where
  /-- Underlying TCP/HTTP server configuration. -/
  http : ServerConfig := {}
  /-- Path to the persistent SQLite database file. -/
  dbPath : System.FilePath := "vault.db"
  /-- HMAC-SHA256 signing key ring supporting zero-downtime `kid` rotation. -/
  keyRing : KeyRing
  /-- Argon2id password-hashing cost parameters. -/
  argon2Params : Sodium.Argon2Params := .interactive
  /-- Session token time-to-live in seconds (defaults to 1 hour). -/
  tokenTtlSeconds : Nat := 3600
  /-- Maximum rate-limit units per window per client IP. -/
  rateLimitPerWindow : Nat := 120
  /-- Cost charged for KDF/auth endpoints. -/
  authRequestCost : Nat := 10
  /-- Rate-limit window duration in milliseconds (defaults to 60 seconds). -/
  rateLimitWindowMs : Nat := 60000
  /-- Maximum distinct client IP keys tracked concurrently by the rate limiter. -/
  maxRateLimitKeys : Nat := defaultMaxLimiterKeys
  /-- Wall-clock seconds provider for token expiry and TOTP time steps. -/
  wallClockSec : IO Nat := systemSecondsClock
  /-- Monotonic millisecond clock for rate limiting. -/
  monoClockMs : IO Nat := monotonicMillisClock
  /-- Bearer header transport configuration. -/
  bearer : BearerConfig := {}

/-- Per-state token time-to-live policy. -/
def vaultAuthConfig (tokenTtlSeconds : Nat) : AuthConfig SessionState Nat :=
  AuthConfig.ofTtl fun
    | .mfaPending _ _ => some (min tokenTtlSeconds 300)
    | .stepUp _ => some (min tokenTtlSeconds 120)
    | .closed => some 60
    | _ => some tokenTtlSeconds

/-- Classify per-request rate-limit cost (`authCost` for KDF/auth routes, `1` otherwise). -/
def requestRateCost (authCost : Nat) (req : HttpRequest HttpBody) : Nat :=
  match req.path with
  | ["register"] | ["auth", "login"] | ["auth", "mfa"]
  | ["vault", "unlock"] | ["vault", "step-up"] => authCost
  | _ => 1

/-- Outer per-IP HTTP throttling policy (exempting `GET /health`). -/
def vaultThrottlePolicy (cfg : VaultServerConfig) : ThrottlePolicy where
  window := FixedWindowConfig.perMillis cfg.rateLimitPerWindow cfg.rateLimitWindowMs
  http := HttpThrottleConfig.perIp (cost := requestRateCost cfg.authRequestCost)
  toRetry := delaySecondsFromMillis
  maxKeys := cfg.maxRateLimitKeys

/-- Verify `req.masterPassword` for `uid`, returning `.error .invalidCredentials` on mismatch. -/
def verifyUnlock (store : VaultStore) (uid : String) (req : UnlockReq) :
    IO (Except VaultError Unit) := do
  if ← store.verifyUserPassword uid req.masterPassword then pure (.ok ())
  else pure (.error .invalidCredentials)

/-- Named public API handlers backed by `VaultStore`. -/
def publicHandlers (store : VaultStore) : ApiGroup.Server IO PublicRoutes.routes :=
  { health := (pure (PlainText.mk "ok") : IO PlainText)
    register := store.registerUser }

/-- Named stateful vault session handlers backed by `VaultStore`. -/
def vaultHandlers (store : VaultStore) (wallClockSec : IO Nat) :
    ApiGroup.Server IO VaultRoutes.routes :=
  { auth :=
      { login := fun req ↦ do
          if ← store.verifyUserPassword req.username req.masterPassword then
            pure (.ok ⟨req.username, true⟩)
          else
            pure (.error .invalidCredentials)
        mfa := fun (uid, _) req ↦ do
          if ← store.verifyUserMfa uid req.code ((← wallClockSec) / 30) then
            pure (.ok ⟨uid⟩)
          else
            pure (.error .invalidMfa)
        logout := fun _ ↦ (pure () : IO Unit) }
    entries :=
      { list := store.listEntries
        create := store.createEntry
        get := store.getEntry
        update := store.updateEntry
        delete := store.deleteEntry }
    lifecycle :=
      { lock := fun _ ↦ (pure () : IO Unit)
        unlock := verifyUnlock store
        stepUp := verifyUnlock store
        exportVault := store.exportVault } }

/-- Assemble the authentication effect handlers for `Auth.compile`. -/
def vaultAuthInfra (store : VaultStore) (keyRing : KeyRing) (wallClockSec : IO Nat) :
    AuthInfra IO SessionState Nat Nat KeyedToken (SealError DecodeError) :=
  let sealer := vaultSealer keyRing
  { clock := ⟨fun _ ↦ wallClockSec⟩
    nullifier := store.nullifierHandler
    issue := store.issueHandler sealer
    verify := ⟨fun tok ↦ pure (sealer.verify tok)⟩ }

/-- Build the composable `HttpApp` for `VaultService` with startup nullifier pruning and
outer per-IP weighted rate limiting. -/
def vaultApp (store : VaultStore) (cfg : VaultServerConfig) : HttpApp :=
  let pub := (httpServer VaultService.publicApi).apply
    (ApiGroup.toPFunctorHandler (publicHandlers store))
  let backend := (vaultAuthInfra store cfg.keyRing cfg.wallClockSec).withServer
    (ApiGroup.toServer (vaultHandlers store cfg.wallClockSec))
  let sess :=
    ((bearerServerMiddleware VaultService.sessionApi cfg.bearer
        (TokenTextCodec.keyedTokenBounded)).andThen
      (compile (vaultAuthConfig cfg.tokenTtlSeconds) VaultService.toProtocolCodec)).apply backend
  let mounted := mountPublicAndSession VaultService.publicApi VaultService.sessionApi
    pub sess cfg.bearer
  (HttpApp.ofHandler mounted)
    |>.useIO (fun h ↦ do
      let _ ← store.pruneExpiredNullifiers (← cfg.wallClockSec)
      pure h)
    |>.useIO ((vaultThrottlePolicy cfg).wrap cfg.monoClockMs)
    |>.withSecurityHeaders

/-- Open `cfg.dbPath`, build `vaultApp`, and serve blocking until shutdown. -/
def serveVault (cfg : VaultServerConfig) : IO Unit := do
  let store ← VaultStore.openDb cfg.dbPath cfg.argon2Params
  (vaultApp store cfg).serve cfg.http

/-- Open `cfg.dbPath`, start the server, run `action`, and always shut down cleanly. -/
def withVaultServer {α : Type} (cfg : VaultServerConfig)
    (action : Std.Http.Server → IO α) : IO α := do
  let store ← VaultStore.openDb cfg.dbPath cfg.argon2Params
  (vaultApp store cfg).withServer cfg.http action

end PasswordManager
