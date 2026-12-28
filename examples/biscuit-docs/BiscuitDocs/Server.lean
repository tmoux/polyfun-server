import PolyFunServer.Http
import PolyFunServer.Auth.Http
import PolyFunServer.Throttle.Http
import PolyFunServer.Biscuit
import PolyFunServer.Biscuit.Http
import BiscuitDocs.Store
import BiscuitDocs.Api

/-!
# Layered HTTP server assembly for BiscuitDocs

Composes `DocShareService`, `DocsVerifierService`, `DocStore`, `ThrottlePolicy`,
`withBiscuitSession`, and `HttpApp` for both the full issuer+workspace server (`docShareApp`) and
the split-key public-key-only verifier microservice (`docsVerifierApp`).
-/

namespace BiscuitDocs

open PFunctor PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open PolyFunServer.Throttle PolyFunServer.Http PolyFunServer.Biscuit PolyFunServer.Crypto

/-! ## Configuration and policies -/

/-- Runtime configuration for the full BiscuitDocs issuer + workspace server. -/
structure DocShareServerConfig where
  /-- Underlying TCP/HTTP server configuration. -/
  http : ServerConfig := {}
  /-- Path to the persistent SQLite database file. -/
  dbPath : System.FilePath := "docshare.db"
  /-- Asymmetric Ed25519 Biscuit root key ring (active secret key + retired public keys). -/
  keyRing : BiscuitKeyRing
  /-- Argon2id password-hashing cost parameters. -/
  argon2Params : Sodium.Argon2Params := .interactive
  /-- Shared Biscuit configuration (`claimsPredicate`, `extraAuthorityCode`, limits). -/
  biscuit : BiscuitConfig := docShareBiscuitConfig
  /-- Session token TTL in seconds (defaults to 1 hour). -/
  tokenTtlSeconds : Nat := 3600
  /-- Maximum rate-limit units per window per client IP. -/
  rateLimitPerWindow : Nat := 120
  /-- Cost charged for password/auth endpoints (`/auth/register`, `/auth/login`). -/
  authRequestCost : Nat := 10
  /-- Rate-limit window duration in milliseconds (defaults to 60 seconds). -/
  rateLimitWindowMs : Nat := 60000
  /-- Maximum distinct client IP keys tracked concurrently by the rate limiter. -/
  maxRateLimitKeys : Nat := defaultMaxLimiterKeys
  /-- Wall-clock seconds provider for token expiry and `current_time` Datalog facts. -/
  wallClockSec : IO Nat := systemSecondsClock
  /-- Monotonic millisecond clock for rate limiting. -/
  monoClockMs : IO Nat := monotonicMillisClock
  /-- Bearer header transport configuration. -/
  bearer : BearerConfig := {}

/-- Runtime configuration for the **public-key-only** verifier microservice.
Never holds any Ed25519 root secret key. -/
structure DocsVerifierConfig where
  /-- Underlying TCP/HTTP server configuration. -/
  http : ServerConfig := {}
  /-- Path to the SQLite database file (shared docs + read-only revocation check). -/
  dbPath : System.FilePath := "docshare.db"
  /-- Public-key-only Biscuit verification ring (no secret key material). -/
  publicKeyRing : BiscuitPublicKeyRing
  /-- Shared Biscuit configuration. -/
  biscuit : BiscuitConfig := docShareBiscuitConfig
  /-- Session token TTL policy matching the issuer. -/
  tokenTtlSeconds : Nat := 3600
  /-- Maximum rate-limit units per window per client IP. -/
  rateLimitPerWindow : Nat := 120
  /-- Rate-limit window duration in milliseconds. -/
  rateLimitWindowMs : Nat := 60000
  /-- Maximum distinct client IP keys tracked concurrently. -/
  maxRateLimitKeys : Nat := defaultMaxLimiterKeys
  /-- Wall-clock seconds provider for expiry and `current_time` Datalog facts. -/
  wallClockSec : IO Nat := systemSecondsClock
  /-- Monotonic millisecond clock for rate limiting. -/
  monoClockMs : IO Nat := monotonicMillisClock
  /-- Bearer header transport configuration. -/
  bearer : BearerConfig := {}

/-- Session auth configuration: enables read-only revocation checking on `.borrow`/`.spawn`
calls so revoked delegate or logged-out tokens are immediately rejected with `409`. -/
def docShareAuthConfig (tokenTtlSeconds : Nat) : AuthConfig DocSessionState Nat :=
  AuthConfig.ofTtl
    (fun
      | .closed => some 60
      | _ => some tokenTtlSeconds)
    (checkRevocationOnBorrow := true)

/-- Classify per-request rate-limit cost. -/
def requestRateCost (authCost : Nat) (req : HttpRequest HttpBody) : Nat :=
  match req.path with
  | ["auth", "register"] | ["auth", "login"] => authCost
  | _ => 1

/-- Outer per-IP HTTP throttling policy (exempts `GET /health`). -/
def docShareThrottlePolicy (limit windowMs authCost maxKeys : Nat) : ThrottlePolicy :=
  ThrottlePolicy.perIp limit windowMs (cost := requestRateCost authCost) (maxKeys := maxKeys)

/-! ## Application handlers -/

/-- Named public handlers for the full BiscuitDocs server. -/
def publicHandlers (store : DocStore) (pkRing : BiscuitPublicKeyRing) :
    ApiGroup.Server IO PublicRoutes.routes :=
  { health := (pure (PlainText.mk "ok") : IO PlainText)
    publicKeys := (pure (toPublicKeyRingResp pkRing) : IO PublicKeyRingResp)
    register := store.registerUser }

/-- Named public handlers for the verifier microservice (`GET /health`). -/
def verifierPublicHandlers : ApiGroup.Server IO VerifierPublicRoutes.routes :=
  { health := (pure (PlainText.mk "ok") : IO PlainText) }

/-- Shared document CRUD handlers mounted by both full and verifier-only servers. -/
def docsHandlers (store : DocStore) : ApiGroup.Server IO DocsRoutes.routes :=
  { list := fun (uid, _role) ↦ store.listDocs uid
    create := fun (uid, _role) req ↦ store.createDoc uid req
    get := fun (uid, _role) docId ↦ store.getDoc uid docId
    update := fun (uid, _role) docId req ↦ store.updateDoc uid docId req
    delete := fun (uid, _role) docId ↦ store.deleteDoc uid docId }

/-- Named stateful handlers for the full BiscuitDocs server. -/
def docShareHandlers (store : DocStore) : ApiGroup.Server IO DocShareRoutes.routes :=
  { auth :=
      { login := fun req ↦ do
          match ← store.verifyUser req.username req.password with
          | some role => pure (.ok ⟨req.username, role⟩)
          | none => pure (.error .invalidCredentials)
        delegate := fun (uid, role) ↦ (pure (DelegateResp.mk uid role) : IO DelegateResp)
        logout := fun _ctx ↦ (pure () : IO Unit) }
    docs := docsHandlers store }

/-- Named stateful handlers for the public-key-only verifier server. -/
def docsOnlyHandlers (store : DocStore) : ApiGroup.Server IO DocsVerifierRoutes.routes :=
  { docs := docsHandlers store }

/-! ## Infrastructure backends and middleware layers -/

/-- Authentication infrastructure for the full issuer + workspace server. -/
private def docShareAuthInfra (store : DocStore) (keyRing : BiscuitKeyRing)
    (biscuitCfg : BiscuitConfig) (wallClockSec : IO Nat) :
    AuthInfra IO DocSessionState Nat Nat BiscuitSessionToken (BiscuitError DecodeError) :=
  { clock := ⟨fun _ ↦ wallClockSec⟩
    nullifier := store.nullifierHandler
    issue := biscuitSessionIssueHandler keyRing biscuitCfg store.nextTokenId
    verify := biscuitSessionVerifyHandler biscuitCfg }

/-- Public-key-only verification infrastructure: `IssueE` and `NullifierOp.burn` are absent. -/
private def docsVerifierAuthInfra (store : DocStore)
    (biscuitCfg : BiscuitConfig) (wallClockSec : IO Nat) :
    VerifierAuthInfra IO DocSessionState Nat Nat BiscuitSessionToken (BiscuitError DecodeError) :=
  { clock := ⟨fun _ ↦ wallClockSec⟩
    checkNullifier := store.revocationCheckHandler
    verify := biscuitSessionVerifyHandler biscuitCfg }

/-- Single-pass Biscuit session handler for the full server. -/
private def sessionHttpHandler (store : DocStore) (cfg : DocShareServerConfig) :
    Handler IO (HttpWire HttpBody) :=
  let app := ApiGroup.toServer (docShareHandlers store)
  let backend := (docShareAuthInfra store cfg.keyRing cfg.biscuit cfg.wallClockSec).withServer app
  let stateless := (compile (docShareAuthConfig cfg.tokenTtlSeconds)
    DocShareService.toProtocolCodec).apply backend
  withBiscuitSession DocShareService.sessionApi cfg.keyRing.toPublicKeyRing cfg.biscuit cfg.bearer
    (extraFacts := fun _ ↦ do return [currentTimeFact (← cfg.wallClockSec)])
    (stateless := stateless)

/-- Public-key-only Biscuit session handler statically narrowed via `compileVerifier`. -/
private def verifierSessionHttpHandler (store : DocStore) (cfg : DocsVerifierConfig) :
    Handler IO (HttpWire HttpBody) :=
  let app := ApiGroup.toServer (docsOnlyHandlers store)
  let backend := (docsVerifierAuthInfra store cfg.biscuit cfg.wallClockSec).withServer app
  let stateless :=
    (compileVerifier docsVerifierService_allBorrow (docShareAuthConfig cfg.tokenTtlSeconds)
      DocsVerifierService.toProtocolCodec).apply backend
  withBiscuitSession DocsVerifierService.sessionApi cfg.publicKeyRing cfg.biscuit cfg.bearer
    (extraFacts := fun _ ↦ do return [currentTimeFact (← cfg.wallClockSec)])
    (stateless := stateless)

/-! ## `HttpApp` assembly and lifecycle -/

/-- Build the composable `HttpApp` for the full BiscuitDocs server. -/
def docShareApp (store : DocStore) (cfg : DocShareServerConfig) : HttpApp :=
  let pub := (httpServer DocShareService.publicApi).apply
    (ApiGroup.toPFunctorHandler (publicHandlers store cfg.keyRing.toPublicKeyRing))
  let sess := sessionHttpHandler store cfg
  let mounted := mountPublicAndSession DocShareService.publicApi DocShareService.sessionApi
    pub sess cfg.bearer
  let policy := docShareThrottlePolicy cfg.rateLimitPerWindow cfg.rateLimitWindowMs
    cfg.authRequestCost cfg.maxRateLimitKeys
  (HttpApp.ofHandler mounted)
    |>.useIO (fun h ↦ do
      let _ ← store.pruneExpiredNullifiers (← cfg.wallClockSec)
      pure h)
    |>.useIO (policy.wrap cfg.monoClockMs)
    |>.withSecurityHeaders

/-- Build the composable `HttpApp` for the public-key-only verifier microservice. -/
def docsVerifierApp (store : DocStore) (cfg : DocsVerifierConfig) : HttpApp :=
  let pub := (httpServer DocsVerifierService.publicApi).apply
    (ApiGroup.toPFunctorHandler verifierPublicHandlers)
  let sess := verifierSessionHttpHandler store cfg
  let mounted := mountPublicAndSession DocsVerifierService.publicApi
    DocsVerifierService.sessionApi pub sess cfg.bearer
  let policy := docShareThrottlePolicy cfg.rateLimitPerWindow cfg.rateLimitWindowMs 1
    cfg.maxRateLimitKeys
  (HttpApp.ofHandler mounted)
    |>.useIO (policy.wrap cfg.monoClockMs)
    |>.withSecurityHeaders

/-- Open `cfg.dbPath`, build `docShareApp`, and serve until shutdown. -/
def serveDocShare (cfg : DocShareServerConfig) : IO Unit := do
  let store ← DocStore.openDb cfg.dbPath cfg.argon2Params
  (docShareApp store cfg).serve cfg.http

/-- Open `cfg.dbPath`, start the full BiscuitDocs server, run `action`, and shut down cleanly. -/
def withDocShareServer {α : Type} (cfg : DocShareServerConfig)
    (action : Std.Http.Server → IO α) : IO α := do
  let store ← DocStore.openDb cfg.dbPath cfg.argon2Params
  (docShareApp store cfg).withServer cfg.http action

/-- Open `cfg.dbPath`, build `docsVerifierApp`, and serve until shutdown. -/
def serveDocsVerifier (cfg : DocsVerifierConfig) : IO Unit := do
  let store ← DocStore.openDb cfg.dbPath .testFast
  (docsVerifierApp store cfg).serve cfg.http

/-- Open `cfg.dbPath`, start the public-key-only verifier server, run `action`, and shut down. -/
def withDocsVerifierServer {α : Type} (cfg : DocsVerifierConfig)
    (action : Std.Http.Server → IO α) : IO α := do
  let store ← DocStore.openDb cfg.dbPath .testFast
  (docsVerifierApp store cfg).withServer cfg.http action

end BiscuitDocs
