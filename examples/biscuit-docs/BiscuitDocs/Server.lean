import PolyFunServer.Http
import PolyFunServer.Auth.Http
import PolyFunServer.Throttle.Http
import PolyFunServer.Biscuit
import BiscuitDocs.Store
import BiscuitDocs.Proofs

/-!
# Layered HTTP server assembly for BiscuitDocs

Assembles both the full issuer+workspace server (`buildDocShareHandler`) and the
split-key public-key-only verifier microservice (`buildDocsVerifierHandler`):

1. **Configuration & policies**: `DocShareServerConfig` (holds `BiscuitKeyRing`),
   `DocsVerifierConfig` (holds **only** `BiscuitPublicKeyRing`), `docShareAuthConfig`
   (`checkRevocationOnBorrow := true`), `docShareThrottleConfig`.
2. **Application handlers**: `publicHandlers`, `verifierPublicHandlers`, `docShareHandlers`,
   `docsOnlyHandlers`.
3. **Infrastructure backends**: `docShareAuthInfra` (issues + verifies Ed25519 Biscuits),
   `docsVerifierAuthInfra` (public-key-only verify + read-only revocation; fail-closed `issue`
   is statically unreachable by `docsVerifierApi_allBorrow`).
4. **HTTP middleware layers** (innermost to outermost):
   - Layer 1 — `publicHttpHandler` / `verifierPublicHttpHandler` (`httpServerFast` trie router).
   - Layer 2 — `sessionHttpHandler` / `verifierSessionHttpHandler`
     (`bearerServerMiddleware` over `TokenTextCodec.biscuitToken` ∘ `Auth.compile`).
   - Layer 3 — `withBiscuitRequestPolicy`: enforces Datalog policies and offline client
     attenuation blocks against live HTTP/route facts + `current_time` **outside** Layer 2 so
     denied tokens return `403` without burning nullifiers.
   - Layer 4 — `mountedHttpHandler`: `mountPublicAndSession`.
   - Layer 5 — `withOuterGuards`: `httpThrottle` (`429 Retry-After`) + `securityHeadersMiddleware`.
5. **Lifecycle**: `serveDocShare`, `withDocShareServer`, `serveDocsVerifier`,
   `withDocsVerifierServer`.
-/

namespace BiscuitDocs

open PFunctor PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open PolyFunServer.Throttle PolyFunServer.Http PolyFunServer.Biscuit

/-! ## Configuration and policies -/

/-- Runtime configuration for the full BiscuitDocs issuer + workspace server. -/
structure DocShareServerConfig where
  /-- Underlying TCP/HTTP server configuration. -/
  http : ServerConfig := {}
  /-- Path to the persistent SQLite database file. -/
  dbPath : System.FilePath := "docshare.db"
  /-- Asymmetric Ed25519 Biscuit root key ring (active secret key + retired public keys). -/
  keyRing : BiscuitKeyRing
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

/-- Fixed-window configuration for `limit` units per `windowMs` milliseconds. -/
def docShareWindowConfig (limit windowMs : Nat) : FixedWindowConfig Nat Nat :=
  let window := max 1 windowMs
  { limit := limit
    windowOf := fun t ↦ t / window
    windowEnd := fun w ↦ (w + 1) * window }

/-- Outer HTTP throttling policy (exempts `GET /health`). -/
def docShareThrottleConfig (authCost : Nat) : HttpThrottleConfig String Nat :=
  { key := fun req ↦
      if req.method == .get && req.path == ["health"] then none
      else some (extractClientIp req.remoteAddr)
    cost := requestRateCost authCost
    retryAfterHeader := fun delaySec ↦ toString (max 1 delaySec)
    message := "Rate limit exceeded" }

/-! ## Application handlers -/

/-- Named public handlers for the full BiscuitDocs server. -/
def publicHandlers (store : DocStore) (pkRing : BiscuitPublicKeyRing) :
    ApiGroup.Server IO publicRoutes :=
  { health := (pure (PlainText.mk "ok") : IO PlainText)
    publicKeys := (pure (toPublicKeyRingResp pkRing) : IO PublicKeyRingResp)
    register := store.registerUser }

/-- Named public handlers for the verifier microservice (`GET /health`). -/
def verifierPublicHandlers : ApiGroup.Server IO verifierPublicRoutes :=
  { health := (pure (PlainText.mk "ok") : IO PlainText) }

/-- Named stateful handlers for the full BiscuitDocs server. -/
def docShareHandlers (store : DocStore) : ApiGroup.Server IO docShareRoutes :=
  { auth :=
      { login := fun req ↦ do
          match ← store.verifyUser req.username req.password with
          | some role => pure (.ok ⟨req.username, role⟩)
          | none => pure (.error .invalidCredentials)
        delegate := fun (uid, role) ↦ (pure (DelegateResp.mk uid role) : IO DelegateResp)
        logout := fun _ctx ↦ (pure () : IO Unit) }
    docs :=
      { list := fun (uid, _role) ↦ store.listDocs uid
        create := fun (uid, _role) req ↦ store.createDoc uid req
        get := fun (uid, _role) docId ↦ store.getDoc uid docId
        update := fun (uid, _role) docId req ↦ store.updateDoc uid docId req
        delete := fun (uid, _role) docId ↦ store.deleteDoc uid docId } }

/-- Named stateful handlers for the public-key-only verifier server. -/
def docsOnlyHandlers (store : DocStore) : ApiGroup.Server IO docsVerifierRoutes :=
  { docs :=
      { list := fun (uid, _role) ↦ store.listDocs uid
        create := fun (uid, _role) req ↦ store.createDoc uid req
        get := fun (uid, _role) docId ↦ store.getDoc uid docId
        update := fun (uid, _role) docId req ↦ store.updateDoc uid docId req
        delete := fun (uid, _role) docId ↦ store.deleteDoc uid docId } }

/-! ## Infrastructure backends -/

/-- Verify a `BiscuitToken`'s Ed25519 signature chain and decode authority-block-0 claims
without re-evaluating request-scoped Datalog checks. Strictly paired with
`withBiscuitRequestPolicy` running immediately outside `sessionHttpHandler` (which has already
evaluated every Datalog policy and offline attenuation block against live HTTP/route facts and
`current_time`). -/
@[simps]
private def verifyBiscuitClaimsHandler (pkRing : BiscuitPublicKeyRing)
    (biscuitCfg : BiscuitConfig) :
    Handler IO (VerifyE DocSessionState Nat Nat BiscuitToken (BiscuitError DecodeError)) where
  toFun tok := pure do
    let raw ← match _root_.Biscuit.Format.Protobuf.decodeRawToken tok.bytes
        biscuitCfg.decodeLimits with
      | .ok r => pure r
      | .error e => throw (.biscuit (.decode e))
    let some rootPk := pkRing.lookupPublicKey raw.rootKeyId
      | throw (.unknownRootKey raw.rootKeyId)
    let parsed ← match _root_.Biscuit.parseToken BiscuitExtern.suite rootPk tok.bytes
        biscuitCfg.allowSealed biscuitCfg.decodeLimits with
      | .ok t => pure t
      | .error e => throw (.biscuit e)
    let claimsBytes ← extractAuthorityClaims parsed biscuitCfg.claimsPredicate
    let codec :=
      PolyFunServer.Seal.ByteCodec.binaryBounded
        (TokenClaims DocSessionState Nat Nat) biscuitCfg.binaryLimits
    (codec.decode claimsBytes).mapError .badPayload

/-- Authentication infrastructure for the full issuer + workspace server.
Private so callers cannot accidentally pair `verifyBiscuitClaimsHandler` directly with
`Auth.compile` without `withBiscuitRequestPolicy`. -/
private def docShareAuthInfra (store : DocStore) (keyRing : BiscuitKeyRing)
    (biscuitCfg : BiscuitConfig) (wallClockSec : IO Nat) :
    AuthInfra IO DocSessionState Nat Nat BiscuitToken (BiscuitError DecodeError) :=
  { clock := ⟨fun _ ↦ wallClockSec⟩
    nullifier := store.nullifierHandler
    issue := biscuitIssueHandler keyRing biscuitCfg store.nextTokenId
    verify := verifyBiscuitClaimsHandler keyRing.toPublicKeyRing biscuitCfg }

/-- Authentication infrastructure for the **public-key-only** verifier microservice.
Takes only `BiscuitPublicKeyRing` and a read-only revocation handler. The `issue` handler
always fails closed (and is statically unreachable by `docsVerifierApi_allBorrow`).
Private so callers cannot bypass `withBiscuitRequestPolicy`. -/
private def docsVerifierAuthInfra (store : DocStore) (pkRing : BiscuitPublicKeyRing)
    (biscuitCfg : BiscuitConfig) (wallClockSec : IO Nat) :
    AuthInfra IO DocSessionState Nat Nat BiscuitToken (BiscuitError DecodeError) :=
  { clock := ⟨fun _ ↦ wallClockSec⟩
    nullifier := store.readOnlyNullifierHandler
    issue := ⟨fun _ ↦ throw (IO.userError "public-key-only verifier cannot mint tokens")⟩
    verify := verifyBiscuitClaimsHandler pkRing biscuitCfg }

/-- Allocate a thread-safe, bounded, evicting fixed-window rate limiter. -/
def mkDocShareRateLimiter (windowCfg : FixedWindowConfig Nat Nat) (monoClockMs : IO Nat)
    (maxKeys : Nat := defaultMaxLimiterKeys) :
    IO (Handler IO (RateLimitE String Nat)) :=
  mkConcurrentFixedWindow windowCfg monoClockMs delaySecondsFromMillis maxKeys

/-! ## HTTP middleware layers (innermost to outermost) -/

/-- **Layer 1 (full public routes):** Compiled prefix-trie router for `publicApi`. -/
def publicHttpHandler (store : DocStore) (pkRing : BiscuitPublicKeyRing) :
    Handler IO (HttpWire HttpBody) :=
  (httpServerFast publicApi).apply (ApiGroup.toPFunctorHandler (publicHandlers store pkRing))

/-- **Layer 1 (verifier public routes):** Compiled prefix-trie router for `verifierPublicApi`. -/
def verifierPublicHttpHandler : Handler IO (HttpWire HttpBody) :=
  (httpServerFast verifierPublicApi).apply (ApiGroup.toPFunctorHandler verifierPublicHandlers)

/-- **Layer 2 (full session routes):** Bearer transport + `Auth.compile` over `docShareApi`.
Must be wrapped in `withBiscuitRequestPolicy` (as done by `buildDocShareHandler`) so Datalog
policies and offline attenuation blocks are enforced against live HTTP/route facts. -/
private def sessionHttpHandler (store : DocStore) (keyRing : BiscuitKeyRing)
    (biscuitCfg : BiscuitConfig) (wallClockSec : IO Nat) (tokenTtlSeconds : Nat)
    (bearer : BearerConfig := {}) : Handler IO (HttpWire HttpBody) :=
  let app := ApiGroup.toServer (docShareHandlers store)
  let backend := (docShareAuthInfra store keyRing biscuitCfg wallClockSec).withServer app
  let middleware :=
    (bearerServerMiddleware docShareApi bearer TokenTextCodec.biscuitToken).andThen
      (compile (docShareAuthConfig tokenTtlSeconds) docShareCodec)
  middleware.apply backend

/-- **Layer 2 (verifier session routes):** Bearer transport + `Auth.compile` over `docsVerifierApi`
using **only** `BiscuitPublicKeyRing`. Must be wrapped in `withBiscuitRequestPolicy`. -/
private def verifierSessionHttpHandler (store : DocStore) (pkRing : BiscuitPublicKeyRing)
    (biscuitCfg : BiscuitConfig) (wallClockSec : IO Nat) (tokenTtlSeconds : Nat)
    (bearer : BearerConfig := {}) : Handler IO (HttpWire HttpBody) :=
  let app := ApiGroup.toServer (docsOnlyHandlers store)
  let backend := (docsVerifierAuthInfra store pkRing biscuitCfg wallClockSec).withServer app
  let middleware :=
    (bearerServerMiddleware docsVerifierApi bearer TokenTextCodec.biscuitToken).andThen
      (compile (docShareAuthConfig tokenTtlSeconds) docsVerifierCodec)
  middleware.apply backend

/-- **Layer 3 (Biscuit Datalog & attenuation policy):** Wraps `inner` with
`biscuitRequestPolicyMiddleware`, injecting `current_time` from `wallClockSec` per request
alongside automatic `httpRequestFacts` and `apiRouteFacts`. Unauthorized attenuated tokens
return `403` before reaching `Auth.compile`, so nullifiers are never burned on policy denials. -/
@[simps]
def withBiscuitRequestPolicy (api : ApiSpec DocSessionState) (pkRing : BiscuitPublicKeyRing)
    (biscuitCfg : BiscuitConfig) (bearer : BearerConfig) (wallClockSec : IO Nat)
    (inner : Handler IO (HttpWire HttpBody)) : Handler IO (HttpWire HttpBody) :=
  ⟨fun req ↦ do
    let nowSec ← wallClockSec
    let policy :=
      biscuitRequestPolicyMiddleware api pkRing biscuitCfg bearer
        (extraFacts := fun _ ↦ [currentTimeFact nowSec])
        (inner := inner)
    policy req⟩

/-- **Layer 4 (route mounting):** Routes public endpoints first, falling through to session. -/
def mountedHttpHandler (pubApi : ApiSpec) (sessApi : ApiSpec DocSessionState)
    (publicHandler sessionHandler : Handler IO (HttpWire HttpBody))
    (bearer : BearerConfig := {}) : Handler IO (HttpWire HttpBody) :=
  mountPublicAndSession pubApi sessApi publicHandler sessionHandler bearer

/-- **Layer 5 (outer guards):** Per-IP weighted `httpThrottle` + `securityHeadersMiddleware`. -/
def withOuterGuards (authCost : Nat) (limiter : Handler IO (RateLimitE String Nat))
    (inner : Handler IO (HttpWire HttpBody)) : Handler IO (HttpWire HttpBody) :=
  let throttled :=
    (httpThrottle (docShareThrottleConfig authCost)).apply (Handler.sum inner limiter)
  (securityHeadersMiddleware {}).apply throttled

/-! ## Server assembly and lifecycle -/

/-- Build the full BiscuitDocs HTTP handler from an open `DocStore` and `DocShareServerConfig`. -/
def buildDocShareHandler (store : DocStore) (cfg : DocShareServerConfig) :
    IO (Handler IO (HttpWire HttpBody)) := do
  let nowSec ← cfg.wallClockSec
  let _ ← store.pruneExpiredNullifiers nowSec
  let windowCfg := docShareWindowConfig cfg.rateLimitPerWindow cfg.rateLimitWindowMs
  let limiter ← mkDocShareRateLimiter windowCfg cfg.monoClockMs cfg.maxRateLimitKeys
  let pkRing := cfg.keyRing.toPublicKeyRing
  let pub := publicHttpHandler store pkRing
  let sess := sessionHttpHandler store cfg.keyRing cfg.biscuit cfg.wallClockSec
    cfg.tokenTtlSeconds cfg.bearer
  let policy := withBiscuitRequestPolicy docShareApi pkRing cfg.biscuit cfg.bearer
    cfg.wallClockSec sess
  let mounted := mountedHttpHandler publicApi docShareApi pub policy cfg.bearer
  pure (withOuterGuards cfg.authRequestCost limiter mounted)

/-- Build the public-key-only verifier microservice HTTP handler from an open `DocStore` and
`DocsVerifierConfig` (no secret key material required). -/
def buildDocsVerifierHandler (store : DocStore) (cfg : DocsVerifierConfig) :
    IO (Handler IO (HttpWire HttpBody)) := do
  let windowCfg := docShareWindowConfig cfg.rateLimitPerWindow cfg.rateLimitWindowMs
  let limiter ← mkDocShareRateLimiter windowCfg cfg.monoClockMs cfg.maxRateLimitKeys
  let pub := verifierPublicHttpHandler
  let sess := verifierSessionHttpHandler store cfg.publicKeyRing cfg.biscuit cfg.wallClockSec
    cfg.tokenTtlSeconds cfg.bearer
  let policy := withBiscuitRequestPolicy docsVerifierApi cfg.publicKeyRing cfg.biscuit cfg.bearer
    cfg.wallClockSec sess
  let mounted := mountedHttpHandler verifierPublicApi docsVerifierApi pub policy cfg.bearer
  pure (withOuterGuards 1 limiter mounted)

/-- Open `cfg.dbPath`, build the full BiscuitDocs handler, and serve until shutdown. -/
def serveDocShare (cfg : DocShareServerConfig) : IO Unit := do
  let store ← DocStore.openDb cfg.dbPath
  let handler ← buildDocShareHandler store cfg
  serveBlocking cfg.http handler

/-- Open `cfg.dbPath`, start the full BiscuitDocs server, run `action`, and shut down cleanly. -/
def withDocShareServer {α : Type} (cfg : DocShareServerConfig)
    (action : Std.Http.Server → IO α) : IO α := do
  let store ← DocStore.openDb cfg.dbPath
  let handler ← buildDocShareHandler store cfg
  withServer cfg.http handler action

/-- Open `cfg.dbPath`, build the public-key-only verifier handler, and serve until shutdown. -/
def serveDocsVerifier (cfg : DocsVerifierConfig) : IO Unit := do
  let store ← DocStore.openDb cfg.dbPath
  let handler ← buildDocsVerifierHandler store cfg
  serveBlocking cfg.http handler

/-- Open `cfg.dbPath`, start the public-key-only verifier server, run `action`, and shut down. -/
def withDocsVerifierServer {α : Type} (cfg : DocsVerifierConfig)
    (action : Std.Http.Server → IO α) : IO α := do
  let store ← DocStore.openDb cfg.dbPath
  let handler ← buildDocsVerifierHandler store cfg
  withServer cfg.http handler action

end BiscuitDocs
