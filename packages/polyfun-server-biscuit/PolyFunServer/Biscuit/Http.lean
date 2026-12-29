import PolyFunServer.Biscuit
import PolyFunServer.Api
import PolyFunServer.Auth.Http
import PolyFunServer.Http.App
import PolyFunServer.Http.Clock

/-!
# Opt-in HTTP and `ApiSpec` Biscuit authorization middleware (`PolyFunServer.Biscuit.Http`)

Provides structured per-request HTTP/route Datalog facts (without silent path truncation),
pure `Core.Middleware` wrappers (`biscuitPolicyMiddleware`, `biscuitBearerServerMiddleware`) with
formal `WithinCharge` bounds, and single-pass `VerifiedBiscuit` handoff into `Auth.compile` so
Ed25519 signatures are verified once per request.

Security notes:
* `extraFacts` must not reuse the reserved predicate names emitted here: `http_method`,
  `http_path`, `http_segment`, `operation`, `route_template`, `route_param`, `resource_id`.
* Percent-encoded slashes (`%2F`) are decoded per segment; `http_path` joins decoded segments with
  `'/'`, so policies matching literal paths with `.captureAll` should inspect `http_segment` or
  `route_template`/`route_param`.
* `req.path.length > maxSegments` rejects with `400 bad_request` before authorization (including
  unauthenticated requests) to bound per-request fact counts.
-/

namespace PolyFunServer.Biscuit

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth
open _root_.Biscuit.Crypto

/-- Default maximum path segments accepted by Biscuit HTTP policy middleware before rejecting
with `400 Bad Request` (no silent truncation). -/
def defaultMaxHttpSegments : Nat := 64

/-- Default maximum encoded Bearer token length (in UTF-8 bytes) accepted before base64url
decoding in Biscuit HTTP middlewares. -/
def defaultMaxBiscuitTextBytes : Nat := 8192

/-- Canonical uppercase HTTP method name for Datalog facts. -/
def httpMethodName (m : Std.Http.Method) : String :=
  (toString m).toUpper

/-- Default operation classification: safe read methods (`GET`, `HEAD`, `OPTIONS`) map to
`"read"`; all others map to `"write"`. -/
def defaultOperationOfMethod : Std.Http.Method → String
  | .get | .head | .options => "read"
  | _ => "write"

/-- Extract structured per-request HTTP facts for **all** decoded path segments (no truncation). -/
def httpRequestFacts (req : HttpRequest HttpBody) : List DatalogFact :=
  let base : List DatalogFact :=
    [ { predicate := "http_method", args := [.str (httpMethodName req.method)] }
    , { predicate := "http_path", args := [.str ("/" ++ String.intercalate "/" req.path)] }
    , { predicate := "operation", args := [.str (defaultOperationOfMethod req.method)] } ]
  let segFacts :=
    req.path.mapIdx fun i seg ↦
      { predicate := "http_segment", args := [.int (Int64.ofNat i), .str seg] }
  base ++ segFacts

/-- Match `req` against all endpoints in `api`, emitting route facts only when every match agrees
on `(template, captures)`. Reuses `PathPattern.extractCaptures`. -/
def apiRouteFacts {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (req : HttpRequest HttpBody) : List DatalogFact :=
  let matches_ := api.endpoints.filterMap fun m ↦
    if m.method == req.method then
      let pat := RequestSpec.pathPattern m.parts
      (PathPattern.extractCaptures pat req.path).map fun caps ↦ (formatPathTemplate pat, caps)
    else none
  match matches_ with
  | [] => []
  | first :: rest =>
    if !rest.all (· == first) then []
    else
      let (tmpl, captures) := first
      let tmplFact : DatalogFact := { predicate := "route_template", args := [.str tmpl] }
      let paramFacts := captures.map fun (n, v) ↦
        { predicate := "route_param", args := [.str n, .str v] }
      let idVals := captures.filterMap fun (n, v) ↦ if n == "id" then some v else none
      let resFacts := match idVals with
        | [v] => [{ predicate := "resource_id", args := [.str v] }]
        | _ => []
      tmplFact :: paramFacts ++ resFacts

/-- Effect interface verifying an inbound `(req, tok)` pair into a `VerifiedBiscuit` witness. -/
abbrev BiscuitVerifyE : PFunctor.{0, 0} where
  A := HttpRequest HttpBody × BiscuitToken
  B _ := Except (BiscuitError Unit) VerifiedBiscuit

/-- Map a Biscuit policy/verification error to a tagged HTTP error response.
Datalog authorization denials and runtime limit errors map to `403 Forbidden`; authorizer config
errors map to `500 Internal Server Error`; key/signature errors map to `401 Unauthorized`. -/
def biscuitErrorToHttpResponse (bearerCfg : BearerConfig) (err : BiscuitError Unit) :
    HttpResponse HttpBody :=
  match err with
  | .biscuit (.unauthorized _ _) | .biscuit (.noMatchingPolicy _) | .biscuit (.datalog _) =>
    tagAuthErrorHeader bearerCfg "forbidden" (HttpError.forbidden "token policy denied request")
  | .biscuit (.parse _) | .biscuit (.invalidPolicy _ _) | .biscuit .invalidAuthorizerScope =>
    tagAuthErrorHeader bearerCfg "policy_error"
      (HttpError.internalServerError "token policy evaluation failed")
  | .unknownRootKey _ =>
    tagAuthErrorHeader bearerCfg "bad_token" (HttpError.unauthorized "unknown token root key")
  | _ =>
    tagAuthErrorHeader bearerCfg "bad_token" (HttpError.unauthorized "invalid session token")

/-- Build an `IO` handler for `BiscuitVerifyE` executing `verifyBiscuitToVerifiedIO` (enforcing
`runLimits.maxTimeMs` via `Authorizer.authorizeIO`). -/
@[simps]
def biscuitVerifyEffectHandler {S : Type} (api : ApiSpec S S)
    (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig := {})
    (extraFacts : HttpRequest HttpBody → IO (List DatalogFact) := fun _ ↦ pure [])
    (suite : SignatureSuite IO := BiscuitExtern.suite) :
    Handler IO BiscuitVerifyE where
  toFun p := do
    let facts := httpRequestFacts p.1 ++ apiRouteFacts api p.1 ++ (← extraFacts p.1)
    verifyBiscuitToVerifiedIO suite kr cfg p.2 facts

/-- Combine an optional caller-configured bearer token cap with `maxTokenBytes` via `min`. -/
private def effectiveMaxTokenBytes (bearerCfg : BearerConfig) (maxTokenBytes : Nat) : Nat :=
  match bearerCfg.maxTokenBytes? with
  | some b => min b maxTokenBytes
  | none => maxTokenBytes

/-- Enforce segment count limit and parse/strip the Bearer Biscuit token header. -/
private def parseBiscuitBearerReq (bearerCfg : BearerConfig)
    (maxSegments maxTokenBytes : Nat) (req : HttpRequest HttpBody) :
    Except (HttpResponse HttpBody) (Envelope BiscuitToken (HttpRequest HttpBody)) :=
  let effMax := effectiveMaxTokenBytes bearerCfg maxTokenBytes
  if req.path.length > maxSegments then
    .error (tagAuthErrorHeader bearerCfg "bad_request"
      (HttpError.badRequest "request path exceeds maximum segment count"))
  else
    (parseBearerRequest { bearerCfg with maxTokenBytes? := some effMax }
      (TokenTextCodec.biscuitTokenBounded effMax) req).mapError
      fun msg ↦ tagAuthErrorHeader bearerCfg "bad_token" (HttpError.unauthorized msg)

/-- Pure middleware enforcing Biscuit Datalog policies before delegating to `inner`. Rejects
paths exceeding `maxSegments` with `400 Bad Request` (no silent truncation) and oversized bearer
tokens exceeding `maxTokenBytes` before base64url decoding. -/
@[simps]
def biscuitPolicyMiddleware (bearerCfg : BearerConfig := {})
    (maxSegments : Nat := defaultMaxHttpSegments)
    (maxTokenBytes : Nat := defaultMaxBiscuitTextBytes) :
    Middleware (HttpWire HttpBody) (BiscuitVerifyE + HttpWire HttpBody) where
  toFun req :=
    match parseBiscuitBearerReq bearerCfg maxSegments maxTokenBytes req with
    | .error resp => FreeM.pure resp
    | .ok ⟨none, _⟩ => FreeM.lift (P := BiscuitVerifyE + HttpWire HttpBody) (Sum.inr req)
    | .ok ⟨some tok, _⟩ =>
      FreeM.liftBind (P := BiscuitVerifyE + HttpWire HttpBody) (Sum.inl (req, tok)) fun
        | .error err => FreeM.pure (biscuitErrorToHttpResponse bearerCfg err)
        | .ok _ => FreeM.lift (P := BiscuitVerifyE + HttpWire HttpBody) (Sum.inr req)

/-- `biscuitPolicyMiddleware` performs at most one verification and one inner request call. -/
theorem biscuitPolicyMiddleware_withinCharge (bearerCfg : BearerConfig := {})
    (maxSegments : Nat := defaultMaxHttpSegments)
    (maxTokenBytes : Nat := defaultMaxBiscuitTextBytes) (cVerify cInner : Nat) :
    (biscuitPolicyMiddleware bearerCfg maxSegments maxTokenBytes).WithinCharge
      (Sum.elim (fun _ ↦ cVerify) (fun _ ↦ cInner)) (fun _ ↦ cVerify + cInner) := by
  intro req; simp only [biscuitPolicyMiddleware_apply]
  cases parseBiscuitBearerReq bearerCfg maxSegments maxTokenBytes req with
  | error _ => exact Nat.zero_le _
  | ok env =>
    rcases env with ⟨_ | _, _⟩
    · simp
    · simp only [FreeM.isChargeBound_liftBind_iff, Sum.elim_inl, Nat.zero_add]
      exact ⟨Nat.le_add_right _ _, fun | .error _ => by simp | .ok _ => by simp⟩

/-- Session-layer wire signature for single-pass Biscuit authentication. -/
abbrev BiscuitStatelessF : PFunctor.{0, 0} :=
  StatelessF BiscuitSessionToken (HttpRequest HttpBody) (HttpResponse HttpBody)
    (BiscuitError DecodeError) RouteError

private def attachSessionToken (bearerCfg : BearerConfig)
    (acc : Accepted BiscuitSessionToken (HttpResponse HttpBody)) : HttpResponse HttpBody :=
  attachNewToken bearerCfg TokenTextCodec.biscuitToken
    ⟨acc.body, acc.newToken.map BiscuitSessionToken.toBiscuitToken⟩

/-- Pure single-pass Bearer middleware verifying Biscuit Datalog policies once via
`BiscuitVerifyE` and forwarding the resulting `VerifiedBiscuit` into `Auth.compile`. -/
@[simps]
def biscuitBearerServerMiddleware {S : Type} (api : ApiSpec S S) (bearerCfg : BearerConfig := {})
    (maxSegments : Nat := defaultMaxHttpSegments)
    (maxTokenBytes : Nat := defaultMaxBiscuitTextBytes) :
    Middleware (HttpWire HttpBody) (BiscuitVerifyE + BiscuitStatelessF) where
  toFun req :=
    match parseBiscuitBearerReq bearerCfg maxSegments maxTokenBytes req with
    | .error resp => FreeM.pure resp
    | .ok ⟨none, bodyReq⟩ =>
      FreeM.liftBind (P := BiscuitVerifyE + BiscuitStatelessF) (Sum.inr ⟨none, bodyReq⟩) fun
        | .error err => FreeM.pure (authErrorToHttpResponse api bearerCfg false bodyReq err)
        | .ok acc => FreeM.pure (attachSessionToken bearerCfg acc)
    | .ok ⟨some tok, bodyReq⟩ =>
      FreeM.liftBind (P := BiscuitVerifyE + BiscuitStatelessF) (Sum.inl (req, tok)) fun
        | .error err => FreeM.pure (biscuitErrorToHttpResponse bearerCfg err)
        | .ok verified =>
          FreeM.liftBind (P := BiscuitVerifyE + BiscuitStatelessF)
            (Sum.inr ⟨some (.verified verified), bodyReq⟩) fun
              | .error err => FreeM.pure (authErrorToHttpResponse api bearerCfg true bodyReq err)
              | .ok acc => FreeM.pure (attachSessionToken bearerCfg acc)

/-- `biscuitBearerServerMiddleware` performs at most one verify and one session call. -/
theorem biscuitBearerServerMiddleware_withinCharge {S : Type} (api : ApiSpec S S)
    (bearerCfg : BearerConfig := {}) (maxSegments : Nat := defaultMaxHttpSegments)
    (maxTokenBytes : Nat := defaultMaxBiscuitTextBytes) (cVerify cInner : Nat) :
    (biscuitBearerServerMiddleware api bearerCfg maxSegments maxTokenBytes).WithinCharge
      (Sum.elim (fun _ ↦ cVerify) (fun _ ↦ cInner)) (fun _ ↦ cVerify + cInner) := by
  intro req; simp only [biscuitBearerServerMiddleware_apply]
  cases parseBiscuitBearerReq bearerCfg maxSegments maxTokenBytes req with
  | error _ => exact Nat.zero_le _
  | ok env =>
    rcases env with ⟨_ | _, _⟩
    · simp only [FreeM.isChargeBound_liftBind_iff, Sum.elim_inr, Nat.zero_add]
      exact ⟨Nat.le_add_left _ _, fun | .error _ => by simp | .ok _ => by simp⟩
    · simp only [FreeM.isChargeBound_liftBind_iff, Sum.elim_inl, Nat.zero_add]
      refine ⟨Nat.le_add_right _ _, fun | .error _ => by simp | .ok _ => ?_⟩
      simp only [FreeM.isChargeBound_liftBind_iff, Sum.elim_inr]
      exact ⟨Nat.le_refl _, fun | .error _ => by simp | .ok _ => by simp⟩

/-- Attach Biscuit Datalog policy checking outside an existing HTTP handler in `IO`. -/
def withBiscuitPolicy {S : Type} (api : ApiSpec S S) (kr : BiscuitPublicKeyRing)
    (cfg : BiscuitConfig := {}) (bearerCfg : BearerConfig := {})
    (extraFacts : HttpRequest HttpBody → IO (List DatalogFact) := fun _ ↦ pure [])
    (maxSegments : Nat := defaultMaxHttpSegments)
    (maxTokenBytes : Nat := defaultMaxBiscuitTextBytes)
    (suite : SignatureSuite IO := BiscuitExtern.suite)
    (inner : Handler IO (HttpWire HttpBody)) : Handler IO (HttpWire HttpBody) :=
  (biscuitPolicyMiddleware bearerCfg maxSegments maxTokenBytes).apply
    (Handler.sum (biscuitVerifyEffectHandler api kr cfg extraFacts suite) inner)

/-- Attach single-pass Biscuit verification + session transport around a compiled `Auth`
handler in `IO`. -/
def withBiscuitSession {S : Type} (api : ApiSpec S S) (kr : BiscuitPublicKeyRing)
    (cfg : BiscuitConfig := {}) (bearerCfg : BearerConfig := {})
    (extraFacts : HttpRequest HttpBody → IO (List DatalogFact) := fun _ ↦ pure [])
    (maxSegments : Nat := defaultMaxHttpSegments)
    (maxTokenBytes : Nat := defaultMaxBiscuitTextBytes)
    (suite : SignatureSuite IO := BiscuitExtern.suite)
    (stateless : Handler IO BiscuitStatelessF) : Handler IO (HttpWire HttpBody) :=
  (biscuitBearerServerMiddleware api bearerCfg maxSegments maxTokenBytes).apply
    (Handler.sum (biscuitVerifyEffectHandler api kr cfg extraFacts suite) stateless)

private def mkBiscuitSessionAuth {S : Type} (svc : VerifiedService S)
    (publicKeyRing : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (extraFacts : HttpRequest HttpBody → IO (List DatalogFact)) (bearer : BearerConfig)
    (maxSegments maxTokenBytes : Nat) (suite : SignatureSuite IO)
    (onStartup : IO Unit)
    (compileSrv : svc.protocol.Server IO → Handler IO BiscuitStatelessF) : SessionAuth svc :=
  let effMax := effectiveMaxTokenBytes bearer maxTokenBytes
  { bearer := { bearer with maxTokenBytes? := some effMax }
    onStartup := onStartup
    buildSession := fun srv ↦
      pure <| withBiscuitSession svc.sessionApi publicKeyRing cfg bearer
        extraFacts maxSegments effMax suite (compileSrv srv) }

/-- Single-pass Biscuit session backend wiring `AuthInfra`, `Auth.compile`, `TokenStore` startup
pruning, and `withBiscuitSession`. Custom `extraFacts` replaces `[currentTimeFact (← clock)]`.
`bearer.maxTokenBytes?` (default `some 16384`) and `maxTokenBytes` (default `8192`) combine via
`min`; raise or clear `bearer.maxTokenBytes?` to allow tokens above `16384` bytes. -/
def _root_.PolyFunServer.Auth.SessionAuth.biscuit {S Id : Type}
    [HasSchema (TokenClaims S Id Nat)]
    {svc : VerifiedService S} (authCfg : AuthConfig S Nat)
    (keyRing : BiscuitKeyRing) (store : TokenStore IO Id Nat) (cfg : BiscuitConfig := {})
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock)
    (extraFacts : HttpRequest HttpBody → IO (List DatalogFact) :=
      fun _ ↦ do return [currentTimeFact (← clock)])
    (bearer : BearerConfig := {}) (maxSegments : Nat := defaultMaxHttpSegments)
    (maxTokenBytes : Nat := defaultMaxBiscuitTextBytes)
    (suite : SignatureSuite IO := BiscuitExtern.suite) : SessionAuth svc :=
  mkBiscuitSessionAuth svc keyRing.toVerifyRing cfg extraFacts bearer maxSegments maxTokenBytes
    suite (do let _ ← store.pruneExpired (← clock)) fun srv ↦
      let infra : AuthInfra IO S Id Nat BiscuitSessionToken (BiscuitError DecodeError) :=
        { clock := ⟨fun _ ↦ clock⟩, nullifier := store.nullifier
          issue := biscuitSessionIssueHandler keyRing cfg store.nextId suite
          verify := biscuitSessionVerifyHandler cfg }
      (compile authCfg svc.toProtocolCodec).apply (infra.withServer srv)

/-- Public-key-only Biscuit verifier backend statically eliminating `IssueE` and
`NullifierOp.burn`. Custom `extraFacts` replaces `[currentTimeFact (← clock)]`. -/
def _root_.PolyFunServer.Auth.SessionAuth.biscuitVerifier {S Id : Type}
    [HasSchema (TokenClaims S Id Nat)]
    {svc : VerifiedService S} (authCfg : AuthConfig S Nat) (publicKeyRing : BiscuitPublicKeyRing)
    (checkNullifier : Handler IO (RevocationCheckE Id)) (cfg : BiscuitConfig := {})
    (hall : svc.protocol.AllBorrow := by
      apply ApiSpec.allBorrow_toTransitionSpec
      try dsimp only [VerifiedService.protocol, VerifiedServiceGroup.toVerifiedService,
        api_spec_simp]
      decide)
    (clock : IO Nat := PolyFunServer.Http.systemSecondsClock)
    (extraFacts : HttpRequest HttpBody → IO (List DatalogFact) :=
      fun _ ↦ do return [currentTimeFact (← clock)])
    (bearer : BearerConfig := {}) (maxSegments : Nat := defaultMaxHttpSegments)
    (maxTokenBytes : Nat := defaultMaxBiscuitTextBytes)
    (suite : SignatureSuite IO := BiscuitExtern.suite) : SessionAuth svc :=
  mkBiscuitSessionAuth svc publicKeyRing cfg extraFacts bearer maxSegments maxTokenBytes
    suite (pure ()) fun srv ↦
      let infra : VerifierAuthInfra IO S Id Nat BiscuitSessionToken (BiscuitError DecodeError) :=
        { clock := ⟨fun _ ↦ clock⟩, checkNullifier, verify := biscuitSessionVerifyHandler cfg }
      (compileVerifier hall authCfg svc.toProtocolCodec).apply (infra.withServer srv)

end PolyFunServer.Biscuit
