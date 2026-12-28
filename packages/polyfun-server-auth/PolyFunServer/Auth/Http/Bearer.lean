module

public import PolyFunServer.Auth.Http.Codec

/-!
# Bearer / session-header HTTP middleware

Maps `StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError`
onto `HttpWire HttpBody` while preserving distinct `401`/`403`/`404`/`405`/`400` tags
via `AuthErrorTag`, reusing `RouteError.toHttpError`, precompiling `RouteTrie` for
state-miss hints, and parsing `Allow` headers through `Std.Http.Method.ofString?`.
-/

@[expose] public section

namespace PolyFunServer.Auth

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Api

/-- HTTP header layout for session-token transport. -/
structure BearerConfig where
  /-- Request header carrying the client's current session token. -/
  authHeader : String := "authorization"
  /-- Authentication scheme name (without trailing space, e.g. `"Bearer"`). Matched
  ASCII case-insensitively and emitted in `WWW-Authenticate` on `401`. -/
  scheme : String := "Bearer"
  /-- Response header carrying a newly minted successor session token. -/
  newTokenHeader : String := "x-session-token"
  /-- Response header tagging protocol-level authentication errors so clients can
  distinguish them from typed `Except E α` endpoint responses. -/
  authErrorHeader : String := "x-auth-error"
  deriving DecidableEq, Repr

/-- Typed machine-readable header tags emitted in `BearerConfig.authErrorHeader`. -/
inductive AuthErrorTag : Type where
  /-- Token failed parsing, scheme check, duplicate header check, or cryptographic verification. -/
  | badToken
  /-- Token verified but is past its expiry time. -/
  | expired
  /-- Token was already consumed or revoked. -/
  | replayed
  /-- Route exists in another state and caller presented no token (`401`). -/
  | unauthenticated
  /-- Route exists in another state unavailable from the caller's state (`403`). -/
  | forbidden
  /-- No route matched the request path in any state (`404`). -/
  | notFound
  /-- Path matched a route, but not with the request's HTTP method (`405`). -/
  | methodNotAllowed
  /-- Request matched route/method, but a parameter or body failed to decode (`400`). -/
  | badRequest
  deriving DecidableEq, BEq, Repr

namespace AuthErrorTag

/-- Wire header value for an `AuthErrorTag`. -/
def toHeaderValue : AuthErrorTag → String
  | .badToken => "bad_token"
  | .expired => "expired"
  | .replayed => "replayed"
  | .unauthenticated => "unauthenticated"
  | .forbidden => "forbidden"
  | .notFound => "not_found"
  | .methodNotAllowed => "method_not_allowed"
  | .badRequest => "bad_request"

/-- Parse a wire header value into an `AuthErrorTag`. -/
def ofHeaderValue? : String → Option AuthErrorTag
  | "bad_token" => some .badToken
  | "expired" => some .expired
  | "replayed" => some .replayed
  | "unauthenticated" => some .unauthenticated
  | "forbidden" => some .forbidden
  | "not_found" => some .notFound
  | "method_not_allowed" => some .methodNotAllowed
  | "bad_request" => some .badRequest
  | _ => none

/-- Round-trip: parsing `tag.toHeaderValue` recovers `some tag`. -/
@[simp] theorem ofHeaderValue?_toHeaderValue (tag : AuthErrorTag) :
    ofHeaderValue? tag.toHeaderValue = some tag := by
  cases tag <;> rfl

/-- Map a `RouteError` to its corresponding `AuthErrorTag`. -/
def ofRouteError : RouteError → AuthErrorTag
  | .unauthorized => .unauthenticated
  | .forbidden => .forbidden
  | .notFound => .notFound
  | .methodNotAllowed _ => .methodNotAllowed
  | .badRequest _ => .badRequest

/-- Map an `AuthError` to its corresponding `AuthErrorTag`. -/
def ofAuthError {TokErr : Type} : AuthError TokErr RouteError → AuthErrorTag
  | .badToken _ => .badToken
  | .expired => .expired
  | .replayed => .replayed
  | .badRequest re => ofRouteError re

end AuthErrorTag

/-- Wire header string tag for an `AuthError`. -/
def authErrorTag {TokErr : Type} (err : AuthError TokErr RouteError) : String :=
  (AuthErrorTag.ofAuthError err).toHeaderValue

/-- Render an `HttpError` tagged with `cfg.authErrorHeader` and, on `401 Unauthorized`,
a `www-authenticate` challenge header when `cfg.scheme` is non-empty. -/
def tagAuthErrorHeader (cfg : BearerConfig) (tag : String) (err : HttpError) :
    HttpResponse HttpBody :=
  let resp := err.toHttpResponse
  let wwwAuth :=
    if err.status.toCode == 401 && !cfg.scheme.isEmpty then
      [("www-authenticate", cfg.scheme)]
    else
      []
  { resp with headers := (normalizeHeaderName cfg.authErrorHeader, tag) :: wwwAuth ++ resp.headers }

/-- Render an `HttpError` tagged with a typed `AuthErrorTag`. -/
def tagAuthError (cfg : BearerConfig) (tag : AuthErrorTag) (err : HttpError) :
    HttpResponse HttpBody :=
  tagAuthErrorHeader cfg tag.toHeaderValue err

/-- Refine a state-local route miss (`.notFound` / `.methodNotAllowed`) using a state-ignoring
route hint, separating `401`/`403` state mismatches from true `404`/`405` misses. -/
def classifyRouteErrorWith (hint : HttpRequest HttpBody → ApiSpec.RouteHint) (hadToken : Bool)
    (req : HttpRequest HttpBody) : RouteError → RouteError
  | .notFound | .methodNotAllowed _ =>
    match hint req with
    | .notFound => .notFound
    | .methodNotAllowed allowed => .methodNotAllowed allowed
    | .matched => if hadToken then .forbidden else .unauthorized
  | other => other

/-- Map an `AuthError` to an HTTP response using a precomputed route-hint function, reusing
`RouteError.toHttpError`. -/
def authErrorToHttpResponseWithHint {TokErr : Type}
    (hint : HttpRequest HttpBody → ApiSpec.RouteHint) (cfg : BearerConfig)
    (hadToken : Bool) (req : HttpRequest HttpBody) (err : AuthError TokErr RouteError) :
    HttpResponse HttpBody :=
  match err with
  | .badToken _ => tagAuthError cfg .badToken (HttpError.unauthorized "invalid session token")
  | .expired => tagAuthError cfg .expired (HttpError.unauthorized "session token expired")
  | .replayed => tagAuthError cfg .replayed (HttpError.conflict "session token already consumed")
  | .badRequest re =>
    let re' := classifyRouteErrorWith hint hadToken req re
    tagAuthError cfg (AuthErrorTag.ofRouteError re') re'.toHttpError

/-- Map an `AuthError` to an HTTP response, consulting `api.routeHintIgnoringGuards` on
state-dependent route misses. -/
def authErrorToHttpResponse {S TokErr : Type} (api : ApiSpec S S) (cfg : BearerConfig)
    (hadToken : Bool) (req : HttpRequest HttpBody) (err : AuthError TokErr RouteError) :
    HttpResponse HttpBody :=
  authErrorToHttpResponseWithHint api.routeHintIgnoringGuards cfg hadToken req err

/-- Attach a newly minted session token to the HTTP response headers when present. -/
def attachNewToken {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (acc : Accepted Tok (HttpResponse HttpBody)) : HttpResponse HttpBody :=
  match acc.newToken with
  | none => acc.body
  | some tok =>
    let tokHdr := (normalizeHeaderName cfg.newTokenHeader, tokCodec.toText tok)
    { acc.body with headers := tokHdr :: acc.body.headers }

/-- Parse and strip `cfg.authHeader` from an incoming `HttpRequest`, rejecting duplicate
authorization headers, unrecognized schemes, or malformed token payloads. -/
def parseBearerRequest {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (req : HttpRequest HttpBody) : Except String (Envelope Tok (HttpRequest HttpBody)) :=
  match extractHeader req.headers cfg.authHeader with
  | none => .ok ⟨none, req⟩
  | some (rawVal, strippedHeaders) =>
    if (lookupHeader strippedHeaders cfg.authHeader).isSome then
      .error "duplicate authorization header"
    else
      match stripAuthScheme cfg.scheme rawVal with
      | none => .error "invalid authorization scheme"
      | some rawTok =>
        match tokCodec.ofText rawTok with
        | .error msg => .error s!"malformed session token: {msg}"
        | .ok tok => .ok ⟨some tok, { req with headers := strippedHeaders }⟩

/-- Server-side HTTP transport middleware bridging `HttpWire HttpBody` onto `StatelessF`,
precompiling `RouteTrie.compile api` once for state-miss hints. -/
@[simps]
def bearerServerMiddleware {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    Middleware (HttpWire HttpBody)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError) :=
  let trie := RouteTrie.compile api
  { toFun := fun req ↦
      match parseBearerRequest cfg tokCodec req with
      | .error msg =>
        FreeM.pure (tagAuthError cfg .badToken (HttpError.unauthorized msg))
      | .ok env =>
        FreeM.liftBind (P := StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
            TokErr RouteError) env fun
          | .error err =>
            FreeM.pure (authErrorToHttpResponseWithHint trie.routeHintIgnoringGuards
              cfg env.token.isSome env.body err)
          | .ok acc => FreeM.pure (attachNewToken cfg tokCodec acc) }

/-- Extract the `"message"` string field from a JSON `HttpError` body when present. -/
def extractErrorMessage (body : HttpBody) : Option String :=
  match body with
  | .json j => (j.getObjValAs? String "message").toOption
  | _ => none

/-- Parse an HTTP `Allow` header value (comma-separated method names) using RFC 9110
case-sensitive matching via `Std.Http.Method.ofString?`, ignoring lowercase or unrecognized
tokens. -/
def parseAllowHeader (val : String) : List Std.Http.Method :=
  (val.splitOn ",").filterMap fun seg ↦ Std.Http.Method.ofString? seg.trimAscii.toString

/-- Decode a wire `HttpResponse` back into the `StatelessF` response type, preserving distinct
`401`/`403`/`404`/`405`/`400` errors and rejecting duplicate `newTokenHeader` values. -/
def decodeBearerResponse {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (resp : HttpResponse HttpBody) :
    Except (AuthError String RouteError) (Accepted Tok (HttpResponse HttpBody)) :=
  match lookupHeader resp.headers cfg.authErrorHeader with
  | some rawTag =>
    match AuthErrorTag.ofHeaderValue? rawTag with
    | some .badToken =>
      .error (.badToken ((extractErrorMessage resp.body).getD "invalid session token"))
    | some .expired => .error .expired
    | some .replayed => .error .replayed
    | some .unauthenticated => .error (.badRequest .unauthorized)
    | some .forbidden => .error (.badRequest .forbidden)
    | some .notFound => .error (.badRequest .notFound)
    | some .methodNotAllowed =>
      let allowed := parseAllowHeader ((lookupHeader resp.headers "allow").getD "")
      .error (.badRequest (.methodNotAllowed allowed))
    | some .badRequest =>
      let msg := (extractErrorMessage resp.body).getD s!"HTTP {resp.status.toCode}"
      .error (.badRequest (.badRequest msg))
    | none => .error (.badToken s!"auth error: {rawTag}")
  | none =>
    match extractHeader resp.headers cfg.newTokenHeader with
    | none => .ok ⟨resp, none⟩
    | some (rawTok, strippedHeaders) =>
      if (lookupHeader strippedHeaders cfg.newTokenHeader).isSome then
        .error (.badToken "duplicate response token header")
      else
        match tokCodec.ofText rawTok with
        | .ok tok => .ok ⟨{ resp with headers := strippedHeaders }, some tok⟩
        | .error msg => .error (.badToken s!"malformed response token: {msg}")

/-- Polynomial lens embedding client `Envelope` requests onto `HttpWire HttpBody`. -/
def bearerClientLens {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    Lens (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)
      (HttpWire HttpBody) where
  toFunA env :=
    match env.token with
    | none => env.body
    | some tok =>
      let val := formatAuthScheme cfg.scheme (tokCodec.toText tok)
      { env.body with headers := (normalizeHeaderName cfg.authHeader, val) :: env.body.headers }
  toFunB _ resp := decodeBearerResponse cfg tokCodec resp

/-- Client-side HTTP transport middleware bridging `StatelessF` onto `HttpWire HttpBody`. -/
def bearerClientMiddleware {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    Middleware (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)
      (HttpWire HttpBody) :=
  Middleware.ofLens (bearerClientLens cfg tokCodec)

/-! ## Soundness and charge-bound theorems -/

/-- `bearerServerMiddleware` invokes `StatelessF` at most once per HTTP request. -/
theorem bearerServerMiddleware_withinCharge {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    (bearerServerMiddleware (TokErr := TokErr) api cfg tokCodec).WithinCharge
      (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [bearerServerMiddleware_apply]
  cases parseBearerRequest cfg tokCodec req with
  | error _ => simp
  | ok _ => exact ⟨Nat.le_refl _, fun | .error _ => Nat.le_refl _ | .ok _ => Nat.le_refl _⟩

/-- `bearerClientMiddleware` issues exactly one `HttpWire` request per `Envelope`. -/
theorem bearerClientMiddleware_withinCharge {Tok : Type}
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    (bearerClientMiddleware cfg tokCodec).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  Handler.withinCharge_ofLens (bearerClientLens cfg tokCodec) (fun _ ↦ 1)

/-- Round-trip: decoding an accepted HTTP response attached by `attachNewToken` recovers
the exact `Accepted` payload and optional successor token when headers do not collide. -/
theorem decodeBearerResponse_attachNewToken {Tok : Type}
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) [tokCodec.Lawful]
    (hDistinct : normalizeHeaderName cfg.newTokenHeader ≠ normalizeHeaderName cfg.authErrorHeader)
    (acc : Accepted Tok (HttpResponse HttpBody))
    (hNoErr : lookupHeader acc.body.headers cfg.authErrorHeader = none)
    (hNoTok : lookupHeader acc.body.headers cfg.newTokenHeader = none) :
    decodeBearerResponse cfg tokCodec (attachNewToken cfg tokCodec acc) = .ok acc := by
  rcases acc with ⟨body, newTok⟩
  cases newTok with
  | none =>
    simp only [attachNewToken, decodeBearerResponse, hNoErr]
    rw [extractHeader_eq_none_of_lookupHeader_none cfg.newTokenHeader body.headers hNoTok]
  | some tok =>
    have hErrNone : lookupHeader
        ((normalizeHeaderName cfg.newTokenHeader, tokCodec.toText tok) :: body.headers)
        cfg.authErrorHeader = none := by
      rw [lookupHeader_cons_of_ne _ _ (by
        simpa [normalizeHeaderName, asciiToLower_idem] using hDistinct)]
      exact hNoErr
    simp [attachNewToken, decodeBearerResponse, hErrNone, hNoTok]

/-- Round-trip: `.expired` auth errors decode back to `.error .expired`. -/
theorem decodeBearerResponse_authError_expired {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req .expired) =
      .error .expired := by
  simp [authErrorToHttpResponse, authErrorToHttpResponseWithHint, tagAuthError,
    tagAuthErrorHeader, AuthErrorTag.toHeaderValue, AuthErrorTag.ofHeaderValue?,
    decodeBearerResponse]

/-- Round-trip: `.replayed` auth errors decode back to `.error .replayed`. -/
theorem decodeBearerResponse_authError_replayed {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req .replayed) =
      .error .replayed := by
  simp [authErrorToHttpResponse, authErrorToHttpResponseWithHint, tagAuthError,
    tagAuthErrorHeader, AuthErrorTag.toHeaderValue, AuthErrorTag.ofHeaderValue?,
    decodeBearerResponse]

/-- Round-trip: `.unauthorized` route errors decode back to `.error (.badRequest .unauthorized)`. -/
theorem decodeBearerResponse_authError_unauthorized {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req
          (.badRequest .unauthorized)) =
      .error (.badRequest .unauthorized) := by
  simp [authErrorToHttpResponse, authErrorToHttpResponseWithHint, classifyRouteErrorWith,
    tagAuthError, tagAuthErrorHeader, AuthErrorTag.ofRouteError, AuthErrorTag.toHeaderValue,
    AuthErrorTag.ofHeaderValue?, decodeBearerResponse]

/-- Round-trip: `.forbidden` route errors decode back to `.error (.badRequest .forbidden)`. -/
theorem decodeBearerResponse_authError_forbidden {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req
          (.badRequest .forbidden)) =
      .error (.badRequest .forbidden) := by
  simp [authErrorToHttpResponse, authErrorToHttpResponseWithHint, classifyRouteErrorWith,
    tagAuthError, tagAuthErrorHeader, AuthErrorTag.ofRouteError, AuthErrorTag.toHeaderValue,
    AuthErrorTag.ofHeaderValue?, decodeBearerResponse]

private theorem lookupHeader_allow_after_tag (cfg : BearerConfig)
    (hNotAllow : normalizeHeaderName cfg.authErrorHeader ≠ "allow")
    (allowVal : String) (extra : List (String × String))
    (hextra : ∀ p ∈ extra, normalizeHeaderName p.1 ≠ "allow") :
    lookupHeader ((normalizeHeaderName cfg.authErrorHeader, "method_not_allowed") ::
      (extra ++ [("allow", allowVal)])) "allow" = some allowVal := by
  have hall : normalizeHeaderName "allow" = "allow" := by decide
  rw [lookupHeader_cons_of_ne _ _ (by
    simpa [normalizeHeaderName, asciiToLower_idem, hall] using hNotAllow)]
  induction extra with
  | nil => simp [lookupHeader, normalizeHeaderName, asciiToLower]
  | cons p ps ih =>
    simp only [List.cons_append]
    rw [lookupHeader_cons_of_ne _ _ (by
      simpa [hall] using hextra p List.mem_cons_self)]
    exact ih fun q hq ↦ hextra q (List.mem_cons_of_mem _ hq)

/-- Exact state-miss classification round-trip: a `.notFound` miss on a path existing in another
state encodes as `401` (`!hadToken`) or `403` (`hadToken`), a disallowed method preserves `Allow`
(expressed via `parseAllowHeader` since `Std.Http.Method.ofString?` is opaque under `module`
visibility), and a genuinely missing path decodes as `.notFound`. -/
theorem decodeBearerResponse_routeMiss_roundtrip {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hNotAllow : normalizeHeaderName cfg.authErrorHeader ≠ "allow")
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req (.badRequest .notFound)) =
      match api.routeHintIgnoringGuards req with
      | .notFound => .error (.badRequest .notFound)
      | .methodNotAllowed allowed =>
        .error (.badRequest (.methodNotAllowed
          (parseAllowHeader (String.intercalate ", " (allowed.eraseDups.map toString)))))
      | .matched =>
        .error (.badRequest (if hadToken then .forbidden else .unauthorized)) := by
  cases h : api.routeHintIgnoringGuards req with
  | notFound =>
    simp [authErrorToHttpResponse, authErrorToHttpResponseWithHint, classifyRouteErrorWith,
      tagAuthError, tagAuthErrorHeader, AuthErrorTag.ofRouteError, AuthErrorTag.toHeaderValue,
      AuthErrorTag.ofHeaderValue?, decodeBearerResponse, h]
  | methodNotAllowed allowed =>
    set allowVal := String.intercalate ", " (allowed.eraseDups.map toString)
    set wwwAuth : List (String × String) :=
      if Std.Http.Status.methodNotAllowed.toCode == 401 && !cfg.scheme.isEmpty then
        [("www-authenticate", cfg.scheme)] else []
    have hTag : lookupHeader ((normalizeHeaderName cfg.authErrorHeader, "method_not_allowed") ::
        (wwwAuth ++ [("allow", allowVal)])) cfg.authErrorHeader = some "method_not_allowed" := by
      simp [lookupHeader, normalizeHeaderName, asciiToLower_idem]
    have hAllow := lookupHeader_allow_after_tag cfg hNotAllow allowVal wwwAuth (by
      intro p hp
      dsimp only [wwwAuth] at hp
      split at hp <;> simp_all [normalizeHeaderName, asciiToLower])
    simp only [authErrorToHttpResponse, authErrorToHttpResponseWithHint, classifyRouteErrorWith,
      tagAuthError, tagAuthErrorHeader, AuthErrorTag.ofRouteError, AuthErrorTag.toHeaderValue,
      RouteError.toHttpError, HttpError.methodNotAllowed, HttpError.toHttpResponse,
      decodeBearerResponse, h, List.cons_append]
    rw [hTag, hAllow]
    simp [AuthErrorTag.ofHeaderValue?, allowVal]
  | matched =>
    cases hadToken <;>
      simp [authErrorToHttpResponse, authErrorToHttpResponseWithHint, classifyRouteErrorWith,
        tagAuthError, tagAuthErrorHeader, AuthErrorTag.ofRouteError, AuthErrorTag.toHeaderValue,
        AuthErrorTag.ofHeaderValue?, decodeBearerResponse, h]

/-- General one-step evaluation law for `bearerClientMiddleware` composed over
`bearerServerMiddleware` in any lawful monad `m`. -/
theorem bearerClient_apply_bearerServer_apply {m : Type → Type v} [Monad m] [LawfulMonad m]
    {S Tok TokErr : Type} (api : ApiSpec S S) (cfg : BearerConfig)
    (tokCodec : TokenTextCodec Tok) [tokCodec.Lawful]
    (srv : Handler m (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    (env : Envelope Tok (HttpRequest HttpBody))
    (hNoAuth : lookupHeader env.body.headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, env.token = some t → (tokCodec.toText t).toList.head? ≠ some ' ') :
    ((bearerClientMiddleware cfg tokCodec).andThen
      (bearerServerMiddleware api cfg tokCodec)).apply srv env =
      (srv env) >>= fun
        | .error err =>
          pure (decodeBearerResponse cfg tokCodec
            (authErrorToHttpResponseWithHint (RouteTrie.compile api).routeHintIgnoringGuards
              cfg env.token.isSome env.body err))
        | .ok acc =>
          pure (decodeBearerResponse cfg tokCodec (attachNewToken cfg tokCodec acc)) := by
  rw [bearerClientMiddleware, Middleware.apply_andThen, Middleware.ofLens_apply]
  rcases env with ⟨tok?, body⟩
  dsimp only [Handler.comapLens_apply, Middleware.apply, Handler.comp_apply]
  have hParse : parseBearerRequest cfg tokCodec
      ((bearerClientLens cfg tokCodec).toFunA ⟨tok?, body⟩) = .ok ⟨tok?, body⟩ := by
    cases tok? with
    | none =>
      simp [bearerClientLens, parseBearerRequest,
        extractHeader_eq_none_of_lookupHeader_none cfg.authHeader body.headers hNoAuth]
    | some tok =>
      simp [bearerClientLens, parseBearerRequest, hNoAuth,
        stripAuthScheme_formatAuthScheme cfg.scheme (tokCodec.toText tok) (hNoLeadSp tok rfl)]
  rw [bearerServerMiddleware_apply, hParse]
  simp only [bearerClientLens, freeM_liftM_liftBind, map_eq_pure_bind, bind_assoc]
  congr 1; funext r; cases r <;> simp

/-- **End-to-end bearer HTTP round-trip on accepted responses.** -/
theorem bearerClient_apply_bearerServer_ok {m : Type → Type v} [Monad m] [LawfulMonad m]
    {S Tok TokErr : Type} (api : ApiSpec S S) (cfg : BearerConfig)
    (tokCodec : TokenTextCodec Tok) [tokCodec.Lawful]
    (hDistinct : normalizeHeaderName cfg.newTokenHeader ≠ normalizeHeaderName cfg.authErrorHeader)
    (srv : Handler m (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    (env : Envelope Tok (HttpRequest HttpBody))
    (acc : Accepted Tok (HttpResponse HttpBody))
    (hNoAuth : lookupHeader env.body.headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, env.token = some t → (tokCodec.toText t).toList.head? ≠ some ' ')
    (hNoErr : lookupHeader acc.body.headers cfg.authErrorHeader = none)
    (hNoTok : lookupHeader acc.body.headers cfg.newTokenHeader = none)
    (hok : srv env = pure (.ok acc)) :
    ((bearerClientMiddleware cfg tokCodec).andThen
      (bearerServerMiddleware api cfg tokCodec)).apply srv env = pure (.ok acc) := by
  rw [bearerClient_apply_bearerServer_apply api cfg tokCodec srv env hNoAuth hNoLeadSp, hok,
    pure_bind]
  dsimp only
  rw [decodeBearerResponse_attachNewToken cfg tokCodec hDistinct acc hNoErr hNoTok]

end PolyFunServer.Auth
