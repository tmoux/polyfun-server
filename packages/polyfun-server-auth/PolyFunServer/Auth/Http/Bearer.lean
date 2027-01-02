module

public import PolyFunServer.Auth.Http.Codec

/-!
# Bearer / session-header HTTP middleware

Maps `AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError`
onto `HttpWire HttpBody` while preserving distinct `401`/`403`/`404`/`405`/`400`/`500` tags
via `AuthErrorTag`, reusing `RouteError.toHttpError`, precompiling `RouteTrie` for
state-miss hints, and parsing `Allow` headers through `Std.Http.Method.ofString?`.
-/

@[expose] public section

namespace PolyFunServer.Auth

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Api

/-- Shared error-tagging configuration for HTTP session-token transports. -/
structure AuthErrorConfig where
  /-- Response header tagging protocol-level authentication errors so clients can
  distinguish them from typed `Except E α` endpoint responses. -/
  authErrorHeader : String := "x-auth-error"
  /-- Optional `WWW-Authenticate` challenge scheme emitted on `401 Unauthorized` responses. -/
  challengeScheme? : Option String := none
  deriving DecidableEq, Repr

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
  /-- Optional upper bound on raw serialized bearer token byte length before decoding. -/
  maxTokenBytes? : Option Nat := some 16384
  deriving DecidableEq, Repr

/-- Project a `BearerConfig` onto its shared `AuthErrorConfig`. -/
def BearerConfig.toErrorConfig (cfg : BearerConfig) : AuthErrorConfig :=
  { authErrorHeader := cfg.authErrorHeader
    challengeScheme? := if cfg.scheme.isEmpty then none else some cfg.scheme }

/-- Typed machine-readable header tags emitted in `AuthErrorConfig.authErrorHeader`. -/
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
  /-- Token authorizer policy configuration failed to evaluate (`500`). -/
  | policyError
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
  | .policyError => "policy_error"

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
  | "policy_error" => some .policyError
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
  | .requestError re => ofRouteError re

end AuthErrorTag

/-- Exposed kernel-reducible `401 Unauthorized` check on `Std.Http.Status`. -/
def isUnauthorizedStatus : Std.Http.Status → Bool
  | .unauthorized => true
  | .other c => c.code == 401
  | _ => false

/-- Render an `HttpError` tagged with `cfg.authErrorHeader` and, on `401 Unauthorized`,
a `www-authenticate` challenge header when `cfg.challengeScheme?` is non-empty. -/
def tagAuthErrorHeader (cfg : AuthErrorConfig) (tag : String) (err : HttpError) :
    HttpResponse HttpBody :=
  let resp := err.toHttpResponse
  let wwwAuth :=
    match cfg.challengeScheme? with
    | some scheme =>
      if isUnauthorizedStatus err.status && !scheme.isEmpty then [("www-authenticate", scheme)]
      else []
    | none => []
  { resp with headers := (normalizeHeaderName cfg.authErrorHeader, tag) :: wwwAuth ++ resp.headers }

/-- Render an `HttpError` tagged with a typed `AuthErrorTag`. -/
def tagAuthError (cfg : AuthErrorConfig) (tag : AuthErrorTag) (err : HttpError) :
    HttpResponse HttpBody :=
  tagAuthErrorHeader cfg tag.toHeaderValue err

/-- `tagAuthError` always places `tag.toHeaderValue` at the head of `cfg.authErrorHeader`. -/
@[simp] theorem lookupHeader_tagAuthError (cfg : AuthErrorConfig) (tag : AuthErrorTag)
    (err : HttpError) :
    lookupHeader (tagAuthError cfg tag err).headers cfg.authErrorHeader =
      some tag.toHeaderValue := by
  simp [tagAuthError, tagAuthErrorHeader, lookupHeader, normalizeHeaderName, asciiToLower_idem]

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
    (hint : HttpRequest HttpBody → ApiSpec.RouteHint) (cfg : AuthErrorConfig)
    (hadToken : Bool) (req : HttpRequest HttpBody) (err : AuthError TokErr RouteError) :
    HttpResponse HttpBody :=
  match err with
  | .badToken _ => tagAuthError cfg .badToken (HttpError.unauthorized "invalid session token")
  | .expired => tagAuthError cfg .expired (HttpError.unauthorized "session token expired")
  | .replayed => tagAuthError cfg .replayed (HttpError.conflict "session token already consumed")
  | .requestError re =>
    let re' := classifyRouteErrorWith hint hadToken req re
    tagAuthError cfg (AuthErrorTag.ofRouteError re') re'.toHttpError

/-- Map an `AuthError` to an HTTP response, consulting `api.routeHintIgnoringGuards` on
state-dependent route misses. -/
def authErrorToHttpResponse {S TokErr : Type} (api : ApiSpec S S) (cfg : AuthErrorConfig)
    (hadToken : Bool) (req : HttpRequest HttpBody) (err : AuthError TokErr RouteError) :
    HttpResponse HttpBody :=
  authErrorToHttpResponseWithHint api.routeHintIgnoringGuards cfg hadToken req err

/-- Attach a newly minted session token to the HTTP response headers when present. -/
def attachBearerToken {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (acc : TokenReply Tok (HttpResponse HttpBody)) : HttpResponse HttpBody :=
  match acc.newToken with
  | none => acc.body
  | some tok =>
    let tokHdr := (normalizeHeaderName cfg.newTokenHeader, tokCodec.toText tok)
    { acc.body with headers := tokHdr :: acc.body.headers }

/-- Parse and strip `cfg.authHeader` from an incoming `HttpRequest`, rejecting duplicate
authorization headers, unrecognized schemes, or malformed token payloads. -/
def parseBearerRequest {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (req : HttpRequest HttpBody) : Except String (TokenEnvelope Tok (HttpRequest HttpBody)) :=
  match extractHeader req.headers cfg.authHeader with
  | none => .ok ⟨none, req⟩
  | some (rawVal, strippedHeaders) =>
    if (lookupHeader strippedHeaders cfg.authHeader).isSome then
      .error "duplicate authorization header"
    else
      match stripAuthScheme cfg.scheme rawVal with
      | none => .error "invalid authorization scheme"
      | some rawTok =>
        if (cfg.maxTokenBytes?.any (rawTok.utf8ByteSize > ·)) then
          .error "session token exceeds maximum size"
        else
          match tokCodec.ofText rawTok with
          | .error msg => .error s!"malformed session token: {msg}"
          | .ok tok => .ok ⟨some tok, { req with headers := strippedHeaders }⟩

/-- Shared wire framing for session-token HTTP transports (Bearer headers or session cookies). -/
structure HttpTokenTransport (Tok : Type) where
  /-- Error-tagging configuration (`authErrorHeader`, optional `challengeScheme?`). -/
  errorCfg : AuthErrorConfig
  /-- Parse and strip the inbound session token from an HTTP request. -/
  parseRequest : HttpRequest HttpBody → Except String (TokenEnvelope Tok (HttpRequest HttpBody))
  /-- Inject an outbound session token onto an HTTP request. -/
  encodeRequest : TokenEnvelope Tok (HttpRequest HttpBody) → HttpRequest HttpBody
  /-- Attach a newly minted successor token onto an accepted HTTP response. -/
  attachToken : TokenReply Tok (HttpResponse HttpBody) → HttpResponse HttpBody
  /-- Extract and strip a newly minted successor token from a non-error HTTP response. -/
  extractToken : HttpResponse HttpBody →
    Except (AuthError String RouteError) (TokenReply Tok (HttpResponse HttpBody))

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

/-- Decode protocol-level authentication or routing errors from `authErrorHeader` when present.
`some .policyError` intentionally maps to `.badToken` on the client ADT to keep `AuthError`
unchanged (while the server emits HTTP `500` with `x-auth-error: policy_error`). -/
def decodeAuthErrorHeader (authErrorHeader : String) (resp : HttpResponse HttpBody) :
    Option (AuthError String RouteError) :=
  match lookupHeader resp.headers authErrorHeader with
  | none => none
  | some rawTag =>
    some <| match AuthErrorTag.ofHeaderValue? rawTag with
      | some .badToken =>
        .badToken ((extractErrorMessage resp.body).getD "invalid session token")
      | some .expired => .expired
      | some .replayed => .replayed
      | some .unauthenticated => .requestError .unauthorized
      | some .forbidden => .requestError .forbidden
      | some .notFound => .requestError .notFound
      | some .methodNotAllowed =>
        let allowed := parseAllowHeader ((lookupHeader resp.headers "allow").getD "")
        .requestError (.methodNotAllowed allowed)
      | some .badRequest =>
        let msg := (extractErrorMessage resp.body).getD s!"HTTP {resp.status.toCode}"
        .requestError (.badRequest msg)
      | some .policyError =>
        .badToken ((extractErrorMessage resp.body).getD "token policy evaluation failed")
      | none => .badToken "unrecognized auth error tag"

namespace HttpTokenTransport

/-- Server-side HTTP transport middleware bridging `HttpWire HttpBody` onto `AuthWire`,
precompiling `RouteTrie.compile api` once for state-miss hints. -/
@[simps]
def serverMiddleware {S Tok TokErr : Type}
    (tc : HttpTokenTransport Tok) (api : ApiSpec S S) :
    Middleware (HttpWire HttpBody)
      (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError) :=
  let trie := RouteTrie.compile api
  { toFun := fun req ↦
      match tc.parseRequest req with
      | .error msg =>
        FreeM.pure (tagAuthError tc.errorCfg .badToken (HttpError.unauthorized msg))
      | .ok env =>
        FreeM.liftBind (P := AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
            TokErr RouteError) env fun
          | .error err =>
            FreeM.pure (authErrorToHttpResponseWithHint trie.routeHintIgnoringGuards
              tc.errorCfg env.token.isSome env.body err)
          | .ok acc => FreeM.pure (tc.attachToken acc) }

/-- Decode a wire `HttpResponse` back into the `AuthWire` response type using shared
`authErrorHeader` decoding followed by `tc.extractToken`. -/
def decodeResponse {Tok : Type} (tc : HttpTokenTransport Tok) (resp : HttpResponse HttpBody) :
    Except (AuthError String RouteError) (TokenReply Tok (HttpResponse HttpBody)) :=
  match decodeAuthErrorHeader tc.errorCfg.authErrorHeader resp with
  | some err => .error err
  | none => tc.extractToken resp

/-- Polynomial lens embedding client `TokenEnvelope` requests onto `HttpWire HttpBody`. -/
def clientLens {Tok : Type} (tc : HttpTokenTransport Tok) :
    Lens (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)
      (HttpWire HttpBody) where
  toFunA := tc.encodeRequest
  toFunB _ resp := tc.decodeResponse resp

/-- Client-side HTTP transport middleware bridging `AuthWire` onto `HttpWire HttpBody`. -/
def clientMiddleware {Tok : Type} (tc : HttpTokenTransport Tok) :
    Middleware (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)
      (HttpWire HttpBody) :=
  Middleware.ofLens tc.clientLens

section Laws

variable {S Tok TokErr : Type}

/-- `HttpTokenTransport.serverMiddleware` invokes `AuthWire` at most once per HTTP request. -/
theorem serverMiddleware_withinCharge (tc : HttpTokenTransport Tok) (api : ApiSpec S S) :
    (tc.serverMiddleware (TokErr := TokErr) api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req; simp only [serverMiddleware_apply]
  cases tc.parseRequest req with
  | error _ => simp
  | ok _ => exact ⟨Nat.le_refl _, fun | .error _ => Nat.le_refl _ | .ok _ => Nat.le_refl _⟩

/-- `HttpTokenTransport.clientMiddleware` issues exactly one `HttpWire` request per envelope. -/
theorem clientMiddleware_withinCharge (tc : HttpTokenTransport Tok) :
    tc.clientMiddleware.WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  Handler.withinCharge_ofLens tc.clientLens (fun _ ↦ 1)

/-- General one-step evaluation law for `tc.clientMiddleware` composed over `tc.serverMiddleware`
in any lawful monad `m`. -/
theorem client_wrap_server_wrap {m : Type → Type v} [Monad m] [LawfulMonad m]
    (tc : HttpTokenTransport Tok) (api : ApiSpec S S)
    (srv : Handler m (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    (env : TokenEnvelope Tok (HttpRequest HttpBody))
    (hParse : tc.parseRequest (tc.encodeRequest env) = .ok env) :
    (tc.clientMiddleware.andThen (tc.serverMiddleware api)).wrap srv env =
      (srv env) >>= fun
        | .error err =>
          pure (tc.decodeResponse
            (authErrorToHttpResponseWithHint (RouteTrie.compile api).routeHintIgnoringGuards
              tc.errorCfg env.token.isSome env.body err))
        | .ok acc => pure (tc.decodeResponse (tc.attachToken acc)) := by
  rw [clientMiddleware, Middleware.wrap_andThen, Middleware.ofLens_wrap]
  dsimp only [Handler.comapLens_apply, Middleware.wrap, Handler.comp_apply, clientLens]
  rw [serverMiddleware_apply, hParse]
  simp only [FreeM.liftM_liftBind, map_eq_pure_bind, bind_assoc]
  congr 1; funext r; cases r <;> simp

/-- End-to-end HTTP round-trip on accepted responses for any `HttpTokenTransport`. -/
theorem client_wrap_server_ok {m : Type → Type v} [Monad m] [LawfulMonad m]
    (tc : HttpTokenTransport Tok) (api : ApiSpec S S)
    (srv : Handler m (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    (env : TokenEnvelope Tok (HttpRequest HttpBody))
    (acc : TokenReply Tok (HttpResponse HttpBody))
    (hParse : tc.parseRequest (tc.encodeRequest env) = .ok env)
    (hDecode : tc.decodeResponse (tc.attachToken acc) = .ok acc)
    (hok : srv env = pure (.ok acc)) :
    (tc.clientMiddleware.andThen (tc.serverMiddleware api)).wrap srv env = pure (.ok acc) := by
  rw [tc.client_wrap_server_wrap api srv env hParse, hok, pure_bind]
  exact congrArg pure hDecode

/-- Round-trip: `.expired` auth errors decode back to `.error .expired`. -/
theorem decodeResponse_authError_expired (tc : HttpTokenTransport Tok) (api : ApiSpec S S)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    tc.decodeResponse
        (authErrorToHttpResponse (TokErr := TokErr) api tc.errorCfg hadToken req .expired) =
      .error .expired := by
  simp [decodeResponse, decodeAuthErrorHeader, authErrorToHttpResponse,
    authErrorToHttpResponseWithHint]

/-- Round-trip: `.replayed` auth errors decode back to `.error .replayed`. -/
theorem decodeResponse_authError_replayed (tc : HttpTokenTransport Tok) (api : ApiSpec S S)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    tc.decodeResponse
        (authErrorToHttpResponse (TokErr := TokErr) api tc.errorCfg hadToken req .replayed) =
      .error .replayed := by
  simp [decodeResponse, decodeAuthErrorHeader, authErrorToHttpResponse,
    authErrorToHttpResponseWithHint]

/-- Round-trip: `.unauthorized` errors decode back to `.error (.requestError .unauthorized)`. -/
theorem decodeResponse_authError_unauthorized (tc : HttpTokenTransport Tok) (api : ApiSpec S S)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    tc.decodeResponse
        (authErrorToHttpResponse (TokErr := TokErr) api tc.errorCfg hadToken req
          (.requestError .unauthorized)) =
      .error (.requestError .unauthorized) := by
  simp [decodeResponse, decodeAuthErrorHeader, authErrorToHttpResponse,
    authErrorToHttpResponseWithHint, classifyRouteErrorWith, AuthErrorTag.ofRouteError]

/-- Round-trip: `.forbidden` errors decode back to `.error (.requestError .forbidden)`. -/
theorem decodeResponse_authError_forbidden (tc : HttpTokenTransport Tok) (api : ApiSpec S S)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    tc.decodeResponse
        (authErrorToHttpResponse (TokErr := TokErr) api tc.errorCfg hadToken req
          (.requestError .forbidden)) =
      .error (.requestError .forbidden) := by
  simp [decodeResponse, decodeAuthErrorHeader, authErrorToHttpResponse,
    authErrorToHttpResponseWithHint, classifyRouteErrorWith, AuthErrorTag.ofRouteError]

/-- Exact state-miss classification round-trip for any `HttpTokenTransport`. -/
theorem decodeResponse_routeMiss_roundtrip (tc : HttpTokenTransport Tok) (api : ApiSpec S S)
    (hNotAllow : normalizeHeaderName tc.errorCfg.authErrorHeader ≠ "allow")
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    tc.decodeResponse
        (authErrorToHttpResponse (TokErr := TokErr) api tc.errorCfg hadToken req
          (.requestError .notFound)) =
      match api.routeHintIgnoringGuards req with
      | .notFound => .error (.requestError .notFound)
      | .methodNotAllowed allowed =>
        .error (.requestError (.methodNotAllowed
          (parseAllowHeader (String.intercalate ", " (allowed.eraseDups.map toString)))))
      | .matched =>
        .error (.requestError (if hadToken then .forbidden else .unauthorized)) := by
  cases h : api.routeHintIgnoringGuards req with
  | notFound =>
    simp [authErrorToHttpResponse, authErrorToHttpResponseWithHint, classifyRouteErrorWith,
      decodeResponse, decodeAuthErrorHeader, AuthErrorTag.ofRouteError, h]
  | methodNotAllowed allowed =>
    have hall : normalizeHeaderName "allow" = "allow" := by decide
    have hne : normalizeHeaderName tc.errorCfg.authErrorHeader ≠ normalizeHeaderName "allow" := by
      simpa [hall] using hNotAllow
    have hAllow : lookupHeader
        (tagAuthError tc.errorCfg .methodNotAllowed
          (RouteError.methodNotAllowed allowed).toHttpError).headers
        "allow" = some (String.intercalate ", " (allowed.eraseDups.map toString)) := by
      simp only [tagAuthError, tagAuthErrorHeader, RouteError.toHttpError,
        HttpError.methodNotAllowed, HttpError.toHttpResponse, List.cons_append]
      rw [lookupHeader_cons_of_ne _ _ (by simpa [normalizeHeaderName, asciiToLower_idem] using hne)]
      cases tc.errorCfg.challengeScheme? <;>
        simp [isUnauthorizedStatus, lookupHeader, normalizeHeaderName, asciiToLower]
    simp [authErrorToHttpResponse, authErrorToHttpResponseWithHint, classifyRouteErrorWith,
      decodeResponse, decodeAuthErrorHeader, AuthErrorTag.ofRouteError, h, hAllow]
  | matched =>
    cases hadToken <;>
      simp [authErrorToHttpResponse, authErrorToHttpResponseWithHint, classifyRouteErrorWith,
        decodeResponse, decodeAuthErrorHeader, AuthErrorTag.ofRouteError, h]

end Laws

end HttpTokenTransport

/-- `HttpTokenTransport` for RFC 9110 `Authorization` / `x-session-token` headers. -/
def BearerConfig.transport {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    HttpTokenTransport Tok where
  errorCfg := cfg.toErrorConfig
  parseRequest := parseBearerRequest cfg tokCodec
  encodeRequest env :=
    match env.token with
    | none => env.body
    | some tok =>
      let val := formatAuthScheme cfg.scheme (tokCodec.toText tok)
      { env.body with headers := (normalizeHeaderName cfg.authHeader, val) :: env.body.headers }
  attachToken := attachBearerToken cfg tokCodec
  extractToken resp :=
    match extractHeader resp.headers cfg.newTokenHeader with
    | none => .ok ⟨resp, none⟩
    | some (rawTok, strippedHeaders) =>
      if (lookupHeader strippedHeaders cfg.newTokenHeader).isSome then
        .error (.badToken "duplicate response token header")
      else if cfg.maxTokenBytes?.any (rawTok.utf8ByteSize > ·) then
        .error (.badToken "response token exceeds maximum size")
      else
        match tokCodec.ofText rawTok with
        | .ok tok => .ok ⟨{ resp with headers := strippedHeaders }, some tok⟩
        | .error msg => .error (.badToken s!"malformed response token: {msg}")

/-- Server-side HTTP transport middleware bridging `HttpWire HttpBody` onto `AuthWire`,
precompiling `RouteTrie.compile api` once for state-miss hints. -/
def bearerServerMiddleware {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    Middleware (HttpWire HttpBody)
      (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError) :=
  (cfg.transport tokCodec).serverMiddleware api

/-- Unfolding lemma for `bearerServerMiddleware`. -/
@[simp] theorem bearerServerMiddleware_apply {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (req : HttpRequest HttpBody) :
    bearerServerMiddleware (TokErr := TokErr) api cfg tokCodec req =
      ((cfg.transport tokCodec).serverMiddleware api) req := rfl

/-- Decode a wire `HttpResponse` back into the `AuthWire` response type, preserving distinct
`401`/`403`/`404`/`405`/`400`/`500` errors and rejecting duplicate `newTokenHeader` values. -/
def decodeBearerResponse {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (resp : HttpResponse HttpBody) :
    Except (AuthError String RouteError) (TokenReply Tok (HttpResponse HttpBody)) :=
  (cfg.transport tokCodec).decodeResponse resp

/-- Polynomial lens embedding client `TokenEnvelope` requests onto `HttpWire HttpBody`. -/
def bearerClientLens {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    Lens (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)
      (HttpWire HttpBody) :=
  (cfg.transport tokCodec).clientLens

/-- Client-side HTTP transport middleware bridging `AuthWire` onto `HttpWire HttpBody`. -/
def bearerClientMiddleware {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    Middleware (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)
      (HttpWire HttpBody) :=
  (cfg.transport tokCodec).clientMiddleware

/-! ## Soundness and charge-bound theorems -/

section Laws

variable {S Tok TokErr : Type}

/-- `bearerServerMiddleware` invokes `AuthWire` at most once per HTTP request. -/
theorem bearerServerMiddleware_withinCharge
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    (bearerServerMiddleware (TokErr := TokErr) api cfg tokCodec).WithinCharge
      (fun _ ↦ 1) (fun _ ↦ 1) :=
  (cfg.transport tokCodec).serverMiddleware_withinCharge api

/-- `bearerClientMiddleware` issues exactly one `HttpWire` request per envelope. -/
theorem bearerClientMiddleware_withinCharge (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    (bearerClientMiddleware cfg tokCodec).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  (cfg.transport tokCodec).clientMiddleware_withinCharge

private theorem parseBearerRequest_encodeRequest (cfg : BearerConfig)
    (tokCodec : TokenTextCodec Tok) [tokCodec.Lawful]
    (env : TokenEnvelope Tok (HttpRequest HttpBody))
    (hNoAuth : lookupHeader env.body.headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, env.token = some t → (tokCodec.toText t).toList.head? ≠ some ' ')
    (hTokSize : ∀ t, env.token = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false) :
    parseBearerRequest cfg tokCodec ((cfg.transport tokCodec).encodeRequest env) = .ok env := by
  rcases env with ⟨_ | tok, body⟩
  · simp [BearerConfig.transport, parseBearerRequest,
      extractHeader_eq_none_of_lookupHeader_none cfg.authHeader body.headers hNoAuth]
  · simp [BearerConfig.transport, parseBearerRequest, hNoAuth,
      stripAuthScheme_formatAuthScheme cfg.scheme (tokCodec.toText tok) (hNoLeadSp tok rfl),
      hTokSize tok rfl]

/-- Round-trip: decoding an accepted HTTP response attached by `attachBearerToken` recovers
the exact `TokenReply` payload and optional successor token when headers do not collide. -/
theorem decodeBearerResponse_attachBearerToken (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    [tokCodec.Lawful]
    (hDistinct : normalizeHeaderName cfg.newTokenHeader ≠ normalizeHeaderName cfg.authErrorHeader)
    (acc : TokenReply Tok (HttpResponse HttpBody))
    (hNoErr : lookupHeader acc.body.headers cfg.authErrorHeader = none)
    (hNoTok : lookupHeader acc.body.headers cfg.newTokenHeader = none)
    (hNewTokSize : ∀ t, acc.newToken = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false) :
    decodeBearerResponse cfg tokCodec (attachBearerToken cfg tokCodec acc) = .ok acc := by
  rcases acc with ⟨body, _ | tok⟩
  · simp only [decodeBearerResponse, HttpTokenTransport.decodeResponse, decodeAuthErrorHeader,
      attachBearerToken, BearerConfig.transport, BearerConfig.toErrorConfig, hNoErr]
    rw [extractHeader_eq_none_of_lookupHeader_none cfg.newTokenHeader body.headers hNoTok]
  · have hErrNone : lookupHeader
        ((normalizeHeaderName cfg.newTokenHeader, tokCodec.toText tok) :: body.headers)
        cfg.authErrorHeader = none := by
      rw [lookupHeader_cons_of_ne _ _ (by
        simpa [normalizeHeaderName, asciiToLower_idem] using hDistinct)]
      exact hNoErr
    simp [decodeBearerResponse, HttpTokenTransport.decodeResponse, decodeAuthErrorHeader,
      attachBearerToken, BearerConfig.transport, BearerConfig.toErrorConfig, hErrNone, hNoTok,
      hNewTokSize tok rfl]

/-- Round-trip: `.expired` auth errors decode back to `.error .expired`. -/
theorem decodeBearerResponse_authError_expired (api : ApiSpec S S) (cfg : BearerConfig)
    (tokCodec : TokenTextCodec Tok) (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg.toErrorConfig hadToken req .expired) =
      .error .expired :=
  (cfg.transport tokCodec).decodeResponse_authError_expired api hadToken req

/-- Round-trip: `.replayed` auth errors decode back to `.error .replayed`. -/
theorem decodeBearerResponse_authError_replayed (api : ApiSpec S S) (cfg : BearerConfig)
    (tokCodec : TokenTextCodec Tok) (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg.toErrorConfig hadToken req .replayed) =
      .error .replayed :=
  (cfg.transport tokCodec).decodeResponse_authError_replayed api hadToken req

/-- Round-trip: `.unauthorized` errors decode back to `.error (.requestError .unauthorized)`. -/
theorem decodeBearerResponse_authError_unauthorized (api : ApiSpec S S) (cfg : BearerConfig)
    (tokCodec : TokenTextCodec Tok) (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg.toErrorConfig hadToken req
          (.requestError .unauthorized)) =
      .error (.requestError .unauthorized) :=
  (cfg.transport tokCodec).decodeResponse_authError_unauthorized api hadToken req

/-- Round-trip: `.forbidden` errors decode back to `.error (.requestError .forbidden)`. -/
theorem decodeBearerResponse_authError_forbidden (api : ApiSpec S S) (cfg : BearerConfig)
    (tokCodec : TokenTextCodec Tok) (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg.toErrorConfig hadToken req
          (.requestError .forbidden)) =
      .error (.requestError .forbidden) :=
  (cfg.transport tokCodec).decodeResponse_authError_forbidden api hadToken req

/-- Exact state-miss classification round-trip for Bearer transport. -/
theorem decodeBearerResponse_routeMiss_roundtrip (api : ApiSpec S S) (cfg : BearerConfig)
    (tokCodec : TokenTextCodec Tok)
    (hNotAllow : normalizeHeaderName cfg.authErrorHeader ≠ "allow")
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg.toErrorConfig hadToken req
          (.requestError .notFound)) =
      match api.routeHintIgnoringGuards req with
      | .notFound => .error (.requestError .notFound)
      | .methodNotAllowed allowed =>
        .error (.requestError (.methodNotAllowed
          (parseAllowHeader (String.intercalate ", " (allowed.eraseDups.map toString)))))
      | .matched =>
        .error (.requestError (if hadToken then .forbidden else .unauthorized)) :=
  (cfg.transport tokCodec).decodeResponse_routeMiss_roundtrip api hNotAllow hadToken req

/-- General one-step evaluation law for `bearerClientMiddleware` composed over
`bearerServerMiddleware` in any lawful monad `m`. -/
theorem bearerClient_wrap_bearerServer_wrap {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) [tokCodec.Lawful]
    (srv : Handler m (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    (env : TokenEnvelope Tok (HttpRequest HttpBody))
    (hNoAuth : lookupHeader env.body.headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, env.token = some t → (tokCodec.toText t).toList.head? ≠ some ' ')
    (hTokSize : ∀ t, env.token = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false) :
    ((bearerClientMiddleware cfg tokCodec).andThen
      (bearerServerMiddleware api cfg tokCodec)).wrap srv env =
      (srv env) >>= fun
        | .error err =>
          pure (decodeBearerResponse cfg tokCodec
            (authErrorToHttpResponseWithHint (RouteTrie.compile api).routeHintIgnoringGuards
              cfg.toErrorConfig env.token.isSome env.body err))
        | .ok acc =>
          pure (decodeBearerResponse cfg tokCodec (attachBearerToken cfg tokCodec acc)) :=
  (cfg.transport tokCodec).client_wrap_server_wrap api srv env
    (parseBearerRequest_encodeRequest cfg tokCodec env hNoAuth hNoLeadSp hTokSize)

/-- **End-to-end bearer HTTP round-trip on accepted responses.** -/
theorem bearerClient_wrap_bearerServer_ok {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) [tokCodec.Lawful]
    (hDistinct : normalizeHeaderName cfg.newTokenHeader ≠ normalizeHeaderName cfg.authErrorHeader)
    (srv : Handler m (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    (env : TokenEnvelope Tok (HttpRequest HttpBody))
    (acc : TokenReply Tok (HttpResponse HttpBody))
    (hNoAuth : lookupHeader env.body.headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, env.token = some t → (tokCodec.toText t).toList.head? ≠ some ' ')
    (hTokSize : ∀ t, env.token = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false)
    (hNewTokSize : ∀ t, acc.newToken = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false)
    (hNoErr : lookupHeader acc.body.headers cfg.authErrorHeader = none)
    (hNoTok : lookupHeader acc.body.headers cfg.newTokenHeader = none)
    (hok : srv env = pure (.ok acc)) :
    ((bearerClientMiddleware cfg tokCodec).andThen
      (bearerServerMiddleware api cfg tokCodec)).wrap srv env = pure (.ok acc) :=
  (cfg.transport tokCodec).client_wrap_server_ok api srv env acc
    (parseBearerRequest_encodeRequest cfg tokCodec env hNoAuth hNoLeadSp hTokSize)
    (decodeBearerResponse_attachBearerToken cfg tokCodec hDistinct acc hNoErr hNoTok hNewTokSize)
    hok

end Laws

end PolyFunServer.Auth
