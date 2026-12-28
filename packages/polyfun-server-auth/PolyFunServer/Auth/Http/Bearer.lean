module

public import PolyFunServer.Auth.Http.Codec

/-!
# Bearer / session-header HTTP middleware

Maps `StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError`
onto `HttpWire HttpBody` while preserving distinct `401`/`403`/`404`/`405`/`400` tags
and keeping typed `Except E α` endpoint responses separate from protocol-level auth errors.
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

/-- Machine-readable header tag for `AuthError` preserving all `RouteError` variants
(`401` `"unauthenticated"`, `403` `"forbidden"`, `404` `"not_found"`, `405`
`"method_not_allowed"`, and `400` `"bad_request"`). -/
def authErrorTag {TokErr : Type} : AuthError TokErr RouteError → String
  | .badToken _ => "bad_token"
  | .expired => "expired"
  | .replayed => "replayed"
  | .badRequest .unauthorized => "unauthenticated"
  | .badRequest .forbidden => "forbidden"
  | .badRequest .notFound => "not_found"
  | .badRequest (.methodNotAllowed _) => "method_not_allowed"
  | .badRequest (.badRequest _) => "bad_request"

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

/-- Map an `AuthError` to an HTTP response, consulting `api.routeHintIgnoringGuards` on
state-dependent route misses so routes existing in another state emit `401`
(`"unauthenticated"`) or `403` (`"forbidden"`), truly unknown paths emit `404`
(`"not_found"`), and disallowed methods emit `405` (`"method_not_allowed"`) with `Allow`. -/
def authErrorToHttpResponse {S TokErr : Type} (api : ApiSpec S S) (cfg : BearerConfig)
    (hadToken : Bool) (req : HttpRequest HttpBody) (err : AuthError TokErr RouteError) :
    HttpResponse HttpBody :=
  let (tag, baseErr) : String × HttpError :=
    match err with
    | .badToken _ => (authErrorTag err, HttpError.unauthorized "invalid session token")
    | .expired => (authErrorTag err, HttpError.unauthorized "session token expired")
    | .replayed => (authErrorTag err, HttpError.conflict "session token already consumed")
    | .badRequest .unauthorized =>
      (authErrorTag err, HttpError.unauthorized "authentication required")
    | .badRequest .forbidden =>
      (authErrorTag err, HttpError.forbidden "endpoint not available in current session state")
    | .badRequest (.badRequest detail) => (authErrorTag err, HttpError.badRequest detail)
    | .badRequest .notFound | .badRequest (.methodNotAllowed _) =>
      match api.routeHintIgnoringGuards req with
      | .notFound =>
        (authErrorTag (TokErr := TokErr) (.badRequest .notFound),
          HttpError.notFound "Route not found")
      | .methodNotAllowed allowed =>
        (authErrorTag (TokErr := TokErr) (.badRequest (.methodNotAllowed allowed)),
          HttpError.methodNotAllowed allowed)
      | .matched =>
        if hadToken then
          (authErrorTag (TokErr := TokErr) (.badRequest .forbidden),
            HttpError.forbidden "endpoint not available in current session state")
        else
          (authErrorTag (TokErr := TokErr) (.badRequest .unauthorized),
            HttpError.unauthorized "authentication required")
  tagAuthErrorHeader cfg tag baseErr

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

/-- Server-side HTTP transport middleware bridging `HttpWire HttpBody` onto
`StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError`. -/
@[simps]
def bearerServerMiddleware {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) :
    Middleware (HttpWire HttpBody)
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError) where
  toFun req :=
    match parseBearerRequest cfg tokCodec req with
    | .error msg =>
      FreeM.pure (tagAuthErrorHeader cfg "bad_token" (HttpError.unauthorized msg))
    | .ok env =>
      FreeM.liftBind (P := StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
          TokErr RouteError) env fun
        | .error err =>
          FreeM.pure (authErrorToHttpResponse api cfg env.token.isSome env.body err)
        | .ok acc => FreeM.pure (attachNewToken cfg tokCodec acc)

/-- Extract the `"message"` string field from a JSON `HttpError` body when present. -/
def extractErrorMessage (body : HttpBody) : Option String :=
  match body with
  | .json j => (j.getObjValAs? String "message").toOption
  | _ => none

/-- Parse a standard HTTP method token into `Std.Http.Method`. -/
def parseHttpMethod : String → Option Std.Http.Method
  | "GET" => some .get
  | "HEAD" => some .head
  | "POST" => some .post
  | "PUT" => some .put
  | "DELETE" => some .delete
  | "CONNECT" => some .connect
  | "OPTIONS" => some .options
  | "TRACE" => some .trace
  | "PATCH" => some .patch
  | _ => none

/-- Parse an HTTP `Allow` header value (comma-separated method names) into `Std.Http.Method`s. -/
def parseAllowHeader (val : String) : List Std.Http.Method :=
  (val.splitOn ",").filterMap fun seg ↦ parseHttpMethod seg.trimAscii.toString

/-- Decode a wire `HttpResponse` back into the `StatelessF` response type, preserving
distinct `401` (`.unauthorized`), `403` (`.forbidden`), `404` (`.notFound`), `405`
(`.methodNotAllowed`), and `400` (`.badRequest`) errors and rejecting duplicate
`newTokenHeader` values. -/
def decodeBearerResponse {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (resp : HttpResponse HttpBody) :
    Except (AuthError String RouteError) (Accepted Tok (HttpResponse HttpBody)) :=
  match lookupHeader resp.headers cfg.authErrorHeader with
  | some "bad_token" =>
    .error (.badToken ((extractErrorMessage resp.body).getD "invalid session token"))
  | some "expired" => .error .expired
  | some "replayed" => .error .replayed
  | some "unauthenticated" => .error (.badRequest .unauthorized)
  | some "forbidden" => .error (.badRequest .forbidden)
  | some "not_found" => .error (.badRequest .notFound)
  | some "method_not_allowed" =>
    let allowed := parseAllowHeader ((lookupHeader resp.headers "allow").getD "")
    .error (.badRequest (.methodNotAllowed allowed))
  | some "bad_request" =>
    let msg := (extractErrorMessage resp.body).getD s!"HTTP {resp.status.toCode}"
    .error (.badRequest (.badRequest msg))
  | some tag => .error (.badToken s!"auth error: {tag}")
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

/-- Client-side HTTP transport middleware bridging
`StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError` onto
`HttpWire HttpBody`. -/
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
the exact `Accepted` payload and optional successor token whenever the response body does
not collide with `authErrorHeader` (or `newTokenHeader` when `newToken = none`). -/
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
  simp [authErrorToHttpResponse, authErrorTag, tagAuthErrorHeader, decodeBearerResponse]

/-- Round-trip: `.replayed` auth errors decode back to `.error .replayed`. -/
theorem decodeBearerResponse_authError_replayed {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req .replayed) =
      .error .replayed := by
  simp [authErrorToHttpResponse, authErrorTag, tagAuthErrorHeader, decodeBearerResponse]

/-- Round-trip: `.unauthorized` route errors decode back to `.error (.badRequest .unauthorized)`. -/
theorem decodeBearerResponse_authError_unauthorized {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req
          (.badRequest .unauthorized)) =
      .error (.badRequest .unauthorized) := by
  simp [authErrorToHttpResponse, authErrorTag, tagAuthErrorHeader, decodeBearerResponse]

/-- Round-trip: `.forbidden` route errors decode back to `.error (.badRequest .forbidden)`. -/
theorem decodeBearerResponse_authError_forbidden {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req
          (.badRequest .forbidden)) =
      .error (.badRequest .forbidden) := by
  simp [authErrorToHttpResponse, authErrorTag, tagAuthErrorHeader, decodeBearerResponse]

/-- Exact state-miss classification round-trip: a `.notFound` miss on a path that exists in
another state encodes as `401` (when `!hadToken`) or `403` (when `hadToken`) and decodes back
to `.unauthorized` or `.forbidden` respectively; a genuinely missing path decodes as `.notFound`. -/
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
    simp [authErrorToHttpResponse, authErrorTag, tagAuthErrorHeader, decodeBearerResponse, h]
  | methodNotAllowed allowed =>
    have hne : normalizeHeaderName (normalizeHeaderName cfg.authErrorHeader) ≠
        normalizeHeaderName "allow" := by
      simpa [normalizeHeaderName, asciiToLower_idem, show asciiToLower "allow" = "allow" by
        decide] using hNotAllow
    have hAllowBase : lookupHeader
        [("allow", String.intercalate ", " (allowed.eraseDups.map toString))] "allow" =
        some (String.intercalate ", " (allowed.eraseDups.map toString)) := by
      simp [lookupHeader, normalizeHeaderName, asciiToLower]
    simp only [authErrorToHttpResponse, authErrorTag, tagAuthErrorHeader, decodeBearerResponse, h,
      HttpError.methodNotAllowed, HttpError.toHttpResponse]
    by_cases hc : (Std.Http.Status.methodNotAllowed.toCode == 401 && !cfg.scheme.isEmpty) = true
    · simp only [hc, ↓reduceIte, List.cons_append, List.nil_append]
      have h1 : lookupHeader
          ((normalizeHeaderName cfg.authErrorHeader, "method_not_allowed") ::
            ("www-authenticate", cfg.scheme) ::
            [("allow", String.intercalate ", " (allowed.eraseDups.map toString))])
          cfg.authErrorHeader = some "method_not_allowed" := by
        simp [lookupHeader, normalizeHeaderName, asciiToLower_idem]
      have h2 : lookupHeader
          ((normalizeHeaderName cfg.authErrorHeader, "method_not_allowed") ::
            ("www-authenticate", cfg.scheme) ::
            [("allow", String.intercalate ", " (allowed.eraseDups.map toString))])
          "allow" = some (String.intercalate ", " (allowed.eraseDups.map toString)) := by
        rw [lookupHeader_cons_of_ne _ _ hne, lookupHeader_cons_of_ne _ _ (by decide)]
        exact hAllowBase
      simp [h1, h2]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have h1 : lookupHeader
          ((normalizeHeaderName cfg.authErrorHeader, "method_not_allowed") ::
            [("allow", String.intercalate ", " (allowed.eraseDups.map toString))])
          cfg.authErrorHeader = some "method_not_allowed" := by
        simp [lookupHeader, normalizeHeaderName, asciiToLower_idem]
      have h2 : lookupHeader
          ((normalizeHeaderName cfg.authErrorHeader, "method_not_allowed") ::
            [("allow", String.intercalate ", " (allowed.eraseDups.map toString))])
          "allow" = some (String.intercalate ", " (allowed.eraseDups.map toString)) := by
        rw [lookupHeader_cons_of_ne _ _ hne]
        exact hAllowBase
      simp [h1, h2]
  | matched =>
    cases hadToken <;>
      simp [authErrorToHttpResponse, authErrorTag, tagAuthErrorHeader, decodeBearerResponse, h]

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
            (authErrorToHttpResponse api cfg env.token.isSome env.body err))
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
  congr 1
  funext r
  cases r <;> simp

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
