module

public import Std.Sync.Mutex
public import PolyFunServer.Api
public import PolyFunServer.Auth.Client
public import PolyFunServer.Auth.Reference

/-!
# HTTP transport adapter for session-token authentication

Bridges stateful `PolyFunServer.Api.ApiSpec S S` specifications and `PolyFunServer.Auth`
stateless session compilation onto the `HttpWire HttpBody` polynomial functor:

* `ApiSpec.toProtocolCodec` and `ApiSpec.toProtocolCodec_lawful`: turns any stateful
  `ApiSpec S S` into a `ProtocolCodec` over `HttpRequest HttpBody` / `HttpResponse HttpBody`
  (lawful whenever `api.Lawful` and `∀ s, api.WellFormedAt s = true`).
* `TokenTextCodec` (with lawful `TokenTextCodec.sealedToken`): wire text serialization for
  tokens carried in HTTP headers.
* `BearerConfig`, `bearerServerMiddleware`, `bearerClientMiddleware`: HTTP header transport
  carrying bearer/session tokens on requests (with RFC 9110 case-insensitive scheme matching
  and duplicate-header rejection), rotated tokens on responses, and structured HTTP auth error
  responses (`401` + `WWW-Authenticate` / `403` / `404` / `405` / `409` / `400`) without
  colliding with typed `Except E α` endpoint responses.
* `mountPublicAndSession`: combines a public stateless `ApiSpec` with an authenticated
  session handler on a single `HttpWire HttpBody`, merging `405 Allow` methods on shared paths.
* `SessionClientError`, `Endpoint.SessionClientT`, `Endpoint.toSessionClient`,
  `ApiSpec.SessionClientT`, `ApiSpec.toSessionClient`: derives curried typed session HTTP
  clients directly from any stateful `ApiSpec S_in S_out`, with `Endpoint.callSession_ok`
  proving lossless response recovery on accepted wire calls.
* `mkServerBackend`, `concurrentRefInfra`, `concurrentRefBackend`, `mkConcurrentRefBackend`:
  modular production assembly and `Std.Mutex`-synchronized in-memory reference `IO` backends.
-/

@[expose] public section

namespace PolyFunServer.Api.ApiSpec

open PolyFunServer.Core PolyFunServer.Auth

/-- Compile a stateful `ApiSpec S S` into a `ProtocolCodec` over `HttpRequest HttpBody`
and `HttpResponse HttpBody`, preserving `RouteError` (`400`/`404`/`405`). -/
def toProtocolCodec {S : Type} (api : ApiSpec S S) (init : S)
    (hb : api.BorrowStays := by api_borrow_stays) :
    ProtocolCodec (api.toProtocol init hb) (HttpRequest HttpBody) (HttpResponse HttpBody)
      RouteError where
  encodeReq s req := api.encodeRequestAt s req
  decodeReq s req := (api.matchRequestAt s req).toExcept
  encodeResp s req resp := api.encodeResponseAt s req resp
  decodeResp s req resp :=
    (api.decodeResponseAt s req resp).mapError fun e ↦ .badRequest (reprStr e)

/-- `ApiSpec.toProtocolCodec` is lawful whenever `api` is lawful and well-formed at every
protocol state (permitting the same path/method in disjoint states). -/
theorem toProtocolCodec_lawful {S : Type} (api : ApiSpec S S) (init : S)
    (hb : api.BorrowStays := by api_borrow_stays)
    (hl : api.Lawful := by api_lawful)
    (hwf : ∀ s, api.WellFormedAt s = true := by
      intro s
      exact PolyFunServer.Api.ApiSpec.wellFormedAt_of_globallyWellFormed _ (by decide) s) :
    (api.toProtocolCodec init hb).Lawful where
  decodeReq_encodeReq s r := by
    simp [toProtocolCodec, toProtocol,
      ApiSpec.matchRequestAt_encodeRequestAt api hl s (hwf s) r, MatchResult.toExcept]
  decodeResp_encodeResp s r b := by
    simp [toProtocolCodec, toProtocol,
      ApiSpec.decodeResponseAt_encodeResponseAt api hl s r b, Except.mapError]

end PolyFunServer.Api.ApiSpec

namespace PolyFunServer.Auth

universe uA v

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Api

/-! ## Wire token text codec and header helpers -/

/-- Text serialization codec for carrying tokens in HTTP headers. -/
structure TokenTextCodec (Tok : Type) where
  /-- Serialize a token to an HTTP header value. -/
  toText : Tok → String
  /-- Parse a token from an HTTP header value. -/
  ofText : String → Except String Tok

/-- Lawfulness: `ofText` inverts `toText`. -/
class TokenTextCodec.Lawful {Tok : Type} (codec : TokenTextCodec Tok) : Prop where
  /-- Parsing a serialized token recovers it. -/
  ofText_toText : ∀ t, codec.ofText (codec.toText t) = .ok t

attribute [simp] TokenTextCodec.Lawful.ofText_toText

/-- Canonical text codec for `PolyFunServer.Seal.SealedToken`. -/
def TokenTextCodec.sealedToken : TokenTextCodec SealedToken where
  toText := SealedToken.toText
  ofText s := (SealedToken.ofText s).mapError reprStr

instance : TokenTextCodec.sealedToken.Lawful where
  ofText_toText t := by
    simp [TokenTextCodec.sealedToken, SealedToken.ofText_toText, Except.mapError]

/-- Format an HTTP `Authorization` header value from a scheme name and token string.
When `scheme` is empty, returns `tokText` directly; otherwise returns `scheme ++ " " ++ tokText`. -/
def formatAuthScheme (scheme tokText : String) : String :=
  if scheme.isEmpty then tokText else scheme ++ " " ++ tokText

/-- Strip an RFC 9110 §11.1 case-insensitive authentication scheme and one or more ASCII
spaces (`1*SP`) from `rawVal`. When `scheme` is empty, returns `some rawVal`. -/
def stripAuthScheme (scheme rawVal : String) : Option String :=
  if scheme.isEmpty then
    some rawVal
  else
    let s := (asciiToLower scheme).toList
    let r := rawVal.toList
    if s.isPrefixOf (r.map Char.toLower) then
      match r.drop s.length with
      | ' ' :: rest => some (String.ofList (rest.dropWhile (· == ' ')))
      | _ => none
    else
      none

private theorem isPrefixOf_append_self {α : Type} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) : l₁.isPrefixOf (l₁ ++ l₂) = true := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem stripAuthScheme_formatAuthScheme (scheme tok : String)
    (hNoLeadingSp : tok.toList.head? ≠ some ' ') :
    stripAuthScheme scheme (formatAuthScheme scheme tok) = some tok := by
  by_cases hs : scheme.isEmpty
  · simp [stripAuthScheme, formatAuthScheme, hs]
  · simp only [stripAuthScheme, formatAuthScheme, hs, Bool.false_eq_true, ↓reduceIte,
      asciiToLower, String.toList_append, String.toList_ofList, List.map_append,
      List.append_assoc, List.length_map, isPrefixOf_append_self]
    have hdrop : (scheme.toList ++ (" ".toList ++ tok.toList)).drop scheme.toList.length =
        ' ' :: tok.toList := by
      rw [List.drop_left]
      rfl
    rw [hdrop]
    cases htok : tok.toList with
    | nil =>
      have : tok = "" := by
        simpa [htok] using (String.ofList_toList (s := tok)).symm
      subst this; rfl
    | cons c cs =>
      simp only [htok, List.head?_cons, ne_eq, Option.some.injEq] at hNoLeadingSp
      have hne : (c == ' ') = false := beq_eq_false_iff_ne.mpr hNoLeadingSp
      simp only [List.dropWhile_cons, hne, Bool.false_eq_true, ↓reduceIte]
      rw [← htok]
      simp

theorem extractHeader_eq_none_of_lookupHeader_none (name : String) :
    ∀ (hs : List (String × String)), lookupHeader hs name = none →
      extractHeader hs name = none
  | [], _ => rfl
  | (k, v) :: rest, h => by
    simp only [lookupHeader, List.find?] at h
    cases heq : (normalizeHeaderName k == normalizeHeaderName name) with
    | true => simp [heq] at h
    | false =>
      simp only [heq, Option.map_eq_none_iff] at h
      have hrest := extractHeader_eq_none_of_lookupHeader_none name rest (by
        simp [lookupHeader, h])
      simp only [extractHeader, extractHeader.go, heq] at hrest ⊢
      simp [hrest]

/-! ## Bearer / session-header HTTP middleware -/

/-- HTTP header layout for session-token transport. -/
structure BearerConfig where
  /-- Request header carrying the client's current session token. -/
  authHeader : String := "authorization"
  /-- Authentication scheme name (without trailing space, e.g. `"Bearer"`). Matched
  ASCII case-insensitively per RFC 9110 §11.1 and emitted in `WWW-Authenticate` on `401`. -/
  scheme : String := "Bearer"
  /-- Response header carrying a newly minted successor session token. -/
  newTokenHeader : String := "x-session-token"
  /-- Response header tagging protocol-level authentication errors so clients can
  distinguish them from typed `Except E α` endpoint responses. -/
  authErrorHeader : String := "x-auth-error"
  deriving DecidableEq, Repr

/-- Machine-readable header tag for `AuthError` preserving all `RouteError` variants. -/
def authErrorTag {TokErr : Type} : AuthError TokErr RouteError → String
  | .badToken _ => "bad_token"
  | .expired => "expired"
  | .replayed => "replayed"
  | .badRequest .notFound => "not_found"
  | .badRequest (.methodNotAllowed _) => "method_not_allowed"
  | .badRequest (.badRequest _) => "bad_request"

/-- Render an `HttpError` tagged with `cfg.authErrorHeader` and, on `401 Unauthorized`,
an RFC 9110 §15.5.2 `www-authenticate` challenge header when `cfg.scheme` is non-empty. -/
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
state-dependent route misses (`.notFound` and `.methodNotAllowed`) so routes that exist in
another protocol state return `401` (with `WWW-Authenticate`) or `403`, while truly unknown
paths return `404` and disallowed methods across all states return `405` with merged `Allow`. -/
def authErrorToHttpResponse {S TokErr : Type} (api : ApiSpec S S) (cfg : BearerConfig)
    (hadToken : Bool) (req : HttpRequest HttpBody) (err : AuthError TokErr RouteError) :
    HttpResponse HttpBody :=
  let baseErr : HttpError :=
    match err with
    | .badToken _ => HttpError.unauthorized "invalid session token"
    | .expired => HttpError.unauthorized "session token expired"
    | .replayed => HttpError.conflict "session token already consumed"
    | .badRequest (.badRequest detail) => HttpError.badRequest detail
    | .badRequest .notFound | .badRequest (.methodNotAllowed _) =>
      match api.routeHintIgnoringGuards req with
      | .notFound => HttpError.notFound "Route not found"
      | .methodNotAllowed allowed => HttpError.methodNotAllowed allowed
      | .matched =>
        if hadToken then
          HttpError.forbidden "endpoint not available in current session state"
        else
          HttpError.unauthorized "authentication required"
  tagAuthErrorHeader cfg (authErrorTag err) baseErr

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
`StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError`.
Compose with `compile` via `(bearerServerMiddleware api cfg tokCodec).andThen (compile ...)`. -/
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

/-- Decode a wire `HttpResponse` back into the `StatelessF` response type.

Responses carrying `cfg.authErrorHeader` are decoded back into the corresponding `AuthError`
(preserving `.expired`, `.replayed`, `.notFound`, `.methodNotAllowed` with `Allow`, and error
messages). Responses *without* `cfg.authErrorHeader` — including typed `Except E α` non-2xx
endpoint responses — are returned as `.ok ⟨innerResp, newToken?⟩` so downstream endpoint
decoders can recover typed domain errors without dropping session state. -/
def decodeBearerResponse {Tok : Type} (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (resp : HttpResponse HttpBody) :
    Except (AuthError String RouteError) (Accepted Tok (HttpResponse HttpBody)) :=
  match lookupHeader resp.headers cfg.authErrorHeader with
  | some "bad_token" =>
    .error (.badToken ((extractErrorMessage resp.body).getD "invalid session token"))
  | some "expired" => .error .expired
  | some "replayed" => .error .replayed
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
`HttpWire HttpBody`. Compose under `clientMiddleware` for typed HTTP session clients. -/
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
    (hNoTok : acc.newToken = none → lookupHeader acc.body.headers cfg.newTokenHeader = none) :
    decodeBearerResponse cfg tokCodec (attachNewToken cfg tokCodec acc) = .ok acc := by
  rcases acc with ⟨body, newTok⟩
  cases newTok with
  | none =>
    simp only [attachNewToken, decodeBearerResponse, hNoErr]
    rw [extractHeader_eq_none_of_lookupHeader_none cfg.newTokenHeader body.headers (hNoTok rfl)]
  | some tok =>
    have hErrNone : lookupHeader
        ((normalizeHeaderName cfg.newTokenHeader, tokCodec.toText tok) :: body.headers)
        cfg.authErrorHeader = none := by
      rw [lookupHeader_cons_of_ne _ _ (by
        simpa [normalizeHeaderName, asciiToLower_idem] using hDistinct)]
      exact hNoErr
    simp [attachNewToken, decodeBearerResponse, hErrNone]

/-- Error round-trip: `expired`, `replayed`, and `notFound` auth errors survive HTTP encoding
and `decodeBearerResponse` losslessly. -/
theorem decodeBearerResponse_authError_expired {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req .expired) =
      .error .expired := by
  simp [authErrorToHttpResponse, tagAuthErrorHeader, authErrorTag, decodeBearerResponse]

theorem decodeBearerResponse_authError_replayed {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req .replayed) =
      .error .replayed := by
  simp [authErrorToHttpResponse, tagAuthErrorHeader, authErrorTag, decodeBearerResponse]

theorem decodeBearerResponse_authError_notFound {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (hadToken : Bool) (req : HttpRequest HttpBody) :
    decodeBearerResponse cfg tokCodec
        (authErrorToHttpResponse (TokErr := TokErr) api cfg hadToken req (.badRequest .notFound)) =
      .error (.badRequest .notFound) := by
  simp [authErrorToHttpResponse, tagAuthErrorHeader, authErrorTag, decodeBearerResponse]

/-- General one-step evaluation law for `bearerClientMiddleware` composed over
`bearerServerMiddleware` in any lawful monad `m` (including stateful `StateT` and `IO`
servers), whenever the inner request does not already carry `cfg.authHeader` and serialized
tokens have no leading space. -/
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
  simp only [bearerClientLens, FreeM.liftM_liftBind, map_eq_pure_bind, bind_assoc]
  congr 1
  funext r
  cases r <;> simp

/-- **End-to-end bearer HTTP round-trip on accepted responses.** For any lawful token text
codec and accepted `StatelessF` response, `bearerClientMiddleware` composed over
`bearerServerMiddleware` recovers the exact `Accepted` result. -/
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
    (hNoTok : acc.newToken = none → lookupHeader acc.body.headers cfg.newTokenHeader = none)
    (hok : srv env = pure (.ok acc)) :
    ((bearerClientMiddleware cfg tokCodec).andThen
      (bearerServerMiddleware api cfg tokCodec)).apply srv env = pure (.ok acc) := by
  rw [bearerClient_apply_bearerServer_apply api cfg tokCodec srv env hNoAuth hNoLeadSp, hok,
    pure_bind]
  dsimp only
  rw [decodeBearerResponse_attachNewToken cfg tokCodec hDistinct acc hNoErr hNoTok]

/-! ## Derived curried session HTTP clients (`SessionClientT` / `toSessionClient`) -/

/-- Default error type returned by a derived session HTTP client call. -/
inductive SessionClientError : Type where
  /-- Protocol-level authentication or routing rejection (`401`/`403`/`404`/`405`/`409`). -/
  | auth (err : AuthError String RouteError)
  /-- Wire response failed to decode into the endpoint's expected typed response. -/
  | decode (status : Std.Http.Status) (err : DecodeError)
  deriving BEq, Repr

/-- Curried session HTTP client type for a single endpoint `ep`, reusing `Endpoint.HandlerT`:
* For `.pred _` guards, takes `Option Tok` followed by curried request parameters.
* For `.prism C _` guards, takes `Option Tok` and expected guard context `(c : C)` followed by
  curried request parameters. The context `c` is *not* sent on the wire (the server authenticates
  exclusively from `tok?`), but lets the client state and verify dependent `ep.Resp c p` /
  `WireRep` refinements locally without unsealing the opaque token.

Returns `m (Except err Resp × Option Tok)`, always preserving the updated session token even when
response decoding fails (matching `clientMiddleware`):
* On `.borrow` calls, no new token is minted and `tok?` is preserved.
* On `.consume` calls, the server rotates to `newTok?` (which is returned even if decoding fails,
  so the caller's session is never stranded).
* On `.spawn` calls, the newly spawned token is returned while `tok?` also remains valid
  server-side.
* On protocol-level auth errors (`401`/`403`/`409`/etc.), `tok?` is preserved alongside `.error`. -/
@[reducible] def _root_.PolyFunServer.Api.Endpoint.SessionClientT {S_in S_out : Type}
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError)
    (ep : Endpoint S_in S_out) : Type v :=
  Option Tok → ep.HandlerT (fun α ↦ m (Except err α × Option Tok))

/-- Invoke a single stateful endpoint through a bearer-wrapped `StatelessF` client handler,
returning `(typedResp, nextTok?)` where `nextTok?` always preserves any rotated successor token
even when `ep.decodeResponse` fails. -/
def _root_.PolyFunServer.Api.Endpoint.callSession {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? : Option Tok) (c : ep.guard.Ctx) (p : RequestSpec.Params ep.parts) :
    m (Except err (ep.Resp c p) × Option Tok) := do
  match ← sessClient ⟨tok?, ep.encodeRequest p⟩ with
  | .error authErr => pure (.error (onAuth authErr), tok?)
  | .ok ⟨bodyResp, newTok?⟩ =>
    let nextTok? := newTok?.or tok?
    match ep.decodeResponse c p bodyResp with
    | .ok typedResp => pure (.ok typedResp, nextTok?)
    | .error decErr => pure (.error (onDecode bodyResp.status decErr), nextTok?)

/-- Effectful response recovery law for `Endpoint.callSession`: whenever `sessClient` runs `k`
and produces `.ok ⟨ep.encodeResponse resp, newTok?⟩` for a lawful endpoint `ep`, `callSession`
recovers `(.ok resp, newTok?.or tok?)` with the exact same monadic effect `k`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_map_ok {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (ep : Endpoint S_in S_out) [hl : ep.Lawful]
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? : Option Tok) (c : ep.guard.Ctx) (p : RequestSpec.Params ep.parts)
    (k : m (ep.Resp c p × Option Tok))
    (hok : sessClient ⟨tok?, ep.encodeRequest p⟩ =
      (fun x ↦ .ok ⟨ep.encodeResponse x.1, x.2⟩) <$> k) :
    ep.callSession onAuth onDecode sessClient tok? c p =
      (fun x ↦ (.ok x.1, x.2.or tok?)) <$> k := by
  simp only [Endpoint.callSession, hok, map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1; funext ⟨resp, newTok?⟩
  simp [Endpoint.decodeResponse, Endpoint.encodeResponse,
    hl.respCodecLawful.decode_encode, hl.refine_roundtrip, bind, Except.bind]

/-- Pure-step specialization of `Endpoint.callSession_map_ok`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_ok {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (ep : Endpoint S_in S_out) [hl : ep.Lawful]
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? newTok? : Option Tok) (c : ep.guard.Ctx) (p : RequestSpec.Params ep.parts)
    (resp : ep.Resp c p)
    (hok : sessClient ⟨tok?, ep.encodeRequest p⟩ = pure (.ok ⟨ep.encodeResponse resp, newTok?⟩)) :
    ep.callSession onAuth onDecode sessClient tok? c p = pure (.ok resp, newTok?.or tok?) := by
  simpa using ep.callSession_map_ok onAuth onDecode sessClient tok? c p
    (pure (resp, newTok?)) (by simpa using hok)

/-- Auth-error propagation law for `Endpoint.callSession`: protocol-level `AuthError`s preserve
`tok?` and map cleanly through `onAuth`. -/
theorem _root_.PolyFunServer.Api.Endpoint.callSession_error {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? : Option Tok) (c : ep.guard.Ctx) (p : RequestSpec.Params ep.parts)
    (authErr : AuthError String RouteError)
    (herr : sessClient ⟨tok?, ep.encodeRequest p⟩ = pure (.error authErr)) :
    ep.callSession onAuth onDecode sessClient tok? c p = pure (.error (onAuth authErr), tok?) := by
  simp [Endpoint.callSession, herr]

/-- Derive a curried session HTTP client for a single endpoint `ep` directly from a
`StatelessF` client handler and custom error mappers `(onAuth, onDecode)`. -/
def _root_.PolyFunServer.Api.Endpoint.toSessionClientOfStateless {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    ep.SessionClientT m Tok err :=
  match ep with
  | { guard := .pred _, .. } =>
    fun tok? ↦ Endpoint.mkParam (m := fun α ↦ m (Except err α × Option Tok)) fun p ↦
      Endpoint.callSession _ onAuth onDecode sessClient tok? PUnit.unit p
  | { guard := .prism _ _, .. } =>
    fun tok? c ↦ Endpoint.mkParam (m := fun α ↦ m (Except err α × Option Tok)) fun p ↦
      Endpoint.callSession _ onAuth onDecode sessClient tok? c p

/-- Invoking a derived curried session client via `Endpoint.invokeGuard` equals `callSession`. -/
theorem _root_.PolyFunServer.Api.Endpoint.invokeGuard_toSessionClientOfStateless
    {S_in S_out Tok err : Type} {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (tok? : Option Tok) (c : ep.guard.Ctx) (p : RequestSpec.Params ep.parts) :
    Endpoint.invokeGuard
      (ep.toSessionClientOfStateless onAuth onDecode sessClient tok?) c p =
      ep.callSession onAuth onDecode sessClient tok? c p := by
  cases ep with
  | mk guard parts method status RawResp respCodec Resp encodeResp decodeResp usage next summary =>
    cases guard with
    | pred _ => exact Endpoint.invokeParam_mkParam _ p
    | prism _ _ => exact Endpoint.invokeParam_mkParam _ p

/-- Derive a curried session HTTP client for a single endpoint `ep` from a wire
`Handler m (HttpWire HttpBody)` and custom error mappers `(onAuth, onDecode)`. -/
def _root_.PolyFunServer.Api.Endpoint.toSessionClientWith {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler m (HttpWire HttpBody)) :
    ep.SessionClientT m Tok err :=
  ep.toSessionClientOfStateless onAuth onDecode
    ((bearerClientMiddleware cfg tokCodec).apply wire)

/-- **End-to-end bearer HTTP session client round-trip on accepted responses.** Invoking a derived
curried session client against `bearerServerMiddleware` over a `StatelessF` server recovers the
exact typed (and refined) response `resp` and updated token `newTok?.or tok?`. -/
theorem _root_.PolyFunServer.Api.Endpoint.invokeGuard_toSessionClientWith_bearerServer_ok
    {S S_in S_out Tok TokErr err : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec S S) (ep : Endpoint S_in S_out) [hl : ep.Lawful]
    (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok) [tokCodec.Lawful]
    (hDistinct : normalizeHeaderName cfg.newTokenHeader ≠ normalizeHeaderName cfg.authErrorHeader)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (srv : Handler m (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    (tok? newTok? : Option Tok) (c : ep.guard.Ctx) (p : RequestSpec.Params ep.parts)
    (resp : ep.Resp c p)
    (hNoAuth : lookupHeader (ep.encodeRequest p).headers cfg.authHeader = none)
    (hNoLeadSp : ∀ t, tok? = some t → (tokCodec.toText t).toList.head? ≠ some ' ')
    (hNoErr : lookupHeader (ep.encodeResponse resp).headers cfg.authErrorHeader = none)
    (hNoTok : newTok? = none →
      lookupHeader (ep.encodeResponse resp).headers cfg.newTokenHeader = none)
    (hok : srv ⟨tok?, ep.encodeRequest p⟩ = pure (.ok ⟨ep.encodeResponse resp, newTok?⟩)) :
    Endpoint.invokeGuard
      (ep.toSessionClientWith cfg tokCodec onAuth onDecode
        ((bearerServerMiddleware api cfg tokCodec).apply srv) tok?) c p =
      pure (.ok resp, newTok?.or tok?) := by
  rw [Endpoint.toSessionClientWith, Endpoint.invokeGuard_toSessionClientOfStateless]
  apply ep.callSession_ok onAuth onDecode _ tok? newTok? c p resp
  rw [← Middleware.apply_andThen]
  exact bearerClient_apply_bearerServer_ok api cfg tokCodec hDistinct srv
    ⟨tok?, ep.encodeRequest p⟩ ⟨ep.encodeResponse resp, newTok?⟩
    hNoAuth hNoLeadSp hNoErr hNoTok hok

/-- Derive a curried session HTTP client for a single endpoint `ep` using `SessionClientError`. -/
def _root_.PolyFunServer.Api.Endpoint.toSessionClient {S_in S_out Tok : Type}
    {m : Type → Type v} [Monad m]
    (ep : Endpoint S_in S_out) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody)) :
    ep.SessionClientT m Tok SessionClientError :=
  ep.toSessionClientWith cfg tokCodec SessionClientError.auth SessionClientError.decode wire

/-- Curried session HTTP client bundle mirroring the `:<|>` tree structure of `api`. -/
@[reducible] def _root_.PolyFunServer.Api.ApiSpec.SessionClientT {S_in S_out : Type}
    (m : Type → Type v) (Tok : Type) (err : Type := SessionClientError) :
    ApiSpec S_in S_out → Type v
  | .empty => PUnit
  | .endpoint ep => ep.SessionClientT m Tok err
  | .alt l r => HandlerAlt (l.SessionClientT m Tok err) (r.SessionClientT m Tok err)

/-- Derive a curried session HTTP client bundle for an entire `ApiSpec` directly from a
`StatelessF` client handler and custom error mappers `(onAuth, onDecode)`. -/
def _root_.PolyFunServer.Api.ApiSpec.toSessionClientOfStateless {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (api : ApiSpec S_in S_out)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (sessClient : Handler m
      (StatelessF Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)) :
    api.SessionClientT m Tok err :=
  match api with
  | .empty => PUnit.unit
  | .endpoint ep => ep.toSessionClientOfStateless onAuth onDecode sessClient
  | .alt l r =>
    ⟨l.toSessionClientOfStateless onAuth onDecode sessClient,
     r.toSessionClientOfStateless onAuth onDecode sessClient⟩

/-- Derive a curried session HTTP client bundle for an entire `ApiSpec` with custom error
mappers `(onAuth, onDecode)`, applying `bearerClientMiddleware` once at the root. -/
def _root_.PolyFunServer.Api.ApiSpec.toSessionClientWith {S_in S_out Tok err : Type}
    {m : Type → Type v} [Monad m]
    (api : ApiSpec S_in S_out) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (onAuth : AuthError String RouteError → err)
    (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler m (HttpWire HttpBody)) :
    api.SessionClientT m Tok err :=
  api.toSessionClientOfStateless onAuth onDecode
    ((bearerClientMiddleware cfg tokCodec).apply wire)

/-- Derive a curried session HTTP client bundle for an entire `ApiSpec` using
`SessionClientError`. -/
def _root_.PolyFunServer.Api.ApiSpec.toSessionClient {S_in S_out Tok : Type}
    {m : Type → Type v} [Monad m]
    (api : ApiSpec S_in S_out) (cfg : BearerConfig) (tokCodec : TokenTextCodec Tok)
    (wire : Handler m (HttpWire HttpBody)) :
    api.SessionClientT m Tok SessionClientError :=
  api.toSessionClientWith cfg tokCodec SessionClientError.auth SessionClientError.decode wire

/-! ## Mounting public + session routes and concurrent `IO` backends -/

/-- Route incoming HTTP requests between a public stateless `publicApi` and an
authenticated `sessionApi`. Matches (including `400` parameter errors) on `publicApi` take
precedence; when `publicApi` returns `405` on a shared path, matches on `sessionApi` are
forwarded to `sessionHandler` and joint `405` misses merge `Allow` methods from both APIs. -/
@[simps]
def mountPublicAndSession {m : Type → Type v} [Pure m] {S : Type}
    (publicApi : ApiSpec PUnit PUnit) (sessionApi : ApiSpec S S)
    (publicHandler : Handler m (HttpWire HttpBody))
    (sessionHandler : Handler m (HttpWire HttpBody)) :
    Handler m (HttpWire HttpBody) where
  toFun req :=
    match publicApi.matchRequestAt PUnit.unit req with
    | .ok _ | .badRequest _ => publicHandler req
    | .methodNotAllowed m1 =>
      match sessionApi.routeHintIgnoringGuards req with
      | .matched => sessionHandler req
      | .methodNotAllowed m2 => pure (HttpError.methodNotAllowed (m1 ++ m2)).toHttpResponse
      | .notFound => publicHandler req
    | .notFound => sessionHandler req

/-- Assemble a `ServerInner` backend from modular effect handlers (e.g., plugging a
persistent database-backed `NullifierE` alongside a wall clock and HMAC sealer). -/
def mkServerBackend {m : Type → Type v} {S Id Time Tok TokErr : Type}
    {P : Protocol.{0, uA, 0} S}
    (app : Handler m (WithCtx (Option (TokenClaims S Id Time)) P.toIPFunctor.sigmaPFunctor))
    (clock : Handler m (ClockE Time))
    (nullifier : Handler m (NullifierE Id Time))
    (issue : Handler m (IssueE S Time Tok))
    (verify : Handler m (VerifyE S Id Time Tok TokErr)) :
    Handler m (ServerInner P Id Time Tok TokErr) :=
  Handler.sum app
    (Handler.sum clock (Handler.sum nullifier (Handler.sum issue verify)))

/-- Thread-safe in-memory reference `IO` handler for `Infra` backed by a `Std.Mutex RefStore`.
Note: `RefStore.spent : List Nat` performs linear membership checks and grows with consumed
tokens, so this is intended for tests and prototypes; production deployments should assemble
a database-backed `NullifierE` and `IssueE` via `mkServerBackend`. -/
def concurrentRefInfra {S Time Tok Seed Err : Type}
    (store : Std.Mutex RefStore) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    Handler IO (Infra S Nat Time Tok Err) :=
  let hClock : Handler IO (ClockE Time) := ⟨fun _ ↦ clock⟩
  let hNull : Handler IO (NullifierE Nat Time) :=
    ⟨fun q ↦ store.atomically do
      let st ← get
      if q.1 ∈ st.spent then
        pure false
      else
        set { st with spent := q.1 :: st.spent }
        pure true⟩
  let hIssue : Handler IO (IssueE S Time Tok) :=
    ⟨fun q ↦ do
      let id ← store.atomically do
        let st ← get
        set { st with counter := st.counter + 1 }
        pure st.counter
      pure (B.mint ⟨q.1, id, q.2⟩ (seed id))⟩
  let hVerify : Handler IO (VerifyE S Nat Time Tok Err) :=
    ⟨fun tok ↦ pure (B.verify tok)⟩
  Handler.sum hClock (Handler.sum hNull (Handler.sum hIssue hVerify))

/-- Thread-safe in-memory reference `IO` backend for `ServerInner`, pairing a context-ignoring
application server `srv` with `concurrentRefInfra`. -/
def concurrentRefBackend {S Time Tok Seed Err : Type} {P : Protocol.{0, uA, 0} S}
    (srv : P.Server IO) (store : Std.Mutex RefStore) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    Handler IO (ServerInner P Nat Time Tok Err) :=
  Handler.sum (WithCtx.ignoring (Option (TokenClaims S Nat Time)) srv)
    (concurrentRefInfra store clock B seed)

/-- Allocate a fresh `Std.Mutex RefStore` and construct a `concurrentRefBackend` in `IO`. -/
def mkConcurrentRefBackend {S Time Tok Seed Err : Type} {P : Protocol.{0, 0, 0} S}
    (srv : P.Server IO) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    IO (Handler IO (ServerInner P Nat Time Tok Err)) := do
  let store ← Std.Mutex.new ({} : RefStore)
  pure (concurrentRefBackend srv store clock B seed)

end PolyFunServer.Auth
