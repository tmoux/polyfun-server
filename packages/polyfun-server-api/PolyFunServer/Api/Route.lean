module

public import PolyFunServer.Api.Compile

/-!
# Two-phase HTTP routing and wire codecs

Implements pure, total request/response encoding and two-phase HTTP routing for
any `ApiSpec S_in S_out`:

1. **Path & method matching** (`PathPattern.matchesPath`, `RoutePattern.disjoint`),
   distinguishing `404 Not Found` from `405 Method Not Allowed` (collecting all
   allowed methods for the matched path) and `400 Bad Request` (path and method
   matched, parameter decoding failed).
2. **Typed request encoding/decoding** (`encodeParts`, `decodeParts`) built
   right-to-left so path segments appear in natural order and lookup proofs stay
   strictly structural.
3. **Cross-state route inspection** (`routeHintIgnoringGuards`), enabling session
   authentication middleware to return `401`/`403` for routes valid in another
   protocol state while returning `404` for nonexistent paths.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-! ## Path and route patterns -/

namespace PathPattern

/-- Match a static path pattern against decoded request path segments. -/
def matchesPath : List PathSeg → List String → Bool
  | [], [] => true
  | [.captureAll _], _ => true
  | .captureAll _ :: _, _ => false
  | .lit s :: ps, seg :: segs => s == seg && matchesPath ps segs
  | .capture _ :: ps, _ :: segs => matchesPath ps segs
  | _, _ => false

/-- Decidable sufficient condition guaranteeing two path patterns can never match
the same request path: either their lengths differ (without a `.captureAll` suffix),
or they disagree on some literal segment at the same position before any `.captureAll`. -/
def disjoint : List PathSeg → List PathSeg → Bool
  | [], [] => false
  | .captureAll _ :: _, _ | _, .captureAll _ :: _ => false
  | .lit s₁ :: r₁, .lit s₂ :: r₂ => s₁ != s₂ || disjoint r₁ r₂
  | _ :: r₁, _ :: r₂ => disjoint r₁ r₂
  | _, _ => true

end PathPattern

/-- Static route pattern `(method, pathPattern)` identifying an endpoint on the wire. -/
abbrev RoutePattern := Std.Http.Method × List PathSeg

namespace RoutePattern

/-- Extract the `RoutePattern` of an endpoint. -/
def ofEndpoint {S_in S_out : Type} (ep : Endpoint S_in S_out) : RoutePattern :=
  (ep.method, RequestSpec.pathPattern ep.parts)

/-- Two route patterns are disjoint iff their HTTP methods differ or their path
patterns are disjoint. -/
def disjoint (r₁ r₂ : RoutePattern) : Bool :=
  decide (r₁.1 ≠ r₂.1) || PathPattern.disjoint r₁.2 r₂.2

end RoutePattern

/-! ## Request parameter encoding and decoding -/

namespace RequestSpec

/-- Encode a single `RoutePart` onto an already-built `HttpRequest`. -/
def encodePart (part : RoutePart) (val : part.Param) (req : HttpRequest HttpBody) :
    HttpRequest HttpBody :=
  match part, val with
  | .lit s, _ => { req with path := s :: req.path }
  | .capture _ _ codec, a =>
    { req with path := @HasAtom.encodeText _ codec a :: req.path }
  | .captureAll _ _ codec, xs =>
    { req with path := xs.map (@HasAtom.encodeText _ codec) ++ req.path }
  | .queryParam name _ codec, some a =>
    { req with query := (name, some (@HasAtom.encodeText _ codec a)) :: req.query }
  | .queryParam _ _ _, none => req
  | .queryParamReq name _ codec, a =>
    { req with query := (name, some (@HasAtom.encodeText _ codec a)) :: req.query }
  | .queryParams name _ codec, xs =>
    { req with
      query := xs.map (fun a ↦ (name, some (@HasAtom.encodeText _ codec a))) ++ req.query }
  | .queryFlag name, true => { req with query := (name, none) :: req.query }
  | .queryFlag _, false => req
  | .header name _ codec, some a =>
    { req with headers := (normalizeHeaderName name, @HasAtom.encodeText _ codec a) :: req.headers }
  | .header _ _ _, none => req
  | .headerReq name _ codec, a =>
    { req with headers := (normalizeHeaderName name, @HasAtom.encodeText _ codec a) :: req.headers }
  | .headers name _ codec, xs =>
    { req with
      headers := xs.map (fun a ↦ (normalizeHeaderName name, @HasAtom.encodeText _ codec a)) ++
        req.headers }
  | .cookie name _ codec, some a =>
    { req with
      headers := ("cookie", name ++ "=" ++ percentEncode (@HasAtom.encodeText _ codec a)) ::
        req.headers }
  | .cookie _ _ _, none => req
  | .cookieReq name _ codec, a =>
    { req with
      headers := ("cookie", name ++ "=" ++ percentEncode (@HasAtom.encodeText _ codec a)) ::
        req.headers }
  | .jsonBody _ codec, a => { req with body := .json (@HasSchema.encodeJson _ codec a) }
  | .rawBody ct, bs => { req with body := .raw ct bs }
  | .formBody, form =>
    { req with body := .raw "application/x-www-form-urlencoded" (encodeFormUrlEncoded form) }
  | .multipartBody, form =>
    let (ct, bs) := encodeMultipart form
    { req with body := .raw ct bs }

/-- Build an `HttpRequest` from `parts` and `params`, folding right-to-left so path
segments end up in left-to-right order. -/
def encodeParts (method : Std.Http.Method) :
    (parts : List RoutePart) → Params parts → HttpRequest HttpBody
  | [], _ => ⟨method, [], [], [], .empty, none⟩
  | part :: rest, p =>
    if hp : part.hasParam then
      if hrest : hasAnyParam rest then
        let pair : part.Param × Params rest := cast (by simp [Params, hp, hrest]) p
        encodePart part pair.1 (encodeParts method rest pair.2)
      else
        let val : part.Param := cast (by simp [Params, hp, hrest]) p
        encodePart part val
          (encodeParts method rest (defaultOfNoParams rest (Bool.eq_false_iff.mpr hrest)))
    else
      let pr : Params rest := cast (by simp [Params, hp]) p
      encodePart part (defaultParamOfNoParam part (Bool.eq_false_iff.mpr hp))
        (encodeParts method rest pr)

/-- Decode a single `RoutePart`, returning the decoded value and remaining path segments. -/
def decodePart (part : RoutePart) (remPath : List String) (req : HttpRequest HttpBody) :
    Except DecodeError (part.Param × List String) :=
  match part with
  | .lit s =>
    match remPath with
    | seg :: tail =>
      if seg == s then .ok (PUnit.unit, tail)
      else .error (.parseError s!"path segment '{s}'" seg)
    | [] => .error (.missingField s)
  | .capture name _ codec =>
    match remPath with
    | seg :: tail => (@HasAtom.decodeText _ codec seg).map (·, tail)
    | [] => .error (.missingField name)
  | .captureAll _ _ codec =>
    (remPath.mapM (@HasAtom.decodeText _ codec)).map (·, [])
  | .queryParam name _ codec =>
    match lookupQuery req.query name with
    | none => .ok (none, remPath)
    | some none => .ok (none, remPath)
    | some (some raw) => (@HasAtom.decodeText _ codec raw).map (some ·, remPath)
  | .queryParamReq name _ codec =>
    match lookupQuery req.query name with
    | some (some raw) => (@HasAtom.decodeText _ codec raw).map (·, remPath)
    | _ => .error (.missingField name)
  | .queryParams name _ codec =>
    let raws := (lookupQueryAll req.query name).filterMap id
    (raws.mapM (@HasAtom.decodeText _ codec)).map (·, remPath)
  | .queryFlag name =>
    .ok (hasQueryFlag req.query name, remPath)
  | .header name _ codec =>
    match lookupHeader req.headers name with
    | none => .ok (none, remPath)
    | some raw => (@HasAtom.decodeText _ codec raw).map (some ·, remPath)
  | .headerReq name _ codec =>
    match lookupHeader req.headers name with
    | none => .error (.missingField name)
    | some raw => (@HasAtom.decodeText _ codec raw).map (·, remPath)
  | .headers name _ codec =>
    ((lookupHeaderAll req.headers name).mapM (@HasAtom.decodeText _ codec)).map (·, remPath)
  | .cookie name _ codec =>
    match lookupCookie req.headers name with
    | none => .ok (none, remPath)
    | some enc => do
      let raw ← percentDecode enc
      let val ← @HasAtom.decodeText _ codec raw
      pure (some val, remPath)
  | .cookieReq name _ codec =>
    match lookupCookie req.headers name with
    | none => .error (.missingField name)
    | some enc => do
      let raw ← percentDecode enc
      let val ← @HasAtom.decodeText _ codec raw
      pure (val, remPath)
  | .jsonBody _ codec =>
    match req.body with
    | .json j => (@HasSchema.decodeJson _ codec j).map (·, remPath)
    | _ => .error (.parseError "json body" "non-json")
  | .rawBody ct =>
    match req.body with
    | .raw actualCt bs =>
      if mediaTypeEssence actualCt == mediaTypeEssence ct then .ok (bs, remPath)
      else .error (.parseError ct actualCt)
    | _ => .error (.parseError "raw body" "non-raw")
  | .formBody =>
    match req.body with
    | .raw actualCt bs =>
      if mediaTypeEssence actualCt == "application/x-www-form-urlencoded" then
        (decodeFormUrlEncoded bs).map (·, remPath)
      else
        .error (.parseError "application/x-www-form-urlencoded" actualCt)
    | .empty => .ok (⟨[]⟩, remPath)
    | .json _ => .error (.parseError "form body" "json")
  | .multipartBody =>
    match req.body with
    | .raw actualCt bs => (decodeMultipart actualCt bs).map (·, remPath)
    | _ => .error (.parseError "multipart/form-data body" "non-raw")

/-- Decode all request parameters from `req` given remaining path segments `remPath`. -/
def decodeParts :
    (parts : List RoutePart) → List String → HttpRequest HttpBody →
      Except DecodeError (Params parts)
  | [], [], _ => .ok PUnit.unit
  | [], extra :: _, _ => .error (.parseError "end of path" extra)
  | part :: rest, remPath, req => do
    let (v, tail) ← decodePart part remPath req
    if hp : part.hasParam then
      if hrest : hasAnyParam rest then
        let vr ← decodeParts rest tail req
        pure (cast (by simp [Params, hp, hrest]) (v, vr))
      else
        let _ ← decodeParts rest tail req
        pure (cast (by simp [Params, hp, hrest]) v)
    else
      let vr ← decodeParts rest tail req
      pure (cast (by simp [Params, hp]) vr)

end RequestSpec

/-! ## Two-phase matching and API-level codecs -/

/-- Outcome of two-phase HTTP routing with priority:
`.ok` > `.badRequest` > `.methodNotAllowed` (merging allowed methods) > `.notFound`. -/
inductive MatchResult (α : Type) : Type where
  /-- Route matched and parameters decoded successfully. -/
  | ok (val : α)
  /-- Path and method matched, but parameter/body decoding failed. -/
  | badRequest (detail : String)
  /-- Path matched at least one active route, but not with the request's HTTP method. -/
  | methodNotAllowed (allowed : List Std.Http.Method)
  /-- No active route matched the request path. -/
  | notFound
  deriving Repr

namespace MatchResult

/-- Functorial map over the matched request payload. -/
def map {α β : Type} (f : α → β) : MatchResult α → MatchResult β
  | .ok a => .ok (f a)
  | .badRequest d => .badRequest d
  | .methodNotAllowed ms => .methodNotAllowed ms
  | .notFound => .notFound

/-- Combine two routing results across route alternatives, preserving 400 over 405
and merging allowed methods on 405. -/
def orElse {α : Type} : MatchResult α → MatchResult α → MatchResult α
  | .ok a, _ => .ok a
  | _, .ok b => .ok b
  | .badRequest d, _ => .badRequest d
  | _, .badRequest d => .badRequest d
  | .methodNotAllowed m₁, .methodNotAllowed m₂ =>
    .methodNotAllowed ((m₁ ++ m₂).eraseDupsBy (fun a b ↦ decide (a = b)))
  | .methodNotAllowed m, .notFound => .methodNotAllowed m
  | .notFound, .methodNotAllowed m => .methodNotAllowed m
  | .notFound, .notFound => .notFound

/-- Convert a `MatchResult α` to `Except RouteError α`. -/
def toExcept {α : Type} : MatchResult α → Except RouteError α
  | .ok a => .ok a
  | .badRequest d => .error (.badRequest d)
  | .methodNotAllowed ms => .error (.methodNotAllowed ms)
  | .notFound => .error .notFound

end MatchResult

namespace Endpoint

/-- Encode an endpoint's typed request into an `HttpRequest`. -/
def encodeRequest {S_in S_out : Type} (ep : Endpoint S_in S_out)
    (p : RequestSpec.Params ep.parts) : HttpRequest HttpBody :=
  RequestSpec.encodeParts ep.method ep.parts p

/-- Match and decode an `HttpRequest` against a single endpoint at state `s`. -/
def matchRequestAt {S_in S_out : Type} (ep : Endpoint S_in S_out) (s : S_in)
    (req : HttpRequest HttpBody) : MatchResult (ep.toTransitionSpec.Req s) :=
  match hc : ep.guard.check s with
  | none => .notFound
  | some c =>
    if PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path then
      if req.method = ep.method then
        match RequestSpec.decodeParts ep.parts req.path req with
        | .ok p => .ok (⟨c, hc⟩, p)
        | .error e => .badRequest (reprStr e)
      else
        .methodNotAllowed [ep.method]
    else
      .notFound

/-- Encode an endpoint's (possibly refined) response into an `HttpResponse`. -/
def encodeResponse {S_in S_out : Type} (ep : Endpoint S_in S_out)
    {c : ep.guard.Ctx} {p : RequestSpec.Params ep.parts}
    (resp : ep.Resp c p) : HttpResponse HttpBody :=
  ep.respCodec.encodeResp (ep.encodeResp resp)

/-- Decode an `HttpResponse` back into an endpoint's (possibly refined) response. -/
def decodeResponse {S_in S_out : Type} (ep : Endpoint S_in S_out)
    (c : ep.guard.Ctx) (p : RequestSpec.Params ep.parts)
    (resp : HttpResponse HttpBody) : Except DecodeError (ep.Resp c p) := do
  let raw ← ep.respCodec.decodeResp resp
  ep.decodeResp (c := c) (p := p) raw

end Endpoint

namespace ApiSpec

/-- Match and decode an `HttpRequest` against an `ApiSpec` at state `s`. -/
def matchRequestAt {S_in S_out : Type} :
    (api : ApiSpec S_in S_out) → (s : S_in) → HttpRequest HttpBody →
      MatchResult (api.toTransitionSpec.Req s)
  | .empty, _, _ => .notFound
  | .endpoint ep, s, req => ep.matchRequestAt s req
  | .alt l r, s, req =>
    (l.matchRequestAt s req |>.map Sum.inl).orElse
      (r.matchRequestAt s req |>.map Sum.inr)

/-- Encode a typed `ApiSpec` request at state `s` into an `HttpRequest`. -/
def encodeRequestAt {S_in S_out : Type} :
    (api : ApiSpec S_in S_out) → (s : S_in) → api.toTransitionSpec.Req s → HttpRequest HttpBody
  | .empty, _, e => nomatch e
  | .endpoint ep, _, req => ep.encodeRequest req.2
  | .alt l _, s, .inl req => l.encodeRequestAt s req
  | .alt _ r, s, .inr req => r.encodeRequestAt s req

/-- Encode a typed `ApiSpec` response at state `s` into an `HttpResponse`. -/
def encodeResponseAt {S_in S_out : Type} :
    (api : ApiSpec S_in S_out) → (s : S_in) → (req : api.toTransitionSpec.Req s) →
      api.toTransitionSpec.Resp s req → HttpResponse HttpBody
  | .empty, _, e, _ => nomatch e
  | .endpoint ep, _, _, resp => ep.encodeResponse resp
  | .alt l _, s, .inl req, resp => l.encodeResponseAt s req resp
  | .alt _ r, s, .inr req, resp => r.encodeResponseAt s req resp

/-- Decode an `HttpResponse` back into a typed `ApiSpec` response at state `s`. -/
def decodeResponseAt {S_in S_out : Type} :
    (api : ApiSpec S_in S_out) → (s : S_in) → (req : api.toTransitionSpec.Req s) →
      HttpResponse HttpBody → Except DecodeError (api.toTransitionSpec.Resp s req)
  | .empty, _, e, _ => nomatch e
  | .endpoint ep, _, req, resp => ep.decodeResponse req.1.val req.2 resp
  | .alt l _, s, .inl req, resp => l.decodeResponseAt s req resp
  | .alt _ r, s, .inr req, resp => r.decodeResponseAt s req resp

/-- Hint describing whether a request matches some endpoint in `api` when ignoring
state guards. Used by authentication middleware to distinguish `401`/`403` (route
exists in another state) from `404` (unknown path) and `405` (wrong method). -/
inductive RouteHint : Type where
  /-- Matches both path and method of at least one endpoint in the API. -/
  | matched
  /-- Matches the path of at least one endpoint, but not with this method. -/
  | methodNotAllowed (allowed : List Std.Http.Method)
  /-- Does not match any endpoint path in any state. -/
  | notFound
  deriving BEq, Repr

/-- Inspect whether `req` matches any endpoint in `api` regardless of state guards. -/
def routeHintIgnoringGuards {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (req : HttpRequest HttpBody) : RouteHint :=
  let pathMatches := api.endpoints.filter fun ep ↦
    PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path
  if pathMatches.isEmpty then
    .notFound
  else if pathMatches.any fun ep ↦ decide (ep.method = req.method) then
    .matched
  else
    .methodNotAllowed (pathMatches.map (·.method)).eraseDups

end ApiSpec

end PolyFunServer.Api
