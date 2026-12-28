module

public import PolyFunServer.Api.Compile
public import PolyFunServer.Api.Soundness.Parts

/-!
# Two-phase HTTP routing and wire codecs

Implements pure, total request/response encoding and two-phase HTTP routing for any
`ApiSpec S_in S_out`:

1. `RoutePattern` extraction and disjointness checks.
2. `stripPathPrefix?` for `ApiSpec.prefixPath`.
3. Associative `MatchResult` monoid (`orElse` with identity `.notFound`, deduplicating `Allow`
   methods in `MatchResult.toExcept`).
4. `Endpoint` and `ApiSpec` matching, request encoding (including `encodeRequestWithPrefix`),
   response encoding/decoding, and `ApiSpec.routeHintIgnoringGuards`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-! ## Route patterns and path prefixes -/

/-- Static route pattern `(method, pathPattern)` identifying an endpoint on the wire. -/
abbrev RoutePattern := Std.Http.Method × List PathSeg

namespace RoutePattern

/-- Extract the `RoutePattern` of a mounted endpoint (including literal prefixes). -/
def ofMounted {S_in S_out : Type} (m : MountedEndpoint S_in S_out) : RoutePattern :=
  m.routePattern

/-- Two route patterns are disjoint iff their HTTP methods differ or their path
patterns are disjoint. -/
def disjoint (r₁ r₂ : RoutePattern) : Bool :=
  decide (r₁.1 ≠ r₂.1) || PathPattern.disjoint r₁.2 r₂.2

/-- Symmetry of `RoutePattern.disjoint`. -/
theorem disjoint_symm (r₁ r₂ : RoutePattern) : disjoint r₁ r₂ = disjoint r₂ r₁ := by
  simp [disjoint, ne_comm, PathPattern.disjoint_symm]

end RoutePattern

/-- Strip a literal segment prefix `pfx` from a decoded request path, returning `none` if it
does not match. -/
def stripPathPrefix? : List String → List String → Option (List String)
  | [], path => some path
  | s :: ss, seg :: segs => if s == seg then stripPathPrefix? ss segs else none
  | _ :: _, [] => none

/-- Stripping a prefix from `pfx ++ path` recovers `some path`. -/
@[simp] theorem stripPathPrefix?_append (pfx path : List String) :
    stripPathPrefix? pfx (pfx ++ path) = some path := by
  induction pfx with
  | nil => rfl
  | cons s ss ih => simp [stripPathPrefix?, ih]

/-- Matching a literal-prefixed pattern strips the prefix before matching `pat`. -/
theorem matchesPath_append_lit (pfx : List String) (pat : List PathSeg) (path : List String) :
    PathPattern.matchesPath (pfx.map PathSeg.lit ++ pat) path =
      match stripPathPrefix? pfx path with
      | some rest => PathPattern.matchesPath pat rest
      | none => false := by
  induction pfx generalizing path with
  | nil => rfl
  | cons s ss ih =>
    cases path with
    | nil => rfl
    | cons seg segs =>
      simp only [List.map_cons, List.cons_append, PathPattern.matchesPath, stripPathPrefix?]
      by_cases h : (s == seg) = true <;> simp [h, ih]

/-- Prepending literal `RoutePart`s prepends the corresponding `PathSeg.lit` entries. -/
theorem pathPattern_map_lit_append (pfx : List String) (parts : List RoutePart) :
    RequestSpec.pathPattern (pfx.map RoutePart.lit ++ parts) =
      pfx.map PathSeg.lit ++ RequestSpec.pathPattern parts := by
  induction pfx with
  | nil => rfl
  | cons s ss ih => simp [RequestSpec.pathPattern, RoutePart.lit]

/-! ## Two-phase matching monoid -/

/-- Outcome of two-phase HTTP routing with priority:
`.ok` > `.badRequest` > `.methodNotAllowed` (concatenating allowed methods) > `.notFound`. -/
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

/-- Combine two routing results across route alternatives (associative monoid with `.notFound`
identity; `toExcept` deduplicates `Allow` methods). -/
def orElse {α : Type} : MatchResult α → MatchResult α → MatchResult α
  | .ok a, _ => .ok a
  | _, .ok b => .ok b
  | .badRequest d, _ => .badRequest d
  | _, .badRequest d => .badRequest d
  | .methodNotAllowed m₁, .methodNotAllowed m₂ => .methodNotAllowed (m₁ ++ m₂)
  | .methodNotAllowed m, .notFound => .methodNotAllowed m
  | .notFound, .methodNotAllowed m => .methodNotAllowed m
  | .notFound, .notFound => .notFound

/-- `.notFound` is a right identity for `MatchResult.orElse`. -/
@[simp] theorem orElse_notFound {α : Type} (x : MatchResult α) : x.orElse .notFound = x := by
  cases x <;> rfl

/-- `.notFound` is a left identity for `MatchResult.orElse`. -/
@[simp] theorem notFound_orElse {α : Type} (x : MatchResult α) :
    (MatchResult.notFound).orElse x = x := by
  cases x <;> rfl

/-- `MatchResult.orElse` is associative. -/
theorem orElse_assoc {α : Type} (x y z : MatchResult α) :
    (x.orElse y).orElse z = x.orElse (y.orElse z) := by
  cases x <;> cases y <;> cases z <;> simp [orElse, List.append_assoc]

/-- `MatchResult.map` distributes over `MatchResult.orElse`. -/
@[simp] theorem map_orElse {α β : Type} (f : α → β) (x y : MatchResult α) :
    (x.orElse y).map f = (x.map f).orElse (y.map f) := by
  cases x <;> cases y <;> rfl

/-- Fold `orElse` over a list of results. -/
def foldOrElse {α : Type} : List (MatchResult α) → MatchResult α
  | [] => .notFound
  | x :: xs => x.orElse (foldOrElse xs)

/-- `MatchResult.foldOrElse` distributes over list append. -/
@[simp] theorem foldOrElse_append {α : Type} (xs ys : List (MatchResult α)) :
    foldOrElse (xs ++ ys) = (foldOrElse xs).orElse (foldOrElse ys) := by
  induction xs with
  | nil => simp [foldOrElse]
  | cons x xs ih => simp [foldOrElse, ih, orElse_assoc]

/-- `MatchResult.map` commutes with `MatchResult.foldOrElse`. -/
@[simp] theorem foldOrElse_map {α β : Type} (f : α → β) (xs : List (MatchResult α)) :
    foldOrElse (xs.map (MatchResult.map f)) = (foldOrElse xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [foldOrElse, ih, map_orElse]

/-- Convert a `MatchResult α` to `Except RouteError α`, deduplicating `405 Allow` methods. -/
def toExcept {α : Type} : MatchResult α → Except RouteError α
  | .ok a => .ok a
  | .badRequest d => .error (.badRequest d)
  | .methodNotAllowed ms => .error (.methodNotAllowed (ms.eraseDupsBy fun a b ↦ decide (a = b)))
  | .notFound => .error .notFound

end MatchResult

/-! ## Endpoint and API-level encoding and matching -/

namespace Endpoint

/-- Encode an endpoint's typed request into an `HttpRequest`. -/
def encodeRequest {S_in S_out : Type} (ep : Endpoint S_in S_out)
    (p : RequestSpec.Params ep.parts) : HttpRequest HttpBody :=
  RequestSpec.encodeParts ep.method ep.parts p

/-- Encode an endpoint's typed request with prepended literal path segments. -/
def encodeRequestWithPrefix {S_in S_out : Type} (ep : Endpoint S_in S_out)
    (pfx : List String) (p : RequestSpec.Params ep.parts) : HttpRequest HttpBody :=
  let r := ep.encodeRequest p
  { r with path := pfx ++ r.path }

/-- Match and decode an `HttpRequest` against a single endpoint. -/
def matchRequestAt {S_in S_out : Type} (ep : Endpoint S_in S_out)
    (req : HttpRequest HttpBody) : MatchResult (RequestSpec.Params ep.parts) :=
  if PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path then
    if req.method = ep.method then
      match RequestSpec.decodeParts ep.parts req.path req with
      | .ok p => .ok p
      | .error e => .badRequest (reprStr e)
    else
      .methodNotAllowed [ep.method]
  else
    .notFound

/-- Encode an endpoint's response into an `HttpResponse`. -/
def encodeResponse {S_in S_out : Type} (ep : Endpoint S_in S_out)
    {s : S_in} {p : RequestSpec.Params ep.parts} (resp : ep.Resp s p) : HttpResponse HttpBody :=
  (ep.respCodec.at s p).encodeResp resp

/-- Decode an `HttpResponse` back into an endpoint's typed response. -/
def decodeResponse {S_in S_out : Type} (ep : Endpoint S_in S_out)
    (s : S_in) (p : RequestSpec.Params ep.parts) (resp : HttpResponse HttpBody) :
    Except DecodeError (ep.Resp s p) :=
  (ep.respCodec.at s p).decodeResp resp

/-- Decode an `HttpResponse` from a `.const R` endpoint without state or parameter values. -/
def decodeResponseConst {S_in S_out R : Type} (ep : Endpoint S_in S_out)
    (h : ep.respFamily = .const R) (resp : HttpResponse HttpBody) :
    Except DecodeError R :=
  ep.respCodec.decodeConst h resp

end Endpoint

namespace MountedEndpoint

/-- Match and decode an `HttpRequest` against a mounted endpoint (stripping `prefixSegs` and
checking `optic.focus s`). -/
def matchRequestAt {S_in S_out : Type} (m : MountedEndpoint S_in S_out)
    (s : S_in) (req : HttpRequest HttpBody) :
    MatchResult (Σ _ : { s' : m.InnerIn // m.optic.preview s = some s' },
      RequestSpec.Params m.ep.parts) :=
  match m.optic.preview s with
  | none => .notFound
  | some s' =>
    match stripPathPrefix? m.prefixSegs req.path with
    | none => .notFound
    | some tail =>
      (m.ep.matchRequestAt { req with path := tail }).map fun p ↦ ⟨⟨s', rfl⟩, p⟩

end MountedEndpoint

namespace ApiSpec

/-- Match and decode an `HttpRequest` against an `ApiSpec` at state `s`. -/
def matchRequestAt {S_in S_out : Type} :
    (api : ApiSpec S_in S_out) → (s : S_in) → HttpRequest HttpBody →
      MatchResult (api.toTransitionSpec.Req s)
  | .empty, _, _ => .notFound
  | .ep e, _, req => e.matchRequestAt req
  | .alt l r, s, req =>
    (l.matchRequestAt s req |>.map Sum.inl).orElse (r.matchRequestAt s req |>.map Sum.inr)
  | .prefixPath segs inner, s, req =>
    match stripPathPrefix? segs req.path with
    | none => .notFound
    | some tail => inner.matchRequestAt s { req with path := tail }
  | .focusOptic p _ _ inner, s, req =>
    match hp : p s with
    | none => .notFound
    | some s' => (inner.matchRequestAt s' req).map fun r ↦ ⟨⟨s', hp⟩, r⟩
  | .focus p _ inner, s, req =>
    match hp : p s with
    | none => .notFound
    | some s' => (inner.matchRequestAt s' req).map fun r ↦ ⟨⟨s', hp⟩, r⟩

/-- Encode a typed `ApiSpec` request at state `s` into an `HttpRequest`. -/
def encodeRequestAt {S_in S_out : Type} :
    (api : ApiSpec S_in S_out) → (s : S_in) → api.toTransitionSpec.Req s → HttpRequest HttpBody
  | .empty, _, e => nomatch e
  | .ep e, _, p => e.encodeRequest p
  | .alt l r, s, req =>
    match req with
    | .inl a => l.encodeRequestAt s a
    | .inr b => r.encodeRequestAt s b
  | .prefixPath segs inner, s, req =>
    let r := inner.encodeRequestAt s req
    { r with path := segs ++ r.path }
  | .focusOptic _ _ _ inner, _, req =>
    match req with
    | ⟨⟨s', _⟩, r⟩ => inner.encodeRequestAt s' r
  | .focus _ _ inner, _, req =>
    match req with
    | ⟨⟨s', _⟩, r⟩ => inner.encodeRequestAt s' r

/-- Encode a typed `ApiSpec` response at state `s` into an `HttpResponse`. -/
def encodeResponseAt {S_in S_out : Type} :
    (api : ApiSpec S_in S_out) → (s : S_in) → (req : api.toTransitionSpec.Req s) →
      api.toTransitionSpec.Resp s req → HttpResponse HttpBody
  | .empty, _, e, _ => nomatch e
  | .ep e, _, _, resp => e.encodeResponse resp
  | .alt l r, s, req, resp =>
    match req, resp with
    | .inl a, resp => l.encodeResponseAt s a resp
    | .inr b, resp => r.encodeResponseAt s b resp
  | .prefixPath _ inner, s, req, resp => inner.encodeResponseAt s req resp
  | .focusOptic _ _ _ inner, _, req, resp =>
    match req, resp with
    | ⟨⟨s', _⟩, r⟩, resp => inner.encodeResponseAt s' r resp
  | .focus _ _ inner, _, req, resp =>
    match req, resp with
    | ⟨⟨s', _⟩, r⟩, resp => inner.encodeResponseAt s' r resp

/-- Decode an `HttpResponse` back into a typed `ApiSpec` response at state `s`. -/
def decodeResponseAt {S_in S_out : Type} :
    (api : ApiSpec S_in S_out) → (s : S_in) → (req : api.toTransitionSpec.Req s) →
      HttpResponse HttpBody → Except DecodeError (api.toTransitionSpec.Resp s req)
  | .empty, _, e, _ => nomatch e
  | .ep e, s, p, resp => e.decodeResponse s p resp
  | .alt l r, s, req, resp =>
    match req with
    | .inl a => l.decodeResponseAt s a resp
    | .inr b => r.decodeResponseAt s b resp
  | .prefixPath _ inner, s, req, resp => inner.decodeResponseAt s req resp
  | .focusOptic _ _ _ inner, _, req, resp =>
    match req with
    | ⟨⟨s', _⟩, r⟩ => inner.decodeResponseAt s' r resp
  | .focus _ _ inner, _, req, resp =>
    match req with
    | ⟨⟨s', _⟩, r⟩ => inner.decodeResponseAt s' r resp

/-- Hint describing whether a request matches some endpoint in `api` ignoring state optics. -/
inductive RouteHint : Type where
  /-- Matches both path and method of at least one endpoint in the API. -/
  | matched
  /-- Matches the path of at least one endpoint, but not with this method. -/
  | methodNotAllowed (allowed : List Std.Http.Method)
  /-- Does not match any endpoint path in any state. -/
  | notFound
  deriving BEq, Repr

/-- Inspect whether `req` matches any endpoint in `api` regardless of state optics. -/
def routeHintIgnoringGuards {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (req : HttpRequest HttpBody) : RouteHint :=
  let pathMatches := api.endpoints.filter fun m ↦
    PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path
  if pathMatches.isEmpty then .notFound
  else if pathMatches.any fun m ↦ decide (m.method = req.method) then .matched
  else .methodNotAllowed ((pathMatches.map (·.method)).eraseDupsBy fun a b ↦ decide (a = b))

end ApiSpec

end PolyFunServer.Api
