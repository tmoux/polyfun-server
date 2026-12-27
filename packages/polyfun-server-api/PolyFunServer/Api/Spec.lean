module

public import PolyFunServer.Api.Response

/-!
# Typed HTTP API specification DSL

A first-class inductive API specification language unified across stateless and
stateful session protocols via the two-indexed types `Endpoint S_in S_out` and
`ApiSpec S_in S_out`, aligning directly with `PolyFunServer.Core.TransitionSpec`.

## Main definitions

* `StateGuard S_in`: state availability predicate extracting a typed context `Ctx`.
* `RoutePart`, `RequestSpec.Params`: typed path literals, captures, query parameters,
  headers, and JSON/raw request bodies.
* `Endpoint S_in S_out`: single HTTP route with guard, request parts, response codec,
  optional dependent response refinement, token usage policy, and successor state.
* `ApiSpec S_in S_out`: coproduct tree of endpoints supporting `ApiSpec.focus`
  (lifting sub-APIs across state spaces) and `ApiSpec.prefixPath`.
* Scoped combinators `:>` and `:<|>` plus verb constructors (`Get`, `Post`,
  `PostCreated`, `Put`, `Patch`, `Delete`, `DeleteNoContent`, `Verb`).
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Core PolyFunServer.Schema

/-! ## State guards -/

/-- Availability predicate on input state `S_in`. `.pred` gates an endpoint by a boolean
predicate without passing an extra context argument to handlers; `.prism` extracts a typed
context `Ctx` passed as the leading handler argument. -/
inductive StateGuard (S_in : Type) : Type 1 where
  /-- Boolean state predicate; handlers receive no extra context argument (`Ctx = PUnit`). -/
  | pred (allow : S_in → Bool)
  /-- Partial projection extracting typed context `Ctx` passed to handlers. -/
  | prism (Ctx : Type) (extract : S_in → Option Ctx)

namespace StateGuard

/-- Context type exposed to response refinements and token usage policies. -/
@[reducible] def Ctx {S_in : Type} : StateGuard S_in → Type
  | .pred _ => PUnit
  | .prism C _ => C

/-- Evaluate the guard on state `s`, returning `some ctx` iff the endpoint is active. -/
def check {S_in : Type} : (g : StateGuard S_in) → S_in → Option g.Ctx
  | .pred allow, s => if allow s then some PUnit.unit else none
  | .prism _ extract, s => extract s

/-- Guard that matches every state without passing an extra context argument. -/
@[reducible] def any (S : Type) : StateGuard S :=
  .pred fun _ ↦ true

/-- Guard that matches every state and passes the state itself as context. -/
@[reducible] def id (S : Type) : StateGuard S :=
  .prism S some

/-- Guard that matches states satisfying a decidable predicate `p` without extra context. -/
@[reducible] def when {S : Type} (p : S → Bool) : StateGuard S :=
  .pred p

/-- Guard matching states through a partial projection `f : S → Option C`. -/
@[reducible] def ofPrism {S C : Type} (f : S → Option C) : StateGuard S :=
  .prism C f

/-- Pull a guard back along an affine focus preview `P → Option S_in`, preserving
constructor shape and `Ctx` definitionally. -/
def preimage {P S_in : Type} (preview : P → Option S_in) : StateGuard S_in → StateGuard P
  | .pred allow => .pred fun p ↦ (preview p).any allow
  | .prism C extract => .prism C fun p ↦ (preview p).bind extract

@[simp] theorem preimage_Ctx {P S_in : Type} (preview : P → Option S_in) (g : StateGuard S_in) :
    (g.preimage preview).Ctx = g.Ctx := by
  cases g <;> rfl

theorem preimage_check_eq_none {P S_in : Type} (preview : P → Option S_in)
    (g : StateGuard S_in) {p : P} (hp : preview p = none) :
    (g.preimage preview).check p = none := by
  cases g <;> simp [preimage, check, hp]

theorem preimage_check_eq_some_iff {P S_in : Type} (preview : P → Option S_in)
    (g : StateGuard S_in) {p : P} {sIn : S_in} (hp : preview p = some sIn)
    (c : (g.preimage preview).Ctx) :
    (g.preimage preview).check p = some c ↔
      g.check sIn = some (preimage_Ctx preview g ▸ c) := by
  cases g <;> simp [preimage, check, hp]

/-- Extract the underlying inner state witnessed by `(g.preimage preview).check p = some c`. -/
def preimagePreview {P S_in : Type} (preview : P → Option S_in) (g : StateGuard S_in)
    {p : P} {c : (g.preimage preview).Ctx} (hc : (g.preimage preview).check p = some c) :
    { sIn : S_in // preview p = some sIn } :=
  match hp : preview p with
  | none => absurd ((preimage_check_eq_none preview g hp).symm.trans hc) (by simp)
  | some sIn => ⟨sIn, rfl⟩

@[simp] theorem preimagePreview_val_of_eq {P S_in : Type} (preview : P → Option S_in)
    (g : StateGuard S_in) {p : P} {sIn : S_in} (hp : preview p = some sIn)
    {c : (g.preimage preview).Ctx} (hc : (g.preimage preview).check p = some c) :
    (preimagePreview preview g hc).val = sIn :=
  Option.some.inj ((preimagePreview preview g hc).property.symm.trans hp)

end StateGuard

/-! ## Request parts and parameter telescope -/

/-- A single component of an HTTP request specification. -/
inductive RoutePart : Type 1 where
  /-- Static path segment (e.g. `"entries"`). -/
  | lit (segment : String)
  /-- Typed dynamic path segment captured as `α`. -/
  | capture (name : String) (α : Type) (codec : HasAtom α)
  /-- Optional typed query parameter `?name=<α>`. -/
  | queryParam (name : String) (α : Type) (codec : HasAtom α)
  /-- Required typed query parameter `?name=<α>`. -/
  | queryParamReq (name : String) (α : Type) (codec : HasAtom α)
  /-- Boolean query flag (`?name`, `?name=true`, or `?name=1`). -/
  | queryFlag (name : String)
  /-- Optional typed request header. -/
  | header (name : String) (α : Type) (codec : HasAtom α)
  /-- Required typed request header. -/
  | headerReq (name : String) (α : Type) (codec : HasAtom α)
  /-- JSON request body decoded via `HasSchema α`. -/
  | jsonBody (α : Type) (codec : HasSchema α)
  /-- Raw binary request body with expected media type. -/
  | rawBody (contentType : String)

instance : Coe String RoutePart := ⟨RoutePart.lit⟩

/-- Smart constructor for a typed path capture segment. -/
abbrev Capture (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.capture name α codec

/-- Smart constructor for an optional typed query parameter. -/
abbrev QueryParam (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.queryParam name α codec

/-- Smart constructor for a required typed query parameter. -/
abbrev QueryParamReq (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.queryParamReq name α codec

/-- Smart constructor for a boolean query flag. -/
abbrev QueryFlag (name : String) : RoutePart :=
  RoutePart.queryFlag name

/-- Smart constructor for an optional typed request header. -/
abbrev Header (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.header name α codec

/-- Smart constructor for a required typed request header. -/
abbrev HeaderReq (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.headerReq name α codec

/-- Smart constructor for a typed JSON request body. -/
abbrev ReqBody (α : Type) [codec : HasSchema α] : RoutePart :=
  RoutePart.jsonBody α codec

/-- Smart constructor for a raw request body with a content type. -/
abbrev RawBody (contentType : String) : RoutePart :=
  RoutePart.rawBody contentType

namespace RoutePart

/-- Whether a `RoutePart` contributes a parameter value to the endpoint's handler input. -/
def hasParam : RoutePart → Bool
  | .lit _ => false
  | _ => true

/-- Parameter type contributed by a single `RoutePart`. -/
@[reducible] def Param : RoutePart → Type
  | .lit _ => PUnit
  | .capture _ α _ => α
  | .queryParam _ α _ => Option α
  | .queryParamReq _ α _ => α
  | .queryFlag _ => Bool
  | .header _ α _ => Option α
  | .headerReq _ α _ => α
  | .jsonBody α _ => α
  | .rawBody _ => ByteArray

end RoutePart

/-- Static path segment pattern extracted from a list of `RoutePart`s. -/
inductive PathSeg : Type where
  /-- Exact literal segment. -/
  | lit (segment : String)
  /-- Wildcard typed capture segment. -/
  | capture (name : String)
  deriving DecidableEq, BEq, Repr

namespace RequestSpec

/-- Whether a route part list carries at least one non-literal parameter. -/
@[reducible] def hasAnyParam (parts : List RoutePart) : Bool :=
  parts.any RoutePart.hasParam

/-- Right-nested parameter product computed from `parts`, omitting literal segments
so routes without dynamic inputs have parameter type `PUnit` and single-input routes
have parameter type `α` directly. -/
@[reducible] def Params : List RoutePart → Type
  | [] => PUnit
  | p :: rest =>
    if p.hasParam then
      if hasAnyParam rest then p.Param × Params rest else p.Param
    else
      Params rest

/-- Canonical `PUnit` value for a parameter-free `RoutePart`. -/
def defaultParamOfNoParam : (part : RoutePart) → part.hasParam = false → part.Param
  | .lit _, _ => PUnit.unit
  | .capture _ _ _, h | .queryParam _ _ _, h | .queryParamReq _ _ _, h
  | .queryFlag _, h | .header _ _ _, h | .headerReq _ _ _, h
  | .jsonBody _ _, h | .rawBody _, h => by simp [RoutePart.hasParam] at h

/-- Canonical `PUnit` value for a parameter-free route part list. -/
def defaultOfNoParams :
    (parts : List RoutePart) → hasAnyParam parts = false → Params parts
  | [], _ => PUnit.unit
  | p :: rest, h => by
    simp only [hasAnyParam, List.any_cons, Bool.or_eq_false_iff] at h
    rw [Params, h.1]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact defaultOfNoParams rest h.2

/-- Project `Params (p :: rest)` to `Params rest` when prepending a route part. -/
def tailParams (p : RoutePart) (rest : List RoutePart) (x : Params (p :: rest)) : Params rest :=
  if hp : p.hasParam then
    if hrest : hasAnyParam rest then
      (cast (by simp [Params, hp, hrest]) x : p.Param × Params rest).2
    else
      defaultOfNoParams rest (Bool.eq_false_iff.mpr hrest)
  else
    cast (by simp [Params, hp]) x

/-- Extract the static path pattern from `parts`. -/
def pathPattern : List RoutePart → List PathSeg
  | [] => []
  | .lit s :: rest => .lit s :: pathPattern rest
  | .capture name _ _ :: rest => .capture name :: pathPattern rest
  | _ :: rest => pathPattern rest

/-- Extract declared query parameter names in order. -/
def queryNames : List RoutePart → List String
  | [] => []
  | .queryParam name _ _ :: rest | .queryParamReq name _ _ :: rest | .queryFlag name :: rest =>
    name :: queryNames rest
  | _ :: rest => queryNames rest

/-- Extract declared normalized header names in order. -/
def headerNames : List RoutePart → List String
  | [] => []
  | .header name _ _ :: rest | .headerReq name _ _ :: rest =>
    normalizeHeaderName name :: headerNames rest
  | _ :: rest => headerNames rest

/-- Count how many body extractors appear in `parts`. -/
def bodyCount : List RoutePart → Nat
  | [] => 0
  | .jsonBody _ _ :: rest | .rawBody _ :: rest => 1 + bodyCount rest
  | _ :: rest => bodyCount rest

/-- Decidable structural well-formedness for a single endpoint's `RoutePart` list:
distinct query names, distinct normalized header names, and at most one body extractor. -/
def partsWF (parts : List RoutePart) : Bool :=
  decide ((queryNames parts).Pairwise (· ≠ ·)) &&
  decide ((headerNames parts).Pairwise (· ≠ ·)) &&
  (bodyCount parts ≤ 1)

end RequestSpec

/-! ## Endpoints and API specifications -/

/-- A single typed HTTP endpoint transitioning from input state `S_in` to output
state `S_out`. Separates the static wire response `RawResp` (with `HttpResponseCodec`
and static `ResponseSchema`) from an optional dependent response refinement
`Resp : guard.Ctx → RequestSpec.Params parts → Type`. -/
structure Endpoint (S_in : Type) (S_out : Type := S_in) : Type 1 where
  /-- State availability guard and extracted context. -/
  guard : StateGuard S_in := StateGuard.any S_in
  /-- Ordered request components (path segments, captures, query, headers, body). -/
  parts : List RoutePart := []
  /-- HTTP method matched by this endpoint. -/
  method : Std.Http.Method
  /-- Success HTTP status code emitted by this endpoint. -/
  status : Std.Http.Status := .ok
  /-- Underlying static wire response type. -/
  RawResp : Type
  /-- Wire response codec at `status`. -/
  respCodec : HttpResponseCodec status RawResp
  /-- Optional dependent response type refined by guard context and request parameters. -/
  Resp : guard.Ctx → RequestSpec.Params parts → Type
  /-- Erase a refined response to its static wire type. -/
  encodeResp : ∀ {c : guard.Ctx} {p : RequestSpec.Params parts}, Resp c p → RawResp
  /-- Validate and reconstruct a refined response from the decoded wire value. -/
  decodeResp : ∀ {c : guard.Ctx} {p : RequestSpec.Params parts},
      RawResp → Except DecodeError (Resp c p)
  /-- Session token lifecycle policy for this endpoint. -/
  usage : guard.Ctx → RequestSpec.Params parts → TokenUsage := fun _ _ ↦ .borrow
  /-- Next protocol state after handling request `p` with response `r` in state `s`. -/
  next : (s : S_in) → (c : guard.Ctx) → guard.check s = some c →
    (p : RequestSpec.Params parts) → Resp c p → S_out
  /-- Optional short human-readable description for introspection. -/
  summary : Option String := none

namespace Endpoint

/-- Lift an endpoint along an affine state focus `(preview, update)`, preserving
`parts`, `RawResp`, codecs, and (up to `StateGuard.preimage_Ctx`, definitionally for
concrete guards) `guard.Ctx`, `Resp`, and `usage`. -/
def focus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q)
    (ep : Endpoint S_in S_out) : Endpoint P Q where
  guard := ep.guard.preimage preview
  parts := ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp (StateGuard.preimage_Ctx preview ep.guard ▸ c) p
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage c p := ep.usage (StateGuard.preimage_Ctx preview ep.guard ▸ c) p
  next ps c hc p r :=
    let s := StateGuard.preimagePreview preview ep.guard hc
    update ps (ep.next s.val (StateGuard.preimage_Ctx preview ep.guard ▸ c)
      ((StateGuard.preimage_check_eq_some_iff preview ep.guard s.property c).mp hc) p r)
  summary := ep.summary

/-- Prepend a static literal path segment to an endpoint. Preserves `RequestSpec.Params`,
`Resp`, codecs, `usage`, and `next` definitionally. -/
@[reducible] def prependLit {S_in S_out : Type} (seg : String) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out where
  guard := ep.guard
  parts := .lit seg :: ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp := ep.Resp
  encodeResp := ep.encodeResp
  decodeResp := ep.decodeResp
  usage := ep.usage
  next := ep.next
  summary := ep.summary

/-- Prepend any `RoutePart` to an endpoint whose `Resp`, `usage`, and `next` only depend
on the inner parameters. -/
@[reducible] def prependPart {S_in S_out : Type} (part : RoutePart) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out where
  guard := ep.guard
  parts := part :: ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp c (RequestSpec.tailParams part ep.parts p)
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage c p := ep.usage c (RequestSpec.tailParams part ep.parts p)
  next s c hc p r := ep.next s c hc (RequestSpec.tailParams part ep.parts p) r
  summary := ep.summary

/-- Attach a short summary description to an endpoint. -/
def withSummary {S_in S_out : Type} (doc : String) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out :=
  { ep with summary := some doc }

/-- Condition that every `.borrow` call to `ep` leaves the state unchanged. -/
def BorrowStays {S : Type} (ep : Endpoint S S) : Prop :=
  ∀ (s : S) (c : ep.guard.Ctx) (hc : ep.guard.check s = some c)
    (p : RequestSpec.Params ep.parts) (r : ep.Resp c p),
    ep.usage c p = .borrow → ep.next s c hc p r = s

theorem BorrowStays.prependLit {S : Type} (seg : String) {ep : Endpoint S S}
    (h : ep.BorrowStays) : (ep.prependLit seg).BorrowStays :=
  h

theorem BorrowStays.prependPart {S : Type} (part : RoutePart) {ep : Endpoint S S}
    (h : ep.BorrowStays) : (ep.prependPart part).BorrowStays :=
  fun s c hc p r hu ↦ h s c hc (RequestSpec.tailParams part ep.parts p) r hu

theorem BorrowStays.focus {S P : Type} (preview : P → Option S) (update : P → S → P)
    (h_restore : ∀ p s, preview p = some s → update p s = p)
    {ep : Endpoint S S} (h : ep.BorrowStays) : (ep.focus preview update).BorrowStays := by
  intro ps c hc p r hu
  dsimp only [Endpoint.focus]
  let s := StateGuard.preimagePreview preview ep.guard hc
  rw [h s.val _ _ p r hu]
  exact h_restore ps s.val s.property

end Endpoint

/-- First-class inductive specification of an HTTP API transitioning from `S_in` to `S_out`. -/
inductive ApiSpec (S_in : Type) (S_out : Type := S_in) : Type 1 where
  /-- Empty API exposing no endpoints. -/
  | empty : ApiSpec S_in S_out
  /-- A single HTTP endpoint. -/
  | endpoint (ep : Endpoint S_in S_out) : ApiSpec S_in S_out
  /-- Coproduct (route alternation) of two sub-APIs. -/
  | alt (left right : ApiSpec S_in S_out) : ApiSpec S_in S_out

instance {S_in S_out : Type} : Coe (Endpoint S_in S_out) (ApiSpec S_in S_out) :=
  ⟨ApiSpec.endpoint⟩

namespace ApiSpec

/-- Lift an entire API specification along an affine state focus `(preview, update)`. -/
def focus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q) :
    ApiSpec S_in S_out → ApiSpec P Q
  | .empty => .empty
  | .endpoint ep => .endpoint (ep.focus preview update)
  | .alt l r => .alt (l.focus preview update) (r.focus preview update)

/-- Prepend a single literal path segment to every endpoint in an API. -/
def prefixSeg {S_in S_out : Type} (seg : String) : ApiSpec S_in S_out → ApiSpec S_in S_out
  | .empty => .empty
  | .endpoint ep => .endpoint (ep.prependLit seg)
  | .alt l r => .alt (l.prefixSeg seg) (r.prefixSeg seg)

/-- Prepend a list of literal path segments to every endpoint in an API. -/
def prefixPath {S_in S_out : Type} (segs : List String) (api : ApiSpec S_in S_out) :
    ApiSpec S_in S_out :=
  segs.foldr prefixSeg api

/-- Flatten all endpoints in declaration order. -/
def endpoints {S_in S_out : Type} : ApiSpec S_in S_out → List (Endpoint S_in S_out)
  | .empty => []
  | .endpoint ep => [ep]
  | .alt l r => l.endpoints ++ r.endpoints

/-- Flatten only endpoints whose state guard matches `s`. -/
def activeEndpoints {S_in S_out : Type} (api : ApiSpec S_in S_out) (s : S_in) :
    List (Endpoint S_in S_out) :=
  api.endpoints.filter fun ep ↦ (ep.guard.check s).isSome

/-- Proposition that every `.borrow` endpoint in an endomorphic API preserves state. -/
def BorrowStays {S : Type} : ApiSpec S S → Prop
  | .empty => True
  | .endpoint ep => ep.BorrowStays
  | .alt l r => l.BorrowStays ∧ r.BorrowStays

theorem BorrowStays.prefixSeg {S : Type} (seg : String) :
    ∀ {api : ApiSpec S S}, api.BorrowStays → (api.prefixSeg seg).BorrowStays
  | .empty, _ => trivial
  | .endpoint _, h => Endpoint.BorrowStays.prependLit seg h
  | .alt _ _, ⟨hl, hr⟩ => ⟨prefixSeg seg hl, prefixSeg seg hr⟩

theorem BorrowStays.focus {S P : Type} (preview : P → Option S) (update : P → S → P)
    (h_restore : ∀ p s, preview p = some s → update p s = p) :
    ∀ {api : ApiSpec S S}, api.BorrowStays → (api.focus preview update).BorrowStays
  | .empty, _ => trivial
  | .endpoint _, h => Endpoint.BorrowStays.focus preview update h_restore h
  | .alt _ _, ⟨hl, hr⟩ => ⟨focus preview update h_restore hl, focus preview update h_restore hr⟩

end ApiSpec

/-! ## Verb constructors and scoped DSL combinators -/

/-- Read-only (`.borrow`) endpoint constructor for any HTTP verb, status, and response type
over an arbitrary state space `S` (preserving state `s`). -/
@[reducible] def Verb {S : Type} (method : Std.Http.Method) (status : Std.Http.Status)
    (resp : Type) [codec : HttpResponseCodec status resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S where
  guard := guard
  parts := []
  method := method
  status := status
  RawResp := resp
  respCodec := codec
  Resp _ _ := resp
  encodeResp r := r
  decodeResp r := .ok r
  usage _ _ := .borrow
  next s _ _ _ _ := s

/-- `GET` returning `200 OK`. -/
abbrev Get {S : Type} (resp : Type) [HttpResponseCodec .ok resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .get .ok resp guard

/-- `POST` returning `200 OK`. -/
abbrev Post {S : Type} (resp : Type) [HttpResponseCodec .ok resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .post .ok resp guard

/-- `POST` returning `201 Created`. -/
abbrev PostCreated {S : Type} (resp : Type) [HttpResponseCodec .created resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .post .created resp guard

/-- `PUT` returning `200 OK`. -/
abbrev Put {S : Type} (resp : Type) [HttpResponseCodec .ok resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .put .ok resp guard

/-- `PATCH` returning `200 OK`. -/
abbrev Patch {S : Type} (resp : Type) [HttpResponseCodec .ok resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .patch .ok resp guard

/-- `DELETE` returning `200 OK`. -/
abbrev Delete {S : Type} (resp : Type) [HttpResponseCodec .ok resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .delete .ok resp guard

/-- `DELETE` returning `204 No Content`. -/
abbrev DeleteNoContent {S : Type} (resp : Type := Unit) [HttpResponseCodec .noContent resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .delete .noContent resp guard

/-- Stateful transition endpoint constructor with explicit parts, usage policy, and
next-state function. -/
def Transition {S_in S_out : Type}
    (method : Std.Http.Method) (parts : List RoutePart)
    (status : Std.Http.Status) (resp : Type) [codec : HttpResponseCodec status resp]
    (usage : TokenUsage)
    (next : S_in → RequestSpec.Params parts → resp → S_out)
    (guard : StateGuard S_in := StateGuard.any S_in) :
    Endpoint S_in S_out where
  guard := guard
  parts := parts
  method := method
  status := status
  RawResp := resp
  respCodec := codec
  Resp _ _ := resp
  encodeResp r := r
  decodeResp r := .ok r
  usage _ _ := usage
  next s _ _ p r := next s p r

/-- Typeclass backing the overloaded `:>` prefix combinator for both endpoints and sub-APIs. -/
class ApiPrefix.{u, v, w} (Pre : Type u) (Target : Type v) (Out : outParam (Type w)) where
  /-- Prepend `pre` onto `target`. -/
  prepend : Pre → Target → Out

@[instance_reducible] instance {S_in S_out : Type} :
    ApiPrefix RoutePart (Endpoint S_in S_out) (Endpoint S_in S_out) where
  prepend := Endpoint.prependPart

@[instance_reducible] instance {S_in S_out : Type} :
    ApiPrefix String (Endpoint S_in S_out) (Endpoint S_in S_out) where
  prepend := Endpoint.prependLit

@[instance_reducible] instance {S_in S_out : Type} :
    ApiPrefix String (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  prepend := ApiSpec.prefixSeg

/-- Typeclass backing the `:<|>` route-alternation combinator across `Endpoint` and `ApiSpec`. -/
class ApiAlt.{u, v, w} (L : Type u) (R : Type v) (Out : outParam (Type w)) where
  /-- Combine two routes or API specifications as alternatives. -/
  combine : L → R → Out

@[instance_reducible] instance {S_in S_out : Type} :
    ApiAlt (ApiSpec S_in S_out) (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  combine := ApiSpec.alt

@[instance_reducible] instance {S_in S_out : Type} :
    ApiAlt (Endpoint S_in S_out) (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt (.endpoint l) r

@[instance_reducible] instance {S_in S_out : Type} :
    ApiAlt (ApiSpec S_in S_out) (Endpoint S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt l (.endpoint r)

@[instance_reducible] instance {S_in S_out : Type} :
    ApiAlt (Endpoint S_in S_out) (Endpoint S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt (.endpoint l) (.endpoint r)

namespace Notation

/-- Prepend a path segment or request extractor onto an endpoint or sub-API. -/
scoped infixr:65 " :> " => ApiPrefix.prepend

/-- Combine two endpoints or APIs as route alternatives. -/
scoped infixr:60 " :<|> " => ApiAlt.combine

end Notation

end PolyFunServer.Api
