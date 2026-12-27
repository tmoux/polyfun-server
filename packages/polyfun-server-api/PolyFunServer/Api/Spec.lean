module

public import PolyFunServer.Api.Response

/-!
# Typed HTTP API specification DSL

A first-class inductive API specification language unified across stateless and
stateful session protocols via the two-indexed types `Endpoint S_in S_out` and
`ApiSpec S_in S_out`, aligning directly with `PolyFunServer.Core.TransitionSpec`.

## Main definitions

* `StateGuard S_in`: state availability predicate extracting a typed context `Ctx`,
  with combinators `StateGuard.any`, `StateGuard.id`, `StateGuard.when`, `StateGuard.eq`,
  `StateGuard.ofPrism`, and `StateGuard.or`.
* `RoutePart`, `RequestSpec.Params`: typed path literals, captures, query parameters,
  headers, and JSON/raw request bodies.
* `Endpoint S_in S_out`: single HTTP route with guard, request parts, response codec,
  optional dependent response refinement, token usage policy, and successor state,
  plus transition modifiers `consume`, `consumeWithParams`, `consumeOnOk`, and `withSummary`.
* `ApiSpec S_in S_out`: coproduct tree of endpoints supporting `ApiSpec.focus`
  (lifting sub-APIs across state spaces), `ApiSpec.guardBorrow`, `ApiSpec.prefixSeg`,
  `ApiSpec.prefixPart`, and `ApiSpec.prefixPath`.
* Scoped combinators `:>` and `:<|>` plus static and context-dependent verb constructors
  (`Get`, `Post`, `PostCreated`, `PostNoContent`, `Put`, `Patch`, `Delete`,
  `DeleteNoContent`, `Verb`, `GetDep`, `PostDep`, `PostCreatedDep`, `PutDep`, `PatchDep`,
  `DeleteDep`, `VerbDep`, and `Transition`).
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

/-- Guard matching a single concrete state value `target` without passing extra context. -/
@[reducible] def eq {S : Type} [BEq S] (target : S) : StateGuard S :=
  .pred (· == target)

/-- Combine two guards with the same context type `Ctx`: matches whenever either `g₁` or `g₂`
matches, preferring `g₁` when both match. -/
@[reducible] def or {S : Type} (g₁ g₂ : StateGuard S) (h : g₁.Ctx = g₂.Ctx := by rfl) :
    StateGuard S :=
  match g₁, g₂, h with
  | .pred p₁, .pred p₂, _ => .pred fun s ↦ p₁ s || p₂ s
  | .prism C₁ f₁, .prism _ f₂, h =>
    .prism C₁ fun s ↦ (f₁ s).orElse fun _ ↦ (f₂ s).map (cast h.symm)
  | .pred p₁, .prism _ f₂, _ =>
    .pred fun s ↦ p₁ s || (f₂ s).isSome
  | .prism C₁ f₁, .pred p₂, h =>
    .prism C₁ fun s ↦ (f₁ s).orElse fun _ ↦ if p₂ s then some (cast h.symm PUnit.unit) else none

/-- Pull a guard back along an affine focus preview `P → Option S_in`, preserving
constructor shape and `Ctx` definitionally. -/
@[reducible] def preimage {P S_in : Type} (preview : P → Option S_in) :
    StateGuard S_in → StateGuard P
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
@[reducible] def hasParam : RoutePart → Bool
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
@[reducible] def hasAnyParam : List RoutePart → Bool
  | [] => false
  | p :: rest =>
    match p.hasParam with
    | true => true
    | false => hasAnyParam rest

/-- Right-nested parameter product computed from `parts`, omitting literal segments
so routes without dynamic inputs have parameter type `PUnit` and single-input routes
have parameter type `α` directly. -/
@[reducible] def Params : List RoutePart → Type
  | [] => PUnit
  | p :: rest =>
    match p.hasParam with
    | true =>
      match hasAnyParam rest with
      | true => p.Param × Params rest
      | false => p.Param
    | false => Params rest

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
    cases hp : p.hasParam
    · simp only [hasAnyParam, hp] at h
      simp only [Params, hp]
      exact defaultOfNoParams rest h
    · simp only [hasAnyParam, hp] at h
      exact absurd h (by decide)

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
state `S_out`. Defaults to stateless (`S_in := PUnit`, `S_out := S_in`), so `Endpoint`
is stateless, `Endpoint S` is an endomorphic stateful endpoint, and `Endpoint S_in S_out`
is heterogeneous. -/
structure Endpoint (S_in : Type := PUnit) (S_out : Type := S_in) : Type 1 where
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
@[reducible] def focus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q)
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
  Resp c p := ep.Resp c p
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage c p := ep.usage c p
  next s c hc p r := ep.next s c hc p r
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
@[reducible] def withSummary {S_in S_out : Type} (doc : String) (ep : Endpoint S_in S_out) :
    Endpoint S_in S_out where
  guard := ep.guard
  parts := ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp c p
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage c p := ep.usage c p
  next s c hc p r := ep.next s c hc p r
  summary := some doc

/-- Evidence that an endpoint's response family `F c p` is independent of request parameters `p`,
with context-indexed carrier `R c`. -/
class ParamIndepResp {C P : Type} (F : C → P → Type) (R : outParam (C → Type)) where
  /-- Project `F c p` to `R c`. -/
  toCtxResp : ∀ {c p}, F c p → R c

instance {C P : Type} {R : C → Type} : ParamIndepResp (fun (c : C) (_ : P) ↦ R c) R where
  toCtxResp := id

/-- Evidence that a response type is `Except E Ok`, allowing `Endpoint.consumeOnOk` to infer
`Ok` before elaborating the success transition callback. -/
class ExceptResp (T : Type) (E : outParam Type) (Ok : outParam Type) where
  /-- Convert into `Except E Ok`. -/
  toExcept : T → Except E Ok

instance {E Ok : Type} : ExceptResp (Except E Ok) E Ok where
  toExcept := id

/-- Convert an endpoint into a `.consume` transition computing the successor state from the
guard context `c`, decoded request parameters `p`, and typed response `r`. -/
@[reducible] def consumeWithParams {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    (nextState : (c : ep.guard.Ctx) → (p : RequestSpec.Params ep.parts) → ep.Resp c p → S_out') :
    Endpoint S_in S_out' where
  guard := ep.guard
  parts := ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp c p
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage _ _ := .consume
  next _ c _ p r := nextState c p r
  summary := ep.summary

/-- Convert an endpoint whose response depends only on guard context `c` into a `.consume`
transition computing the successor state from `(c, r)`. -/
@[reducible] def consume {S_in S_out S_out' : Type} (ep : Endpoint S_in S_out)
    {R : ep.guard.Ctx → Type} [inst : ParamIndepResp ep.Resp R]
    (nextState : (c : ep.guard.Ctx) → R c → S_out') :
    Endpoint S_in S_out' :=
  ep.consumeWithParams fun c _ r ↦ nextState c (inst.toCtxResp r)

/-- Convert a fallible (`Except E α`) endpoint into a `.consume` transition that advances to
`onOk c a` on `.ok a` and stays in the current state `s` on `.error _`. -/
@[reducible] def consumeOnOk {S : Type} (ep : Endpoint S S)
    {E : Type} {Ok : ep.guard.Ctx → Type}
    [inst : ∀ c p, ExceptResp (ep.Resp c p) E (Ok c)]
    (onOk : (c : ep.guard.Ctx) → Ok c → S) : Endpoint S S where
  guard := ep.guard
  parts := ep.parts
  method := ep.method
  status := ep.status
  RawResp := ep.RawResp
  respCodec := ep.respCodec
  Resp c p := ep.Resp c p
  encodeResp r := ep.encodeResp r
  decodeResp raw := ep.decodeResp raw
  usage _ _ := .consume
  next s c _ p r :=
    match (inst c p).toExcept r with
    | .ok a => onOk c a
    | .error _ => s
  summary := ep.summary

/-- Evidence that an endpoint always uses `.consume` token policy (never `.borrow`), so focusing
it with any `update` function vacuously satisfies `BorrowStays`. -/
class AlwaysConsume {S_in S_out : Type} (ep : Endpoint S_in S_out) : Prop where
  /-- Every invocation uses `.consume`. -/
  usage_eq_consume : ∀ c p, ep.usage c p = .consume

instance instAlwaysConsumeMk {S_in S_out : Type}
    (guard : StateGuard S_in) (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (Resp : guard.Ctx → RequestSpec.Params parts → Type)
    (encodeResp : ∀ {c p}, Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (Resp c p))
    (next : (s : S_in) → (c : guard.Ctx) → guard.check s = some c →
      (p : RequestSpec.Params parts) → Resp c p → S_out)
    (summary : Option String) :
    AlwaysConsume (S_in := S_in) (S_out := S_out)
      (Endpoint.mk guard parts method status RawResp respCodec Resp
        encodeResp decodeResp (fun _ _ ↦ .consume) next summary) where
  usage_eq_consume _ _ := rfl

instance instAlwaysConsumeFocus {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q)
    (ep : Endpoint S_in S_out) [hc : ep.AlwaysConsume] :
    (ep.focus preview update).AlwaysConsume where
  usage_eq_consume _ p := hc.usage_eq_consume _ p

/-- Condition that every `.borrow` call to `ep` leaves the state unchanged. -/
class BorrowStays {S : Type} (ep : Endpoint S S) : Prop where
  /-- Every `.borrow` invocation preserves the input state `s`. -/
  stay : ∀ (s : S) (c : ep.guard.Ctx) (hc : ep.guard.check s = some c)
    (p : RequestSpec.Params ep.parts) (r : ep.Resp c p),
    ep.usage c p = .borrow → ep.next s c hc p r = s

theorem BorrowStays.prependLit {S : Type} (seg : String) {ep : Endpoint S S}
    (h : ep.BorrowStays) : (ep.prependLit seg).BorrowStays :=
  ⟨h.stay⟩

theorem BorrowStays.prependPart {S : Type} (part : RoutePart) {ep : Endpoint S S}
    (h : ep.BorrowStays) : (ep.prependPart part).BorrowStays :=
  ⟨fun s c hc p r hu ↦ h.stay s c hc (RequestSpec.tailParams part ep.parts p) r hu⟩

theorem BorrowStays.focus {S P : Type} (preview : P → Option S) (update : P → S → P)
    (h_restore : ∀ p s, preview p = some s → update p s = p)
    {ep : Endpoint S S} (h : ep.BorrowStays) : (ep.focus preview update).BorrowStays :=
  ⟨by
    intro ps c hc p r hu
    dsimp only [Endpoint.focus]
    let s := StateGuard.preimagePreview preview ep.guard hc
    rw [h.stay s.val _ _ p r hu]
    exact h_restore ps s.val s.property⟩

/-- Any endpoint whose `next` returns its input state `s` satisfies `BorrowStays`. -/
instance instBorrowStaysOfIdentityNext {S : Type}
    (guard : StateGuard S) (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (Resp : guard.Ctx → RequestSpec.Params parts → Type)
    (encodeResp : ∀ {c p}, Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (Resp c p))
    (usage : guard.Ctx → RequestSpec.Params parts → TokenUsage)
    (summary : Option String) :
    Endpoint.BorrowStays (S := S)
      (Endpoint.mk guard parts method status RawResp respCodec Resp
        encodeResp decodeResp usage (fun s _ _ _ _ ↦ s) summary) where
  stay _ _ _ _ _ _ := rfl

/-- Any endpoint whose `usage` is always `.consume` vacuously satisfies `BorrowStays`. -/
instance instBorrowStaysOfConsume {S : Type}
    (guard : StateGuard S) (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (Resp : guard.Ctx → RequestSpec.Params parts → Type)
    (encodeResp : ∀ {c p}, Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (Resp c p))
    (next : (s : S) → (c : guard.Ctx) → guard.check s = some c →
      (p : RequestSpec.Params parts) → Resp c p → S)
    (summary : Option String) :
    Endpoint.BorrowStays (S := S)
      (Endpoint.mk guard parts method status RawResp respCodec Resp
        encodeResp decodeResp (fun _ _ ↦ .consume) next summary) where
  stay _ _ _ _ _ hu := by cases hu

/-- Any endpoint wrapping an inner `[ep.BorrowStays]` endpoint with the same `parts`, `usage`,
and `next` (covering `withSummary`) preserves `BorrowStays`. -/
instance (priority := low) instBorrowStaysSameParts {S : Type}
    (ep : Endpoint S S) [h : ep.BorrowStays]
    (method : Std.Http.Method) (status : Std.Http.Status)
    (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (encodeResp : ∀ {c p}, ep.Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (ep.Resp c p))
    (summary : Option String) :
    Endpoint.BorrowStays (S := S)
      (Endpoint.mk ep.guard ep.parts method status RawResp respCodec
        ep.Resp encodeResp decodeResp ep.usage ep.next summary) where
  stay := h.stay

/-- Any endpoint prepending a literal segment to an inner `[ep.BorrowStays]` endpoint
preserves `BorrowStays`. -/
instance (priority := low) instBorrowStaysPrependLit {S : Type}
    (ep : Endpoint S S) [h : ep.BorrowStays]
    (seg : String) (method : Std.Http.Method) (status : Std.Http.Status)
    (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (encodeResp : ∀ {c p}, ep.Resp c p → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (ep.Resp c p))
    (summary : Option String) :
    Endpoint.BorrowStays (S := S)
      (Endpoint.mk ep.guard (.lit seg :: ep.parts) method status RawResp respCodec
        ep.Resp encodeResp decodeResp ep.usage ep.next summary) where
  stay := h.stay

/-- Any endpoint wrapping an inner `[ep.BorrowStays]` endpoint with unchanged `usage`/`next`
up to parameter projection `proj` (covering `prependPart`) preserves `BorrowStays`. -/
instance (priority := low) instBorrowStaysPreserve {S : Type}
    (ep : Endpoint S S) [h : ep.BorrowStays]
    (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (proj : RequestSpec.Params parts → RequestSpec.Params ep.parts)
    (encodeResp : ∀ {c p}, ep.Resp c (proj p) → RawResp)
    (decodeResp : ∀ {c p}, RawResp → Except DecodeError (ep.Resp c (proj p)))
    (summary : Option String) :
    Endpoint.BorrowStays (S := S)
      (Endpoint.mk ep.guard parts method status RawResp respCodec
        (fun c p ↦ ep.Resp c (proj p)) encodeResp decodeResp
        (fun c p ↦ ep.usage c (proj p))
        (fun s c hc p r ↦ ep.next s c hc (proj p) r) summary) where
  stay s c hc p r hu := h.stay s c hc (proj p) r hu

/-- Focusing an endpoint with state-preserving `update := fun s _ ↦ s` preserves `BorrowStays`. -/
instance instBorrowStaysFocusConst {S P : Type} (preview : P → Option S)
    (ep : Endpoint S S) [h : ep.BorrowStays] :
    (ep.focus preview (fun s _ ↦ s)).BorrowStays :=
  BorrowStays.focus preview (fun s _ ↦ s) (fun _ _ _ ↦ rfl) h

/-- Focusing an `AlwaysConsume` endpoint with any `update` vacuously satisfies `BorrowStays`. -/
instance instBorrowStaysFocusConsume {S_in S_out P : Type} (preview : P → Option S_in)
    (update : P → S_out → P) (ep : Endpoint S_in S_out) [hc : ep.AlwaysConsume] :
    (ep.focus preview update).BorrowStays where
  stay _ c _ p _ hu := by
    have h := hc.usage_eq_consume (StateGuard.preimage_Ctx preview ep.guard ▸ c) p
    exact absurd (h.symm.trans hu) (by decide)

end Endpoint

/-- First-class inductive specification of an HTTP API transitioning from `S_in` to `S_out`.
Defaults to stateless (`S_in := PUnit`, `S_out := S_in`). -/
inductive ApiSpec (S_in : Type := PUnit) (S_out : Type := S_in) : Type 1 where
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

/-- Prepend a `RoutePart` to every endpoint in an API. -/
def prefixPart {S_in S_out : Type} (part : RoutePart) : ApiSpec S_in S_out → ApiSpec S_in S_out
  | .empty => .empty
  | .endpoint ep => .endpoint (ep.prependPart part)
  | .alt l r => .alt (l.prefixPart part) (r.prefixPart part)

/-- Prepend a list of literal path segments to every endpoint in an API. -/
def prefixPath {S_in S_out : Type} (segs : List String) (api : ApiSpec S_in S_out) :
    ApiSpec S_in S_out :=
  segs.foldr prefixSeg api

/-- Scope a read-only (`.borrow`) sub-API written over context type `g.Ctx` under guard `g`,
leaving the outer state `S` unchanged. Specializes `ApiSpec.focus g.check (fun s _ ↦ s)`.

Intended for `.borrow` sub-APIs: if an inner endpoint uses `.consume`, its token usage remains
`.consume` while its computed successor state is discarded in favor of preserving `s`. -/
abbrev guardBorrow {S : Type} (g : StateGuard S) (api : ApiSpec g.Ctx) : ApiSpec S :=
  api.focus g.check (fun s _ ↦ s)

/-- Flatten all endpoints in declaration order. -/
def endpoints {S_in S_out : Type} : ApiSpec S_in S_out → List (Endpoint S_in S_out)
  | .empty => []
  | .endpoint ep => [ep]
  | .alt l r => l.endpoints ++ r.endpoints

@[simp] theorem endpoints_focus {S_in S_out P Q : Type} (preview : P → Option S_in)
    (update : P → S_out → Q) (api : ApiSpec S_in S_out) :
    (api.focus preview update).endpoints = api.endpoints.map (Endpoint.focus preview update) := by
  induction api with
  | empty => rfl
  | endpoint _ => rfl
  | alt _ _ ihl ihr => simp [focus, endpoints, ihl, ihr]

@[simp] theorem endpoints_prefixSeg {S_in S_out : Type} (seg : String)
    (api : ApiSpec S_in S_out) :
    (api.prefixSeg seg).endpoints = api.endpoints.map (Endpoint.prependLit seg) := by
  induction api with
  | empty => rfl
  | endpoint _ => rfl
  | alt _ _ ihl ihr => simp [prefixSeg, endpoints, ihl, ihr]

@[simp] theorem endpoints_prefixPart {S_in S_out : Type} (part : RoutePart)
    (api : ApiSpec S_in S_out) :
    (api.prefixPart part).endpoints = api.endpoints.map (Endpoint.prependPart part) := by
  induction api with
  | empty => rfl
  | endpoint _ => rfl
  | alt _ _ ihl ihr => simp [prefixPart, endpoints, ihl, ihr]

/-- Flatten only endpoints whose state guard matches `s`. -/
def activeEndpoints {S_in S_out : Type} (api : ApiSpec S_in S_out) (s : S_in) :
    List (Endpoint S_in S_out) :=
  api.endpoints.filter fun ep ↦ (ep.guard.check s).isSome

/-- Proposition that every endpoint in `api` uses `.consume` token policy. -/
class AlwaysConsume {S_in S_out : Type} (api : ApiSpec S_in S_out) : Prop where
  /-- Every endpoint in `api` satisfies `Endpoint.AlwaysConsume`. -/
  consume : ∀ ep ∈ api.endpoints, ep.AlwaysConsume

namespace AlwaysConsume

instance instEmpty {S_in S_out : Type} :
    (ApiSpec.empty (S_in := S_in) (S_out := S_out)).AlwaysConsume where
  consume _ h := by simp [ApiSpec.endpoints] at h

instance instEndpoint {S_in S_out : Type} (ep : Endpoint S_in S_out) [h : ep.AlwaysConsume] :
    (ApiSpec.endpoint ep).AlwaysConsume where
  consume ep' hmem := by
    simp only [ApiSpec.endpoints, List.mem_singleton] at hmem
    exact hmem ▸ h

instance instAlt {S_in S_out : Type} (l r : ApiSpec S_in S_out)
    [hl : l.AlwaysConsume] [hr : r.AlwaysConsume] :
    (ApiSpec.alt l r).AlwaysConsume where
  consume ep hmem := by
    simp only [ApiSpec.endpoints, List.mem_append] at hmem
    exact hmem.elim (hl.consume ep) (hr.consume ep)

instance prefixSeg {S_in S_out : Type} (seg : String) (api : ApiSpec S_in S_out)
    [h : api.AlwaysConsume] : (api.prefixSeg seg).AlwaysConsume where
  consume _ hmem := by
    rcases List.mem_map.mp (endpoints_prefixSeg seg api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact ⟨(h.consume ep hep).usage_eq_consume⟩

instance prefixPart {S_in S_out : Type} (part : RoutePart) (api : ApiSpec S_in S_out)
    [h : api.AlwaysConsume] : (api.prefixPart part).AlwaysConsume where
  consume _ hmem := by
    rcases List.mem_map.mp (endpoints_prefixPart part api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact ⟨fun c p ↦ (h.consume ep hep).usage_eq_consume c _⟩

instance focus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q)
    (api : ApiSpec S_in S_out) [h : api.AlwaysConsume] :
    (api.focus preview update).AlwaysConsume where
  consume _ hmem := by
    rcases List.mem_map.mp (endpoints_focus preview update api ▸ hmem) with ⟨ep, hep, rfl⟩
    have := h.consume ep hep
    infer_instance

end AlwaysConsume

/-- Proposition that every `.borrow` endpoint in an endomorphic API preserves state. -/
class BorrowStays {S : Type} (api : ApiSpec S S) : Prop where
  /-- Every endpoint in `api` satisfies `Endpoint.BorrowStays`. -/
  stay : ∀ ep ∈ api.endpoints, ep.BorrowStays

namespace BorrowStays

theorem left {S : Type} {l r : ApiSpec S S} (h : (ApiSpec.alt l r).BorrowStays) : l.BorrowStays :=
  ⟨fun ep he ↦ h.stay ep (by simp [ApiSpec.endpoints, he])⟩

theorem right {S : Type} {l r : ApiSpec S S} (h : (ApiSpec.alt l r).BorrowStays) : r.BorrowStays :=
  ⟨fun ep he ↦ h.stay ep (by simp [ApiSpec.endpoints, he])⟩

theorem ofEndpoint {S : Type} {ep : Endpoint S S} (h : (ApiSpec.endpoint ep).BorrowStays) :
    ep.BorrowStays :=
  h.stay ep (by simp [ApiSpec.endpoints])

instance instEmpty {S : Type} : (ApiSpec.empty (S_in := S) (S_out := S)).BorrowStays where
  stay _ h := by simp [ApiSpec.endpoints] at h

instance instEndpoint {S : Type} (ep : Endpoint S S) [h : ep.BorrowStays] :
    (ApiSpec.endpoint ep).BorrowStays where
  stay ep' hmem := by
    simp only [ApiSpec.endpoints, List.mem_singleton] at hmem
    exact hmem ▸ h

instance instAlt {S : Type} (l r : ApiSpec S S) [hl : l.BorrowStays] [hr : r.BorrowStays] :
    (ApiSpec.alt l r).BorrowStays where
  stay ep hmem := by
    simp only [ApiSpec.endpoints, List.mem_append] at hmem
    exact hmem.elim (hl.stay ep) (hr.stay ep)

instance prefixSeg {S : Type} (seg : String) (api : ApiSpec S S) [h : api.BorrowStays] :
    (api.prefixSeg seg).BorrowStays where
  stay _ hmem := by
    rcases List.mem_map.mp (endpoints_prefixSeg seg api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact Endpoint.BorrowStays.prependLit seg (h.stay ep hep)

instance prefixPart {S : Type} (part : RoutePart) (api : ApiSpec S S) [h : api.BorrowStays] :
    (api.prefixPart part).BorrowStays where
  stay _ hmem := by
    rcases List.mem_map.mp (endpoints_prefixPart part api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact Endpoint.BorrowStays.prependPart part (h.stay ep hep)

instance prefixPath {S : Type} (segs : List String) (api : ApiSpec S S) [h : api.BorrowStays] :
    (api.prefixPath segs).BorrowStays := by
  induction segs with
  | nil => exact h
  | cons seg rest ih => exact @prefixSeg S seg (api.prefixPath rest) ih

theorem focus {S P : Type} (preview : P → Option S) (update : P → S → P)
    (h_restore : ∀ p s, preview p = some s → update p s = p)
    {api : ApiSpec S S} (h : api.BorrowStays) : (api.focus preview update).BorrowStays where
  stay _ hmem := by
    rcases List.mem_map.mp (endpoints_focus preview update api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact Endpoint.BorrowStays.focus preview update h_restore (h.stay ep hep)

instance instFocusConst {S P : Type} (preview : P → Option S)
    (api : ApiSpec S S) [h : api.BorrowStays] :
    (api.focus preview (fun s _ ↦ s)).BorrowStays :=
  focus preview (fun s _ ↦ s) (fun _ _ _ ↦ rfl) h

instance instFocusConsume {S_in S_out P : Type} (preview : P → Option S_in)
    (update : P → S_out → P) (api : ApiSpec S_in S_out) [hc : api.AlwaysConsume] :
    (api.focus preview update).BorrowStays where
  stay _ hmem := by
    rcases List.mem_map.mp (endpoints_focus preview update api ▸ hmem) with ⟨ep, hep, rfl⟩
    have := hc.consume ep hep
    infer_instance

end BorrowStays

end ApiSpec

/-- Discharge `ApiSpec.BorrowStays` goals of arbitrary size by decomposing structural `ApiSpec`
combinators so each leaf endpoint runs an independent typeclass search (avoiding `maxSize` limits
on large APIs). -/
macro (name := tacticApiBorrowStays) "api_borrow_stays" : tactic =>
  `(tactic| (
    repeat first
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.instAlt
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.instFocusConst
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.instFocusConsume
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.prefixSeg
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.prefixPart
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.prefixPath
    all_goals infer_instance))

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

/-- `POST` returning `204 No Content`. -/
abbrev PostNoContent {S : Type} (resp : Type := Unit) [HttpResponseCodec .noContent resp]
    (guard : StateGuard S := StateGuard.any S) : Endpoint S S :=
  Verb .post .noContent resp guard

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

/-- Read-only (`.borrow`) endpoint constructor whose response type `Resp : guard.Ctx → Type`
depends on the guard's extracted context, inferring `RawResp`, `encodeResp`, and `decodeResp`
automatically via `WireRep`. -/
@[reducible] def VerbDep {S : Type} (method : Std.Http.Method) (status : Std.Http.Status)
    (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [wire : ∀ c, WireRep (Resp c) RawResp]
    [codec : HttpResponseCodec status RawResp] : Endpoint S S where
  guard := guard
  parts := []
  method := method
  status := status
  RawResp := RawResp
  respCodec := codec
  Resp c _ := Resp c
  encodeResp {c _} r := (wire c).toRaw r
  decodeResp {c _} raw := (wire c).ofRaw raw
  usage _ _ := .borrow
  next s _ _ _ _ := s

/-- Dependent `GET` returning `200 OK`. -/
abbrev GetDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .ok RawResp] : Endpoint S S :=
  VerbDep .get .ok guard Resp

/-- Dependent `POST` returning `200 OK`. -/
abbrev PostDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .ok RawResp] : Endpoint S S :=
  VerbDep .post .ok guard Resp

/-- Dependent `POST` returning `201 Created`. -/
abbrev PostCreatedDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .created RawResp] : Endpoint S S :=
  VerbDep .post .created guard Resp

/-- Dependent `PUT` returning `200 OK`. -/
abbrev PutDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .ok RawResp] : Endpoint S S :=
  VerbDep .put .ok guard Resp

/-- Dependent `PATCH` returning `200 OK`. -/
abbrev PatchDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .ok RawResp] : Endpoint S S :=
  VerbDep .patch .ok guard Resp

/-- Dependent `DELETE` returning `200 OK`. -/
abbrev DeleteDep {S : Type} (guard : StateGuard S) (Resp : guard.Ctx → Type) {RawResp : Type}
    [∀ c, WireRep (Resp c) RawResp] [HttpResponseCodec .ok RawResp] : Endpoint S S :=
  VerbDep .delete .ok guard Resp

/-- Stateful transition endpoint constructor with explicit parts, usage policy, and
next-state function. -/
@[reducible] def Transition {S_in S_out : Type}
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

attribute [reducible] ApiPrefix.prepend

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix RoutePart (Endpoint S_in S_out) (Endpoint S_in S_out) where
  prepend := Endpoint.prependPart

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix String (Endpoint S_in S_out) (Endpoint S_in S_out) where
  prepend := Endpoint.prependLit

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix String (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  prepend := ApiSpec.prefixSeg

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix RoutePart (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  prepend := ApiSpec.prefixPart

/-- Typeclass backing the `:<|>` route-alternation combinator across `Endpoint` and `ApiSpec`. -/
class ApiAlt.{u, v, w} (L : Type u) (R : Type v) (Out : outParam (Type w)) where
  /-- Combine two routes or API specifications as alternatives. -/
  combine : L → R → Out

attribute [reducible] ApiAlt.combine

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (ApiSpec S_in S_out) (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  combine := ApiSpec.alt

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (Endpoint S_in S_out) (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt (.endpoint l) r

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (ApiSpec S_in S_out) (Endpoint S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt l (.endpoint r)

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (Endpoint S_in S_out) (Endpoint S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt (.endpoint l) (.endpoint r)

namespace Notation

/-- Prepend a path segment or request extractor onto an endpoint or sub-API. -/
scoped infixr:65 " :> " => ApiPrefix.prepend

/-- Combine two endpoints or APIs as route alternatives. -/
scoped infixr:60 " :<|> " => ApiAlt.combine

end Notation

end PolyFunServer.Api
