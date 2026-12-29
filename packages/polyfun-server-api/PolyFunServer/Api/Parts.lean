module

public import PolyFunServer.Api.Response

/-!
# Open request parts, separation framing, and parameter telescopes

Defines:
* `ReqSlot` and `HttpRequest.{SameAt, EmptyAt}` separation framing over query parameters,
  normalized headers, cookies, and body payload.
* `PathSeg` and `PartMeta` static route introspection descriptors.
* `RoutePart` and `RoutePart.Lawful`: open request-component record with framing and round-trip
  laws.
* `ParamsCons` and `RequestSpec`: cast-free right-nested parameter telescopes and `partsWF`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-! ## Request slots and separation framing -/

/-- Disjointness domain occupied by a non-path `RoutePart`. -/
inductive ReqSlot : Type where
  /-- Exact query parameter name. -/
  | query (name : String)
  /-- ASCII-lowercase HTTP header name. -/
  | header (normName : String)
  /-- Exact cookie name inside `Cookie` header lines. -/
  | cookie (name : String)
  /-- HTTP request body payload (at most one per endpoint). -/
  | body
  deriving DecidableEq, Repr

namespace ReqSlot

/-- Whether header names inside the slot are already ASCII lowercase. -/
def isNorm : ReqSlot → Bool
  | .header k => normalizeHeaderName k == k
  | _ => true

/-- Separation predicate between two request slots. Cookies share the wire `"cookie"` header. -/
def disjoint : ReqSlot → ReqSlot → Bool
  | .cookie _, .header h | .header h, .cookie _ => h != "cookie"
  | a, b => a != b

/-- Symmetry of `ReqSlot.disjoint`. -/
theorem disjoint_symm (a b : ReqSlot) : a.disjoint b = b.disjoint a := by
  cases a <;> cases b <;> simp only [disjoint] <;> first | rfl | exact bne_comm

end ReqSlot

/-- Two requests agree on the portion observed by `slot`. -/
def HttpRequest.SameAt : ReqSlot → HttpRequest HttpBody → HttpRequest HttpBody → Prop
  | .query name, r₁, r₂ => lookupQueryAll r₁.query name = lookupQueryAll r₂.query name
  | .header name, r₁, r₂ => lookupHeaderAll r₁.headers name = lookupHeaderAll r₂.headers name
  | .cookie name, r₁, r₂ => lookupCookie r₁.headers name = lookupCookie r₂.headers name
  | .body, r₁, r₂ => r₁.body = r₂.body

/-- A request carries no data at `slot` (vacuously true for `.body`). -/
def HttpRequest.EmptyAt : ReqSlot → HttpRequest HttpBody → Prop
  | .query name, r => lookupQueryAll r.query name = []
  | .header name, r => lookupHeaderAll r.headers name = []
  | .cookie name, r => lookupCookie r.headers name = none
  | .body, _ => True

/-- `HttpRequest.SameAt` is reflexive. -/
@[refl] theorem HttpRequest.SameAt.refl (s : ReqSlot) (r : HttpRequest HttpBody) :
    HttpRequest.SameAt s r r := by
  cases s <;> rfl

/-- `HttpRequest.SameAt` is symmetric. -/
theorem HttpRequest.SameAt.symm {s : ReqSlot} {r₁ r₂ : HttpRequest HttpBody}
    (h : HttpRequest.SameAt s r₁ r₂) : HttpRequest.SameAt s r₂ r₁ := by
  cases s <;> exact Eq.symm h

/-- `HttpRequest.SameAt` is transitive. -/
theorem HttpRequest.SameAt.trans {s : ReqSlot} {r₁ r₂ r₃ : HttpRequest HttpBody}
    (h₁ : HttpRequest.SameAt s r₁ r₂) (h₂ : HttpRequest.SameAt s r₂ r₃) :
    HttpRequest.SameAt s r₁ r₃ := by
  cases s <;> exact Eq.trans h₁ h₂

/-- A freshly constructed empty HTTP request is empty at every `ReqSlot`. -/
theorem HttpRequest.EmptyAt_empty (m : Std.Http.Method) (s : ReqSlot) :
    HttpRequest.EmptyAt s ⟨m, [], [], [], .empty, none⟩ := by
  cases s <;> trivial

/-! ## Static path segments and open part metadata -/

/-- Static path segment pattern extracted from a list of `RoutePart`s. -/
inductive PathSeg : Type where
  /-- Exact literal segment. -/
  | lit (segment : String)
  /-- Wildcard typed capture segment. -/
  | capture (name : String)
  /-- Trailing catch-all capture matching zero or more remaining segments. -/
  | captureAll (name : String)
  deriving DecidableEq, BEq, Repr

/-- Wire location of a request parameter extractor for static introspection and OpenAPI export. -/
inductive ParamLoc : Type where
  /-- Single-segment or catch-all path capture. -/
  | path
  /-- URL query parameter. -/
  | query
  /-- HTTP request header. -/
  | header
  /-- HTTP `Cookie` parameter. -/
  | cookie
  deriving DecidableEq, BEq, Repr

/-- Open metadata descriptor for a path, query, header, or cookie parameter extractor. -/
structure PartParamMeta where
  /-- Parameter wire location. -/
  loc : ParamLoc
  /-- Parameter name (normalized lowercase for headers). -/
  name : String
  /-- Whether the parameter is required. -/
  required : Bool := true
  /-- Whether repeated values are accepted (array schema). -/
  multi : Bool := false
  /-- Whether this is a valueless boolean query flag. -/
  flag : Bool := false
  /-- Whether this is a trailing catch-all path segment. -/
  catchAll : Bool := false
  /-- Base scalar wire representation. -/
  atom : Scalar
  /-- Refinement bounds and pattern constraints emitted into JSON Schema / OpenAPI. -/
  constraints : ScalarConstraints := {}
  deriving Repr

/-- Open metadata descriptor for a request body extractor. -/
structure PartBodyMeta where
  /-- Request media type (e.g. `"application/json"`). -/
  contentType : String
  /-- Optional structured schema (`none` for opaque/form/multipart bodies). -/
  schema? : Option Schema := none
  /-- Whether the body carries arbitrary raw bytes (`contentMediaType`). -/
  isBinary : Bool := false
  /-- Whether an empty request body is rejected. -/
  required : Bool := true
  deriving Repr

/-- Open introspection metadata attached to a `RoutePart`. Literal segments leave both fields
`none`; custom extractors populate `param?` or `body?` without editing core introspection code. -/
structure PartMeta where
  /-- Optional parameter descriptor (path, query, header, or cookie). -/
  param? : Option PartParamMeta := none
  /-- Optional request-body descriptor. -/
  body? : Option PartBodyMeta := none
  deriving Repr

/-! ## Open `RoutePart` structure and framing lawfulness -/

/-- A single composable HTTP request component. Open structure allowing custom extractors
with verified separation framing via `RoutePart.Lawful`. -/
structure RoutePart : Type 1 where
  /-- Parameter type contributed by this part (`PUnit` when `hasParam = false`). -/
  Param : Type
  /-- Whether this part contributes a handler argument. -/
  hasParam : Bool := true
  /-- Canonical value for parameter-free parts. -/
  unitParam : hasParam = false → Param
  /-- Optional path segment pattern matched by this part. -/
  pathSeg? : Option PathSeg := none
  /-- Optional non-path request slot occupied by this part. -/
  slot? : Option ReqSlot := none
  /-- Local static validity check (slash-free literal, non-empty capture, valid RFC token). -/
  wf : Bool := true
  /-- Encode a typed parameter onto an already-built `HttpRequest`. -/
  encode : Param → HttpRequest HttpBody → HttpRequest HttpBody
  /-- Decode a typed parameter and return remaining path segments. -/
  decode : List String → HttpRequest HttpBody → Except DecodeError (Param × List String)
  /-- Open static introspection descriptor. -/
  doc : PartMeta := {}

/-- Separation-framing and round-trip lawfulness for a `RoutePart`. -/
class RoutePart.Lawful (part : RoutePart) : Prop where
  /-- Any declared `ReqSlot` has ASCII-lowercase header names. -/
  slot_norm : ∀ s, part.slot? = some s → s.isNorm = true
  /-- Encoding never changes `req.method`. -/
  encode_method : ∀ (v : part.Param) (req : HttpRequest HttpBody),
    (part.encode v req).method = req.method
  /-- Encoding updates `req.path` according to `part.pathSeg?`. -/
  encode_path : ∀ (v : part.Param) (req : HttpRequest HttpBody),
    match part.pathSeg? with
    | none => (part.encode v req).path = req.path
    | some (.lit s) => (part.encode v req).path = s :: req.path
    | some (.capture _) => ∃ seg, (part.encode v req).path = seg :: req.path
    | some (.captureAll _) => True
  /-- Encoding preserves every normalized `ReqSlot` disjoint from `part.slot?`. -/
  encode_frame : part.wf = true → ∀ (s : ReqSlot) (v : part.Param) (req : HttpRequest HttpBody),
    s.isNorm = true → (∀ s₀, part.slot? = some s₀ → s₀.disjoint s = true) →
    HttpRequest.SameAt s (part.encode v req) req
  /-- Decoding recovers `v` and the untouched tail path whenever `part.slot?` agrees and is
  empty in `reqRest` (and `reqRest.path = []` for `.captureAll`). -/
  decode_encode : part.wf = true → ∀ (v : part.Param) (reqRest req : HttpRequest HttpBody),
    (∀ n, part.pathSeg? = some (.captureAll n) → reqRest.path = []) →
    (∀ s, part.slot? = some s → HttpRequest.SameAt s req (part.encode v reqRest)) →
    (∀ s, part.slot? = some s → HttpRequest.EmptyAt s reqRest) →
    part.decode (part.encode v reqRest).path req = .ok (v, reqRest.path)

/-! ## Cast-free parameter telescopes (`ParamsCons`, `RequestSpec`) -/

/-- Combine parameter types `A` and `B`, eliding unit slots so parameter-free routes have type
`PUnit` and single-input routes have type `A` directly. -/
@[reducible] def ParamsCons (hasA : Bool) (A : Type) (hasB : Bool) (B : Type) : Type :=
  match hasA, hasB with
  | true, true => A × B
  | true, false => A
  | false, _ => B

namespace ParamsCons

/-- Construct a `ParamsCons` value from `a` and `b`. -/
@[reducible] def mk : (hasA : Bool) → {A : Type} → (hasB : Bool) → {B : Type} →
    A → B → ParamsCons hasA A hasB B
  | true, _, true, _, a, b => (a, b)
  | true, _, false, _, a, _ => a
  | false, _, _, _, _, b => b

/-- Project the head component of a `ParamsCons` value. -/
@[reducible] def fst : {hasA : Bool} → {A : Type} → {hasB : Bool} → {B : Type} →
    (hasA = false → A) → ParamsCons hasA A hasB B → A
  | true, _, true, _, _, x => x.1
  | true, _, false, _, _, x => x
  | false, _, _, _, d, _ => d rfl

/-- Project the tail component of a `ParamsCons` value. -/
@[reducible] def snd : {hasA : Bool} → {A : Type} → {hasB : Bool} → {B : Type} →
    (hasB = false → B) → ParamsCons hasA A hasB B → B
  | true, _, true, _, _, x => x.2
  | true, _, false, _, d, _ => d rfl
  | false, _, _, _, _, x => x

/-- Projecting the head of `ParamsCons.mk` recovers `a`. -/
@[simp] theorem fst_mk {hasA hasB : Bool} {A B : Type} (defA : hasA = false → A)
    (a : A) (b : B) (h : ∀ heq : hasA = false, a = defA heq) :
    fst defA (mk hasA hasB a b) = a := by
  cases hasA <;> cases hasB <;> simp only [fst, mk]
  all_goals exact (h rfl).symm

/-- Projecting the tail of `ParamsCons.mk` recovers `b`. -/
@[simp] theorem snd_mk {hasA hasB : Bool} {A B : Type} (defB : hasB = false → B)
    (a : A) (b : B) (h : ∀ heq : hasB = false, b = defB heq) :
    snd defB (mk hasA hasB a b) = b := by
  cases hasA <;> cases hasB <;> simp only [snd, mk]
  exact (h rfl).symm

/-- Reconstructing a `ParamsCons` from its `fst` and `snd` projections is the identity. -/
@[simp] theorem mk_fst_snd {hasA hasB : Bool} {A B : Type}
    (defA : hasA = false → A) (defB : hasB = false → B) (x : ParamsCons hasA A hasB B) :
    mk hasA hasB (fst defA x) (snd defB x) = x := by
  cases hasA <;> cases hasB <;> rfl

/-- When `hasA = false`, `ParamsCons.fst` returns the canonical default value. -/
theorem fst_of_false {hasA hasB : Bool} {A B : Type}
    (defA : hasA = false → A) (h : hasA = false) (x : ParamsCons hasA A hasB B) :
    fst defA x = defA h := by
  subst h; rfl

end ParamsCons

namespace RequestSpec

/-- Whether a route part list carries at least one non-literal parameter. -/
@[reducible] def hasAnyParam : List RoutePart → Bool
  | [] => false
  | p :: rest =>
    match p.hasParam with
    | true => true
    | false => hasAnyParam rest

/-- Cast-free right-nested parameter product computed from `parts`. -/
@[reducible] def Params : List RoutePart → Type
  | [] => PUnit
  | p :: rest => ParamsCons p.hasParam p.Param (hasAnyParam rest) (Params rest)

/-- Canonical `PUnit`-shaped value for a parameter-free route part list. -/
def defaultOfNoParams : (parts : List RoutePart) → hasAnyParam parts = false → Params parts
  | [], _ => PUnit.unit
  | p :: rest, h =>
    have hp : p.hasParam = false := by cases hp' : p.hasParam <;> simp [hasAnyParam, hp'] at h ⊢
    have hr : hasAnyParam rest = false := by simpa [hasAnyParam, hp] using h
    ParamsCons.mk p.hasParam (hasAnyParam rest) (p.unitParam hp) (defaultOfNoParams rest hr)

/-- Every value of `Params parts` equals `defaultOfNoParams` when `hasAnyParam parts = false`. -/
theorem eq_defaultOfNoParams :
    ∀ (parts : List RoutePart) (h : hasAnyParam parts = false) (p : Params parts),
      p = defaultOfNoParams parts h
  | [], _, PUnit.unit => rfl
  | part :: rest, h, p => by
    have hp : part.hasParam = false := by
      cases hp' : part.hasParam <;> simp [hasAnyParam, hp'] at h ⊢
    have hr : hasAnyParam rest = false := by simpa [hasAnyParam, hp] using h
    rw [← ParamsCons.mk_fst_snd part.unitParam (defaultOfNoParams rest) p]
    simp only [defaultOfNoParams]
    rw [eq_defaultOfNoParams rest hr (ParamsCons.snd (defaultOfNoParams rest) p),
      ParamsCons.fst_of_false part.unitParam hp p]

/-- Project `Params (p :: rest)` to `Params rest` when prepending a route part. -/
def tailParams (p : RoutePart) (rest : List RoutePart) (x : Params (p :: rest)) : Params rest :=
  ParamsCons.snd (defaultOfNoParams rest) x

/-- Extract the static path pattern from `parts`. -/
def pathPattern (parts : List RoutePart) : List PathSeg :=
  parts.filterMap (·.pathSeg?)

/-- A path pattern is well-formed iff any `.captureAll` segment appears only in final position. -/
def pathPatternWF : List PathSeg → Bool
  | [] => true
  | [.captureAll _] => true
  | .captureAll _ :: _ :: _ => false
  | _ :: rest => pathPatternWF rest

/-- Extract path capture and catch-all names in order. -/
def captureNames : List PathSeg → List String
  | [] => []
  | .lit _ :: rest => captureNames rest
  | .capture name :: rest => name :: captureNames rest
  | .captureAll name :: rest => name :: captureNames rest

/-- Extract declared query parameter names in order. -/
def queryNames (parts : List RoutePart) : List String :=
  parts.filterMap fun p ↦ match p.slot? with | some (.query n) => some n | _ => none

/-- Extract declared normalized header names in order. -/
def headerNames (parts : List RoutePart) : List String :=
  parts.filterMap fun p ↦ match p.slot? with | some (.header n) => some n | _ => none

/-- Extract declared cookie names in order. -/
def cookieNames (parts : List RoutePart) : List String :=
  parts.filterMap fun p ↦ match p.slot? with | some (.cookie n) => some n | _ => none

/-- Whether `parts` declares at least one request body extractor. -/
def hasBody (parts : List RoutePart) : Bool :=
  parts.any (·.slot? == some .body)

/-- Decidable structural well-formedness for a single endpoint's `RoutePart` list:
well-formed path pattern (`.captureAll` only last), distinct capture names, per-part `wf`,
and pairwise disjoint `ReqSlot`s. -/
def partsWF (parts : List RoutePart) : Bool :=
  pathPatternWF (pathPattern parts) &&
  decide ((captureNames (pathPattern parts)).Pairwise (· ≠ ·)) &&
  parts.all (·.wf) &&
  decide ((parts.filterMap (·.slot?)).Pairwise (fun a b ↦ a.disjoint b = true))

end RequestSpec

end PolyFunServer.Api
