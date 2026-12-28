module

public import PolyFunServer.Api.Response
public import PolyFunServer.Api.Form

/-!
# Open request parts, separation framing, and type-driven input combinators

Defines:
* `ReqSlot` and `HttpRequest.{SameAt, EmptyAt}` separation framing over query parameters,
  normalized headers, cookies, and body payload.
* `RoutePart`: an open record of encoder, decoder, static `PathSeg`, optional `ReqSlot`,
  well-formedness flag, and `PartDoc` metadata (with `RoutePart.Lawful` framing laws).
* `ParamsCons` and `RequestSpec.Params`: cast-free right-nested parameter telescopes.
* Type-driven combinators: `RoutePart.lit` (with `Coe String RoutePart`), `Capture`, `CaptureAll`,
  `Query` (`FromQuery`), `Header` (`FromHeader`), `Cookie` (`FromCookie`), `Body` (`FromBody`),
  and `RawBody`.
* `RequestSpec.partsWF`: checks path pattern shape, distinct capture names, per-part `wf`
  (slash-free literals, non-empty capture names, RFC 9110 header/cookie tokens), and pairwise
  disjoint `ReqSlot`s.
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

/-- Query slots are disjoint iff their parameter names differ. -/
@[simp] theorem disjoint_query_query (a b : String) :
    (ReqSlot.query a).disjoint (.query b) = (a != b) := by
  by_cases h : a = b <;> simp [disjoint, bne, h]

/-- Header slots are disjoint iff their normalized header names differ. -/
@[simp] theorem disjoint_header_header (a b : String) :
    (ReqSlot.header a).disjoint (.header b) = (a != b) := by
  by_cases h : a = b <;> simp [disjoint, bne, h]

/-- Cookie slots are disjoint iff their cookie names differ. -/
@[simp] theorem disjoint_cookie_cookie (a b : String) :
    (ReqSlot.cookie a).disjoint (.cookie b) = (a != b) := by
  by_cases h : a = b <;> simp [disjoint, bne, h]

/-- A header slot is disjoint from a cookie slot iff the header is not `"cookie"`. -/
@[simp] theorem disjoint_header_cookie (a b : String) :
    (ReqSlot.header a).disjoint (.cookie b) = (a != "cookie") := rfl

/-- A cookie slot is disjoint from a header slot iff the header is not `"cookie"`. -/
@[simp] theorem disjoint_cookie_header (a b : String) :
    (ReqSlot.cookie a).disjoint (.header b) = (b != "cookie") := rfl

/-- Two body slots are never disjoint. -/
@[simp] theorem disjoint_body_body : ReqSlot.body.disjoint .body = false := rfl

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

/-! ## Static path segments and part metadata -/

/-- Static path segment pattern extracted from a list of `RoutePart`s. -/
inductive PathSeg : Type where
  /-- Exact literal segment. -/
  | lit (segment : String)
  /-- Wildcard typed capture segment. -/
  | capture (name : String)
  /-- Trailing catch-all capture matching zero or more remaining segments. -/
  | captureAll (name : String)
  deriving DecidableEq, BEq, Repr

/-- Static introspection metadata describing a single `RoutePart`. -/
inductive PartDoc : Type where
  /-- Literal path segment. -/
  | lit (segment : String)
  /-- Single-segment path capture. -/
  | capture (name : String) (atom : Scalar)
  /-- Trailing catch-all path capture. -/
  | captureAll (name : String) (atom : Scalar)
  /-- Query parameter (optional, required, multi-value, or flag). -/
  | query (name : String) (required multi flag : Bool) (atom : Scalar)
  /-- Request header (optional, required, or multi-value). -/
  | header (name : String) (required multi : Bool) (atom : Scalar)
  /-- Request cookie (optional or required). -/
  | cookie (name : String) (required : Bool) (atom : Scalar)
  /-- JSON request body. -/
  | jsonBody (schema : Schema)
  /-- Raw request body with media type. -/
  | rawBody (contentType : String)
  /-- URL-encoded form body. -/
  | formBody
  /-- Multipart form-data body. -/
  | multipartBody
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
  /-- Static introspection descriptor. -/
  doc : PartDoc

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

/-! ## Private framing helpers for built-in parts -/

private theorem lookupQueryAll_map_ne {α : Type} (name k : String) (f : α → String)
    (hne : name ≠ k) (xs : List α) :
    lookupQueryAll (xs.map fun a ↦ (name, some (f a))) k = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [lookupQueryAll_cons_of_ne _ _ hne, ih]

private theorem lookupHeaderAll_map_ne {α : Type} (name k : String) (f : α → String)
    (hne : normalizeHeaderName name ≠ normalizeHeaderName k) (xs : List α) :
    lookupHeaderAll (xs.map fun a ↦ (normalizeHeaderName name, f a)) k = [] := by
  have hne' : normalizeHeaderName (normalizeHeaderName name) ≠ normalizeHeaderName k := by
    simpa [normalizeHeaderName, asciiToLower_idem] using hne
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [lookupHeaderAll_cons_of_ne _ _ hne', ih]

private theorem lookupCookie_map_nonCookie {α : Type} (name k : String) (f : α → String)
    (hne : normalizeHeaderName name ≠ "cookie") (xs : List α) :
    lookupCookie (xs.map fun a ↦ (normalizeHeaderName name, f a)) k = lookupCookie [] k := by
  have hne' : normalizeHeaderName (normalizeHeaderName name) ≠ "cookie" := by
    simpa [normalizeHeaderName, asciiToLower_idem] using hne
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [lookupCookie_cons_nonCookie _ _ hne', ih]

private theorem lookupHeaderAll_append_of_map {α : Type} (name k : String) (f : α → String)
    (xs : List α) (hs : List (String × String))
    (hne : normalizeHeaderName name ≠ normalizeHeaderName k) :
    lookupHeaderAll (xs.map (fun a ↦ (normalizeHeaderName name, f a)) ++ hs) k =
      lookupHeaderAll hs k := by
  rw [lookupHeaderAll_append, lookupHeaderAll_map_ne name k f hne xs, List.nil_append]

private theorem lookupCookie_append_of_map {α : Type} (name k : String) (f : α → String)
    (xs : List α) (hs : List (String × String))
    (hne : normalizeHeaderName name ≠ "cookie") :
    lookupCookie (xs.map (fun a ↦ (normalizeHeaderName name, f a)) ++ hs) k =
      lookupCookie hs k := by
  have hne' : normalizeHeaderName (normalizeHeaderName name) ≠ "cookie" := by
    simpa [normalizeHeaderName, asciiToLower_idem] using hne
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simpa [List.map_cons, List.cons_append, lookupCookie_cons_nonCookie _ _ hne'] using ih

private theorem lookupQueryAll_map_self {α : Type} (name : String) (f : α → String)
    (xs : List α) :
    (lookupQueryAll (xs.map fun a ↦ (name, some (f a))) name).filterMap id = xs.map f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, lookupQueryAll_cons_self]
    exact congrArg (List.cons _) ih

private theorem lookupHeaderAll_map_self {α : Type} (name : String) (f : α → String)
    (xs : List α) :
    lookupHeaderAll (xs.map fun a ↦ (normalizeHeaderName name, f a)) name = xs.map f := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [lookupHeaderAll_cons_self, ih]

private theorem list_mapM_decode_encode {α : Type} (codec : HasAtom α)
    (hl : @LawfulHasAtom α codec) (xs : List α) :
    (xs.map (@HasAtom.encodeText _ codec)).mapM (@HasAtom.decodeText _ codec) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp [LawfulHasAtom.decodeText_encodeText, ih, bind, Except.bind, pure, Except.pure]

private theorem lookupHeaderAll_norm (hs : List (String × String)) (name : String) :
    lookupHeaderAll hs (normalizeHeaderName name) = lookupHeaderAll hs name := by
  simp [lookupHeaderAll, normalizeHeaderName, asciiToLower_idem]

private theorem frame_header_cons {s : ReqSlot} {name v : String} {req : HttpRequest HttpBody}
    (hsn : s.isNorm = true)
    (hd : (ReqSlot.header (normalizeHeaderName name)).disjoint s = true) :
    HttpRequest.SameAt s { req with headers := (normalizeHeaderName name, v) :: req.headers }
      req := by
  cases s with
  | query _ | body => rfl
  | header k =>
    have hne : normalizeHeaderName name ≠ k := by simpa [bne_iff_ne] using hd
    have hkn : normalizeHeaderName k = k := by simpa [ReqSlot.isNorm] using hsn
    exact lookupHeaderAll_cons_of_ne v req.headers (by
      simpa [normalizeHeaderName, asciiToLower_idem, hkn] using hne)
  | cookie _ =>
    have hne : normalizeHeaderName name ≠ "cookie" := by simpa [bne_iff_ne] using hd
    exact lookupCookie_cons_nonCookie v req.headers (by
      simpa [normalizeHeaderName, asciiToLower_idem] using hne)

private theorem frame_cookie_cons {s : ReqSlot} {name val : String} {req : HttpRequest HttpBody}
    (hvn : validCookieName name = true) (hsn : s.isNorm = true)
    (hd : (ReqSlot.cookie name).disjoint s = true) :
    HttpRequest.SameAt s
      { req with headers := ("cookie", name ++ "=" ++ percentEncode val) :: req.headers } req := by
  cases s with
  | query _ | body => rfl
  | header k =>
    have hkn : normalizeHeaderName k = k := by simpa [ReqSlot.isNorm] using hsn
    have hne : k ≠ "cookie" := by simpa [bne_iff_ne] using hd
    exact lookupHeaderAll_cons_of_ne _ req.headers (by
      simpa [norm_cookie, hkn] using Ne.symm hne)
  | cookie k =>
    have hne : name ≠ k := by simpa [bne_iff_ne] using hd
    exact lookupCookie_cons_cookie_of_ne hvn hne req.headers

/-! ## Built-in `RoutePart` constructors and type-driven input classes -/

/-- Static literal path segment (e.g. `"entries"`). -/
@[reducible] def RoutePart.lit (segment : String) : RoutePart where
  Param := PUnit
  hasParam := false
  unitParam _ := PUnit.unit
  pathSeg? := some (.lit segment)
  slot? := none
  wf := !segment.toList.contains '/'
  encode _ req := { req with path := segment :: req.path }
  decode rem _ :=
    match rem with
    | seg :: tail =>
      if seg == segment then .ok (PUnit.unit, tail)
      else .error (.parseError s!"path segment '{segment}'" seg)
    | [] => .error (.missingField segment)
  doc := .lit segment

instance : Coe String RoutePart := ⟨RoutePart.lit⟩

instance instLawfulRoutePartLit (segment : String) : (RoutePart.lit segment).Lawful where
  slot_norm _ h := nomatch h
  encode_method _ _ := rfl
  encode_path _ _ := rfl
  encode_frame _ s _ _ _ _ := by cases s <;> rfl
  decode_encode _ v _ _ _ _ _ := by cases v; simp [RoutePart.lit]

/-- Typed single-segment path capture (`:name`). -/
@[reducible] def Capture (name : String) (α : Type) [codec : HasAtom α] : RoutePart where
  Param := α
  hasParam := true
  unitParam := nofun
  pathSeg? := some (.capture name)
  wf := !name.isEmpty
  encode a req := { req with path := codec.encodeText a :: req.path }
  decode rem _ :=
    match rem with
    | seg :: tail => (codec.decodeText seg).map (·, tail)
    | [] => .error (.missingField name)
  doc := .capture name codec.scalar

instance instLawfulCapture (name : String) (α : Type) [codec : HasAtom α] [hl : LawfulHasAtom α] :
    (Capture name α).Lawful where
  slot_norm _ h := nomatch h
  encode_method _ _ := rfl
  encode_path a _ := ⟨codec.encodeText a, rfl⟩
  encode_frame _ s _ _ _ _ := by cases s <;> rfl
  decode_encode _ a _ _ _ _ _ := by
    dsimp only [Capture] at a ⊢
    simp only [Except.map]
    rw [hl.decodeText_encodeText]

/-- Trailing catch-all path capture (`*name`) decoded as `List α`. -/
@[reducible] def CaptureAll (name : String) (α : Type := String) [codec : HasAtom α] :
    RoutePart where
  Param := List α
  hasParam := true
  unitParam := nofun
  pathSeg? := some (.captureAll name)
  wf := !name.isEmpty
  encode xs req := { req with path := xs.map codec.encodeText ++ req.path }
  decode rem _ := (rem.mapM codec.decodeText).map (·, [])
  doc := .captureAll name codec.scalar

instance instLawfulCaptureAll (name : String) (α : Type) [codec : HasAtom α]
    [hl : LawfulHasAtom α] : (CaptureAll name α).Lawful where
  slot_norm _ h := nomatch h
  encode_method _ _ := rfl
  encode_path _ _ := trivial
  encode_frame _ s _ _ _ _ := by cases s <;> rfl
  decode_encode _ xs reqRest _ hpe _ _ := by
    have hnil := hpe name rfl
    simp [CaptureAll, hnil, list_mapM_decode_encode codec hl xs, Except.map]

/-! ### Query parameters (`Query`) -/

/-- Type-driven codec resolving `Option α` (optional), `List α` (multi), `Bool` (flag),
and bare `α` (required) for `Query name α`. -/
class FromQuery (α : Type) where
  /-- Encode the typed query value onto `req.query`. -/
  encodeQuery : String → α → HttpRequest HttpBody → HttpRequest HttpBody
  /-- Decode the typed query value from `req.query`. -/
  decodeQuery : String → HttpRequest HttpBody → Except DecodeError α
  /-- Introspection descriptor `(required, multi, flag, atom)`. -/
  docFlags : Bool × Bool × Bool × Scalar

/-- Framing and round-trip lawfulness for `FromQuery α`. -/
class LawfulFromQuery (α : Type) [inst : FromQuery α] : Prop where
  /-- Encoding leaves `method` unchanged. -/
  encode_method : ∀ name v req, (inst.encodeQuery name v req).method = req.method
  /-- Encoding leaves `path` unchanged. -/
  encode_path : ∀ name v req, (inst.encodeQuery name v req).path = req.path
  /-- Encoding preserves all slots disjoint from `.query name`. -/
  encode_frame : ∀ name s v req, (ReqSlot.query name).disjoint s = true →
    HttpRequest.SameAt s (inst.encodeQuery name v req) req
  /-- Decoding recovers `v` when `.query name` agrees and is empty in `reqRest`. -/
  decode_encode : ∀ name v reqRest req,
    HttpRequest.SameAt (.query name) req (inst.encodeQuery name v reqRest) →
    HttpRequest.EmptyAt (.query name) reqRest →
    inst.decodeQuery name req = .ok v

/-- Type-driven query parameter combinator (`Option α`, `List α`, `Bool` flag, or required `α`). -/
@[reducible] def Query (name : String) (α : Type) [fq : FromQuery α] : RoutePart where
  Param := α
  hasParam := true
  unitParam := nofun
  slot? := some (.query name)
  encode := fq.encodeQuery name
  decode rem req := (fq.decodeQuery name req).map (·, rem)
  doc :=
    let (req_, mul, flg, atom) := fq.docFlags
    .query name req_ mul flg atom

instance instLawfulQuery (name : String) (α : Type) [fq : FromQuery α] [hl : LawfulFromQuery α] :
    (Query name α).Lawful where
  slot_norm _ h := by cases h; rfl
  encode_method v req := hl.encode_method name v req
  encode_path v req := hl.encode_path name v req
  encode_frame _ s v req _ hd := hl.encode_frame name s v req (hd _ rfl)
  decode_encode _ v reqRest req _ hs he := by
    simp only [Query, Except.map] at hs ⊢
    rw [hl.encode_path name v reqRest,
      hl.decode_encode name v reqRest req (hs _ rfl) (he _ rfl)]

instance (priority := high) instFromQueryOption (α : Type) [c : HasAtom α] :
    FromQuery (Option α) where
  encodeQuery name
    | some a, req => { req with query := (name, some (c.encodeText a)) :: req.query }
    | none, req => req
  decodeQuery name req :=
    match lookupQuery req.query name with
    | none | some none => .ok none
    | some (some raw) => (c.decodeText raw).map some
  docFlags := (false, false, false, c.scalar)

instance (priority := high) instLawfulFromQueryOption (α : Type) [c : HasAtom α]
    [hl : LawfulHasAtom α] : LawfulFromQuery (Option α) where
  encode_method _ v _ := by cases v <;> rfl
  encode_path _ v _ := by cases v <;> rfl
  encode_frame name s v req hd := by
    cases s with
    | query k =>
      cases v
      · rfl
      · exact lookupQueryAll_cons_of_ne _ _ (by simpa [bne_iff_ne] using hd)
    | header _ | cookie _ | body => cases v <;> rfl
  decode_encode name v reqRest req hs he := by
    have hq : lookupQuery req.query name =
        lookupQuery ((instFromQueryOption α).encodeQuery name v reqRest).query name := by
      simpa [lookupQuery_eq_head?_lookupQueryAll] using congrArg List.head? hs
    have hqe : lookupQuery reqRest.query name = none := by
      rw [lookupQuery_eq_head?_lookupQueryAll, he]; rfl
    cases v <;> simp [FromQuery.encodeQuery, FromQuery.decodeQuery, hq, hqe,
      hl.decodeText_encodeText, Except.map]

instance (priority := high) instFromQueryList (α : Type) [c : HasAtom α] :
    FromQuery (List α) where
  encodeQuery name xs req :=
    { req with query := xs.map (fun a ↦ (name, some (c.encodeText a))) ++ req.query }
  decodeQuery name req :=
    ((lookupQueryAll req.query name).filterMap id).mapM c.decodeText
  docFlags := (false, true, false, c.scalar)

instance (priority := high) instLawfulFromQueryList (α : Type) [c : HasAtom α]
    [hl : LawfulHasAtom α] : LawfulFromQuery (List α) where
  encode_method _ _ _ := rfl
  encode_path _ _ _ := rfl
  encode_frame name s xs req hd := by
    cases s with
    | query k =>
      have hne : name ≠ k := by simpa [bne_iff_ne] using hd
      simp only [HttpRequest.SameAt, FromQuery.encodeQuery, lookupQueryAll_append]
      rw [lookupQueryAll_map_ne name k _ hne, List.nil_append]
    | header _ | cookie _ | body => rfl
  decode_encode name xs reqRest req hs he := by
    simp only [FromQuery.encodeQuery, FromQuery.decodeQuery, HttpRequest.SameAt,
      HttpRequest.EmptyAt] at hs he ⊢
    rw [hs, lookupQueryAll_append, he, List.append_nil,
      lookupQueryAll_map_self name c.encodeText xs, list_mapM_decode_encode c hl xs]

instance (priority := high) instFromQueryBool : FromQuery Bool where
  encodeQuery name
    | true, req => { req with query := (name, none) :: req.query }
    | false, req => req
  decodeQuery name req := .ok (hasQueryFlag req.query name)
  docFlags := (false, false, true, .bool)

instance (priority := high) instLawfulFromQueryBool : LawfulFromQuery Bool where
  encode_method _ v _ := by cases v <;> rfl
  encode_path _ v _ := by cases v <;> rfl
  encode_frame name s v req hd := by
    cases s with
    | query k =>
      cases v
      · rfl
      · exact lookupQueryAll_cons_of_ne _ _ (by simpa [bne_iff_ne] using hd)
    | header _ | cookie _ | body => cases v <;> rfl
  decode_encode name v reqRest req hs he := by
    have hq : lookupQuery req.query name =
        lookupQuery (instFromQueryBool.encodeQuery name v reqRest).query name := by
      simpa [lookupQuery_eq_head?_lookupQueryAll] using congrArg List.head? hs
    have hqe : lookupQuery reqRest.query name = none := by
      rw [lookupQuery_eq_head?_lookupQueryAll, he]; rfl
    cases v <;> simp [FromQuery.encodeQuery, FromQuery.decodeQuery, hasQueryFlag, hq, hqe]

instance (priority := low) instFromQueryReq (α : Type) [c : HasAtom α] : FromQuery α where
  encodeQuery name a req := { req with query := (name, some (c.encodeText a)) :: req.query }
  decodeQuery name req :=
    match lookupQuery req.query name with
    | some (some raw) => c.decodeText raw
    | _ => .error (.missingField name)
  docFlags := (true, false, false, c.scalar)

instance (priority := low) instLawfulFromQueryReq (α : Type) [c : HasAtom α]
    [hl : LawfulHasAtom α] : LawfulFromQuery α where
  encode_method _ _ _ := rfl
  encode_path _ _ _ := rfl
  encode_frame name s _ req hd := by
    cases s with
    | query k => exact lookupQueryAll_cons_of_ne _ _ (by simpa [bne_iff_ne] using hd)
    | header _ | cookie _ | body => rfl
  decode_encode name v reqRest req hs _ := by
    have hq : lookupQuery req.query name =
        lookupQuery ((instFromQueryReq α).encodeQuery name v reqRest).query name := by
      simpa [lookupQuery_eq_head?_lookupQueryAll] using congrArg List.head? hs
    simp [FromQuery.encodeQuery, FromQuery.decodeQuery, hq, hl.decodeText_encodeText]

/-! ### Request headers (`Header`) -/

/-- Type-driven codec resolving `Option α` (optional), `List α` (multi), and bare `α` (required)
for `Header name α`. -/
class FromHeader (α : Type) where
  /-- Encode the typed header value onto `req.headers`. -/
  encodeHeader : String → α → HttpRequest HttpBody → HttpRequest HttpBody
  /-- Decode the typed header value from `req.headers`. -/
  decodeHeader : String → HttpRequest HttpBody → Except DecodeError α
  /-- Introspection descriptor `(required, multi, atom)`. -/
  docFlags : Bool × Bool × Scalar

/-- Framing and round-trip lawfulness for `FromHeader α`. -/
class LawfulFromHeader (α : Type) [inst : FromHeader α] : Prop where
  /-- Encoding leaves `method` unchanged. -/
  encode_method : ∀ name v req, (inst.encodeHeader name v req).method = req.method
  /-- Encoding leaves `path` unchanged. -/
  encode_path : ∀ name v req, (inst.encodeHeader name v req).path = req.path
  /-- Encoding preserves all normalized slots disjoint from `.header (normalizeHeaderName name)`.
  -/
  encode_frame : ∀ name s v req, s.isNorm = true →
    (ReqSlot.header (normalizeHeaderName name)).disjoint s = true →
    HttpRequest.SameAt s (inst.encodeHeader name v req) req
  /-- Decoding recovers `v` when `.header (normalizeHeaderName name)` agrees and is empty. -/
  decode_encode : ∀ name v reqRest req,
    HttpRequest.SameAt (.header (normalizeHeaderName name)) req (inst.encodeHeader name v reqRest) →
    HttpRequest.EmptyAt (.header (normalizeHeaderName name)) reqRest →
    inst.decodeHeader name req = .ok v

/-- Type-driven request header combinator (`Option α`, `List α`, or required `α`). -/
@[reducible] def Header (name : String) (α : Type) [fh : FromHeader α] : RoutePart where
  Param := α
  hasParam := true
  unitParam := nofun
  slot? := some (.header (normalizeHeaderName name))
  wf := validHeaderName name
  encode := fh.encodeHeader name
  decode rem req := (fh.decodeHeader name req).map (·, rem)
  doc :=
    let (req_, mul, atom) := fh.docFlags
    .header (normalizeHeaderName name) req_ mul atom

instance instLawfulHeader (name : String) (α : Type) [fh : FromHeader α]
    [hl : LawfulFromHeader α] : (Header name α).Lawful where
  slot_norm _ h := by cases h; simp [ReqSlot.isNorm, asciiToLower_idem]
  encode_method v req := hl.encode_method name v req
  encode_path v req := hl.encode_path name v req
  encode_frame _ s v req hsn hd := hl.encode_frame name s v req hsn (hd _ rfl)
  decode_encode _ v reqRest req _ hs he := by
    simp only [Header, Except.map] at hs ⊢
    rw [hl.encode_path name v reqRest,
      hl.decode_encode name v reqRest req (hs _ rfl) (he _ rfl)]

instance (priority := high) instFromHeaderOption (α : Type) [c : HasAtom α] :
    FromHeader (Option α) where
  encodeHeader name
    | some a, req =>
      { req with headers := (normalizeHeaderName name, c.encodeText a) :: req.headers }
    | none, req => req
  decodeHeader name req :=
    match lookupHeader req.headers name with
    | none => .ok none
    | some raw => (c.decodeText raw).map some
  docFlags := (false, false, c.scalar)

instance (priority := high) instLawfulFromHeaderOption (α : Type) [c : HasAtom α]
    [hl : LawfulHasAtom α] : LawfulFromHeader (Option α) where
  encode_method _ v _ := by cases v <;> rfl
  encode_path _ v _ := by cases v <;> rfl
  encode_frame _ _ v _ hsn hd := by
    cases v
    · rfl
    · exact frame_header_cons hsn hd
  decode_encode name v reqRest req hs he := by
    simp only [HttpRequest.SameAt, HttpRequest.EmptyAt, lookupHeaderAll_norm] at hs he
    have hh : lookupHeader req.headers name =
        lookupHeader ((instFromHeaderOption α).encodeHeader name v reqRest).headers name := by
      simpa [lookupHeader_eq_head?_lookupHeaderAll] using congrArg List.head? hs
    have hhe : lookupHeader reqRest.headers name = none := by
      rw [lookupHeader_eq_head?_lookupHeaderAll, he]; rfl
    cases v <;> simp [FromHeader.encodeHeader, FromHeader.decodeHeader, hh, hhe,
      hl.decodeText_encodeText, Except.map]

instance (priority := high) instFromHeaderList (α : Type) [c : HasAtom α] :
    FromHeader (List α) where
  encodeHeader name xs req :=
    { req with
      headers := xs.map (fun a ↦ (normalizeHeaderName name, c.encodeText a)) ++ req.headers }
  decodeHeader name req := (lookupHeaderAll req.headers name).mapM c.decodeText
  docFlags := (false, true, c.scalar)

instance (priority := high) instLawfulFromHeaderList (α : Type) [c : HasAtom α]
    [hl : LawfulHasAtom α] : LawfulFromHeader (List α) where
  encode_method _ _ _ := rfl
  encode_path _ _ _ := rfl
  encode_frame name s xs req hsn hd := by
    cases s with
    | query _ | body => rfl
    | header k =>
      have hkn : normalizeHeaderName k = k := by simpa [ReqSlot.isNorm] using hsn
      have hne : normalizeHeaderName name ≠ normalizeHeaderName k := by
        simpa [bne_iff_ne, hkn] using hd
      exact lookupHeaderAll_append_of_map name k c.encodeText xs req.headers hne
    | cookie k =>
      have hne : normalizeHeaderName name ≠ "cookie" := by simpa [bne_iff_ne] using hd
      exact lookupCookie_append_of_map name k c.encodeText xs req.headers hne
  decode_encode name xs reqRest req hs he := by
    simp only [HttpRequest.SameAt, HttpRequest.EmptyAt, lookupHeaderAll_norm] at hs he
    simp only [FromHeader.encodeHeader, FromHeader.decodeHeader] at hs ⊢
    rw [hs, lookupHeaderAll_append, he, List.append_nil,
      lookupHeaderAll_map_self name c.encodeText xs, list_mapM_decode_encode c hl xs]

instance (priority := low) instFromHeaderReq (α : Type) [c : HasAtom α] : FromHeader α where
  encodeHeader name a req :=
    { req with headers := (normalizeHeaderName name, c.encodeText a) :: req.headers }
  decodeHeader name req :=
    match lookupHeader req.headers name with
    | none => .error (.missingField name)
    | some raw => c.decodeText raw
  docFlags := (true, false, c.scalar)

instance (priority := low) instLawfulFromHeaderReq (α : Type) [c : HasAtom α]
    [hl : LawfulHasAtom α] : LawfulFromHeader α where
  encode_method _ _ _ := rfl
  encode_path _ _ _ := rfl
  encode_frame _ _ _ _ hsn hd := frame_header_cons hsn hd
  decode_encode name v reqRest req hs _ := by
    simp only [HttpRequest.SameAt, lookupHeaderAll_norm] at hs
    have hh : lookupHeader req.headers name =
        lookupHeader ((instFromHeaderReq α).encodeHeader name v reqRest).headers name := by
      simpa [lookupHeader_eq_head?_lookupHeaderAll] using congrArg List.head? hs
    simp [FromHeader.encodeHeader, FromHeader.decodeHeader, hh, hl.decodeText_encodeText]

/-! ### Request cookies (`Cookie`) -/

/-- Type-driven codec resolving `Option α` (optional) and bare `α` (required) for `Cookie name α`.
-/
class FromCookie (α : Type) where
  /-- Encode the typed cookie value onto `req.headers`. -/
  encodeCookie : String → α → HttpRequest HttpBody → HttpRequest HttpBody
  /-- Decode the typed cookie value from `req.headers`. -/
  decodeCookie : String → HttpRequest HttpBody → Except DecodeError α
  /-- Introspection descriptor `(required, atom)`. -/
  docFlags : Bool × Scalar

/-- Framing and round-trip lawfulness for `FromCookie α`. -/
class LawfulFromCookie (α : Type) [inst : FromCookie α] : Prop where
  /-- Encoding leaves `method` unchanged. -/
  encode_method : ∀ name v req, (inst.encodeCookie name v req).method = req.method
  /-- Encoding leaves `path` unchanged. -/
  encode_path : ∀ name v req, (inst.encodeCookie name v req).path = req.path
  /-- Encoding preserves all normalized slots disjoint from `.cookie name`. -/
  encode_frame : ∀ name s v req, validCookieName name = true → s.isNorm = true →
    (ReqSlot.cookie name).disjoint s = true →
    HttpRequest.SameAt s (inst.encodeCookie name v req) req
  /-- Decoding recovers `v` when `.cookie name` agrees and is empty in `reqRest`. -/
  decode_encode : ∀ name v reqRest req, validCookieName name = true →
    HttpRequest.SameAt (.cookie name) req (inst.encodeCookie name v reqRest) →
    HttpRequest.EmptyAt (.cookie name) reqRest →
    inst.decodeCookie name req = .ok v

/-- Type-driven request cookie combinator (`Option α` or required `α`). -/
@[reducible] def Cookie (name : String) (α : Type := String) [fc : FromCookie α] : RoutePart where
  Param := α
  hasParam := true
  unitParam := nofun
  slot? := some (.cookie name)
  wf := validCookieName name
  encode := fc.encodeCookie name
  decode rem req := (fc.decodeCookie name req).map (·, rem)
  doc :=
    let (req_, atom) := fc.docFlags
    .cookie name req_ atom

instance instLawfulCookie (name : String) (α : Type) [fc : FromCookie α]
    [hl : LawfulFromCookie α] : (Cookie name α).Lawful where
  slot_norm _ h := by cases h; rfl
  encode_method v req := hl.encode_method name v req
  encode_path v req := hl.encode_path name v req
  encode_frame hwf s v req hsn hd := hl.encode_frame name s v req hwf hsn (hd _ rfl)
  decode_encode hwf v reqRest req _ hs he := by
    simp only [Cookie, Except.map] at hs ⊢
    rw [hl.encode_path name v reqRest,
      hl.decode_encode name v reqRest req hwf (hs _ rfl) (he _ rfl)]

instance (priority := high) instFromCookieOption (α : Type) [c : HasAtom α] :
    FromCookie (Option α) where
  encodeCookie name
    | some a, req =>
      { req with
        headers := ("cookie", name ++ "=" ++ percentEncode (c.encodeText a)) :: req.headers }
    | none, req => req
  decodeCookie name req :=
    match lookupCookie req.headers name with
    | none => .ok none
    | some enc => do
      let raw ← percentDecode enc
      let val ← c.decodeText raw
      pure (some val)
  docFlags := (false, c.scalar)

instance (priority := high) instLawfulFromCookieOption (α : Type) [c : HasAtom α]
    [hl : LawfulHasAtom α] : LawfulFromCookie (Option α) where
  encode_method _ v _ := by cases v <;> rfl
  encode_path _ v _ := by cases v <;> rfl
  encode_frame _ _ v _ hvn hsn hd := by
    cases v
    · rfl
    · exact frame_cookie_cons hvn hsn hd
  decode_encode name v reqRest req hvn hs he := by
    simp only [HttpRequest.SameAt, HttpRequest.EmptyAt] at hs he
    cases v <;> simp [FromCookie.encodeCookie, FromCookie.decodeCookie, hs, he,
      lookupCookie_cons_cookie_self hvn, percentDecode_percentEncode,
      hl.decodeText_encodeText, bind, Except.bind, pure, Except.pure]

instance (priority := low) instFromCookieReq (α : Type) [c : HasAtom α] : FromCookie α where
  encodeCookie name a req :=
    { req with
      headers := ("cookie", name ++ "=" ++ percentEncode (c.encodeText a)) :: req.headers }
  decodeCookie name req :=
    match lookupCookie req.headers name with
    | none => .error (.missingField name)
    | some enc => do
      let raw ← percentDecode enc
      c.decodeText raw
  docFlags := (true, c.scalar)

instance (priority := low) instLawfulFromCookieReq (α : Type) [c : HasAtom α]
    [hl : LawfulHasAtom α] : LawfulFromCookie α where
  encode_method _ _ _ := rfl
  encode_path _ _ _ := rfl
  encode_frame _ _ _ _ hvn hsn hd := frame_cookie_cons hvn hsn hd
  decode_encode name _ reqRest req hvn hs _ := by
    simp only [HttpRequest.SameAt] at hs
    simp [FromCookie.encodeCookie, FromCookie.decodeCookie, hs,
      lookupCookie_cons_cookie_self hvn, percentDecode_percentEncode,
      hl.decodeText_encodeText, bind, Except.bind]

/-! ### Request bodies (`Body`, `RawBody`) -/

/-- Type-driven codec resolving `UrlEncodedForm`, `MultipartForm`, and JSON `[HasSchema α]`
for `Body α`. -/
class FromBody (α : Type) where
  /-- Encode the typed body onto `req.body`. -/
  encodeBody : α → HttpBody
  /-- Decode the typed body from `req.body`. -/
  decodeBody : HttpBody → Except DecodeError α
  /-- Introspection descriptor for the request body. -/
  doc : PartDoc

/-- Round-trip lawfulness for `FromBody α`. -/
class LawfulFromBody (α : Type) [inst : FromBody α] : Prop where
  /-- Decoding an encoded body recovers the original value. -/
  decode_encode : ∀ v : α, inst.decodeBody (inst.encodeBody v) = .ok v

/-- Type-driven request body combinator (`UrlEncodedForm`, `MultipartForm`, or JSON `α`). -/
@[reducible] def Body (α : Type) [fb : FromBody α] : RoutePart where
  Param := α
  hasParam := true
  unitParam := nofun
  slot? := some .body
  encode v req := { req with body := fb.encodeBody v }
  decode rem req := (fb.decodeBody req.body).map (·, rem)
  doc := fb.doc

instance instLawfulBody (α : Type) [fb : FromBody α] [hl : LawfulFromBody α] :
    (Body α).Lawful where
  slot_norm _ h := by cases h; rfl
  encode_method _ _ := rfl
  encode_path _ _ := rfl
  encode_frame _ s _ _ _ hd := by
    have hne := hd .body rfl
    cases s with
    | body => simp at hne
    | query _ | header _ | cookie _ => rfl
  decode_encode _ v _ req _ hs _ := by
    dsimp only [Body] at v ⊢
    have hb : req.body = fb.encodeBody v := hs .body rfl
    simp only [hb, Except.map]
    rw [hl.decode_encode]

instance (priority := high) instFromBodyForm : FromBody UrlEncodedForm where
  encodeBody form := .raw "application/x-www-form-urlencoded" (encodeFormUrlEncoded form)
  decodeBody
    | .raw actualCt bs =>
      if mediaTypeEssence actualCt == "application/x-www-form-urlencoded" then
        decodeFormUrlEncoded bs
      else .error (.parseError "application/x-www-form-urlencoded" actualCt)
    | .empty => .ok ⟨[]⟩
    | .json _ => .error (.parseError "form body" "json")
  doc := .formBody

instance (priority := high) instLawfulFromBodyForm : LawfulFromBody UrlEncodedForm where
  decode_encode form := by
    have hct : mediaTypeEssence "application/x-www-form-urlencoded" ==
        "application/x-www-form-urlencoded" := by decide
    simp [FromBody.encodeBody, FromBody.decodeBody, hct, decodeFormUrlEncoded_encodeFormUrlEncoded]

instance (priority := high) instFromBodyMultipart : FromBody MultipartForm where
  encodeBody form :=
    let (ct, bs) := encodeMultipart form
    .raw ct bs
  decodeBody
    | .raw actualCt bs => decodeMultipart actualCt bs
    | _ => .error (.parseError "multipart/form-data body" "non-raw")
  doc := .multipartBody

instance (priority := low) instFromBodyJson (α : Type) [c : HasSchema α] : FromBody α where
  encodeBody a := .json (c.encodeJson a)
  decodeBody
    | .json j => c.decodeJson j
    | _ => .error (.parseError "json body" "non-json")
  doc := .jsonBody c.schema

instance (priority := low) instLawfulFromBodyJson (α : Type) [c : HasSchema α]
    [hl : LawfulHasSchema α] : LawfulFromBody α where
  decode_encode a := by
    simp [FromBody.encodeBody, FromBody.decodeBody, hl.decodeJson_encodeJson]

/-- Raw binary request body expecting media type `contentType`. -/
@[reducible] def RawBody (contentType : String) : RoutePart where
  Param := ByteArray
  hasParam := true
  unitParam := nofun
  slot? := some .body
  encode bs req := { req with body := .raw contentType bs }
  decode rem req :=
    match req.body with
    | .raw actualCt bs =>
      if mediaTypeEssence actualCt == mediaTypeEssence contentType then .ok (bs, rem)
      else .error (.parseError contentType actualCt)
    | _ => .error (.parseError "raw body" "non-raw")
  doc := .rawBody contentType

instance instLawfulRawBody (contentType : String) : (RawBody contentType).Lawful where
  slot_norm _ h := by cases h; rfl
  encode_method _ _ := rfl
  encode_path _ _ := rfl
  encode_frame _ s _ _ _ hd := by
    have hne := hd .body rfl
    cases s with
    | body => simp at hne
    | query _ | header _ | cookie _ => rfl
  decode_encode _ _ _ req _ hs _ := by
    have hb : req.body = .raw contentType _ := hs .body rfl
    simp [RawBody, hb]

/-! ## Cast-free parameter telescopes (`ParamsCons`, `RequestSpec.Params`) -/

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
    have hp : p.hasParam = false := by
      cases hp' : p.hasParam <;> simp [hasAnyParam, hp'] at h ⊢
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
well-formed path pattern (`.captureAll` only last), distinct capture names, per-part `wf`
(slash-free literals, non-empty capture names, RFC 9110 header/cookie tokens), and pairwise
disjoint `ReqSlot`s (distinct query/header/cookie names, cookies disjoint from `"cookie"` header,
and at most one body extractor). -/
def partsWF (parts : List RoutePart) : Bool :=
  pathPatternWF (pathPattern parts) &&
  decide ((captureNames (pathPattern parts)).Pairwise (· ≠ ·)) &&
  parts.all (·.wf) &&
  decide ((parts.filterMap (·.slot?)).Pairwise (fun a b ↦ a.disjoint b = true))

end RequestSpec

end PolyFunServer.Api
