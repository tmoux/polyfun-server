module

public import PolyFunServer.Api.Parts

/-!
# Type-driven HTTP request part combinators

Builds lawful `RequestPart` combinators on top of `PolyFunServer.Api.Parts`:
* Path combinators: `RequestPart.lit` (with `Coe String RequestPart`), `Capture`, `CaptureAll`.
* Unified slot combinators via `KeyedSlot` / `KeyedSlotCodec`: `Query` (`Option α`, `List α`,
  `Bool` flag, required `α`) and `Header` (`Option α`, `List α`, required `α`).
* Body combinators: `Body` (`BodyCodec`: JSON `[WireCodec α]`, extensible in leaf modules such as
  `Api.Form` and `Api.Multipart`) and `RawBody`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-! ## Private framing helpers -/

private theorem list_mapM_decode_encode {α : Type} (c : ScalarCodec α)
    (hl : @LawfulScalarCodec α c) (xs : List α) :
    (xs.map (@ScalarCodec.encodeText _ c)).mapM (@ScalarCodec.decodeText _ c) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp [LawfulScalarCodec.decodeText_encodeText, ih, bind, Except.bind, pure, Except.pure]

private theorem lookupHeaderAll_norm (hs : List (String × String)) (n : String) :
    lookupHeaderAll hs (normalizeHeaderName n) = lookupHeaderAll hs n := by
  simp [lookupHeaderAll, normalizeHeaderName, asciiToLower_idem]

private theorem body_frame {s : RequestSlot} {b : HttpBody} {req : HttpRequest HttpBody}
    (hd : ∀ s₀, some RequestSlot.body = some s₀ → s₀.disjoint s = true) :
    HttpRequest.SameAt s { req with body := b } req := by
  have hne := hd .body rfl
  cases s with
  | body => exact absurd hne (by decide)
  | query _ | header _ => rfl

/-! ## Path combinators (`lit`, `Capture`, `CaptureAll`) -/

/-- Static literal path segment (e.g. `"entries"`). -/
@[reducible] def RequestPart.lit (segment : String) : RequestPart where
  Param := PUnit
  hasParam := false
  unitParam _ := PUnit.unit
  pathSeg? := some (.lit segment)
  wf := !segment.toList.contains '/'
  encode _ req := { req with path := segment :: req.path }
  decode rem _ :=
    match rem with
    | seg :: tail =>
      if seg == segment then .ok ((), tail)
      else .error (.parse s!"path segment '{segment}'" seg)
    | [] => .error (.missingField segment)
  partMeta := {}

instance : Coe String RequestPart := ⟨RequestPart.lit⟩

instance instLawfulRequestPartLit (segment : String) : (RequestPart.lit segment).Lawful where
  slot_norm _ h := nomatch h
  encode_method _ _ := rfl
  encode_path _ _ := rfl
  encode_frame _ s _ _ _ _ := by cases s <;> rfl
  decode_encode _ v _ _ _ _ _ := by cases v; simp [RequestPart.lit]

/-- Typed single-segment path capture (`:name`). -/
@[reducible] def Capture (name : String) (α : Type) [c : ScalarCodec α] : RequestPart where
  Param := α
  hasParam := true
  unitParam := nofun
  pathSeg? := some (.capture name)
  wf := !name.isEmpty
  encode a req := { req with path := c.encodeText a :: req.path }
  decode rem _ :=
    match rem with
    | seg :: tail => (c.decodeText seg).map (·, tail)
    | [] => .error (.missingField name)
  partMeta :=
    { param? := some { loc := .path, name, atom := c.scalar, constraints := c.constraints } }

instance instLawfulCapture (name : String) (α : Type)
    [c : ScalarCodec α] [hl : LawfulScalarCodec α] : (Capture name α).Lawful where
  slot_norm _ h := nomatch h
  encode_method _ _ := rfl
  encode_path a _ := ⟨c.encodeText a, rfl⟩
  encode_frame _ s _ _ _ _ := by cases s <;> rfl
  decode_encode _ a _ _ _ _ _ := by
    dsimp only [Capture] at a ⊢
    simp [Except.map, hl.decodeText_encodeText]

/-- Trailing catch-all path capture (`*name`) decoded as `List α`. -/
@[reducible] def CaptureAll (name : String) (α : Type := String)
    [c : ScalarCodec α] : RequestPart where
  Param := List α
  hasParam := true
  unitParam := nofun
  pathSeg? := some (.captureAll name)
  wf := !name.isEmpty
  encode xs req := { req with path := xs.map c.encodeText ++ req.path }
  decode rem _ := (rem.mapM c.decodeText).map (·, [])
  partMeta :=
    { param? := some
        { loc := .path, name, multi := true, catchAll := true,
          atom := c.scalar, constraints := c.constraints } }

instance instLawfulCaptureAll (name : String) (α : Type)
    [c : ScalarCodec α] [hl : LawfulScalarCodec α] : (CaptureAll name α).Lawful where
  slot_norm _ h := nomatch h
  encode_method _ _ := rfl
  encode_path _ _ := trivial
  encode_frame _ s _ _ _ _ := by cases s <;> rfl
  decode_encode _ xs _ _ hpe _ _ := by
    simp [CaptureAll, hpe name rfl, list_mapM_decode_encode c hl xs, Except.map]

/-! ## Unified non-body HTTP slots (`Query`, `Header`) -/

/-- Kind of non-body HTTP request slot (`Query` or `Header`). -/
inductive KeyedSlot : Type where
  /-- URL query parameter. -/
  | query
  /-- Case-insensitive HTTP header. -/
  | header
  deriving DecidableEq, Repr

namespace KeyedSlot

/-- Normalized `RequestSlot` occupied by `(k, name)`. -/
@[reducible] def slot : KeyedSlot → String → RequestSlot
  | .query, n => .query n
  | .header, n => .header (normalizeHeaderName n)

/-- Local static validity check for slot name `n`. -/
@[reducible] def wf : KeyedSlot → String → Bool
  | .query, _ => true
  | .header, n => isValidHeaderName n

/-- Parameter location tag for `PartMeta`. -/
@[reducible] def paramLoc : KeyedSlot → ParamLoc
  | .query => .query
  | .header => .header

/-- Static introspection descriptor for slot kind `k`. -/
@[reducible] def mkMeta (k : KeyedSlot) (n : String) (req mul flg : Bool)
    (atom : Scalar) (constraints : ScalarConstraints := {}) : PartMeta :=
  let nm := match k with | .query => n | .header => normalizeHeaderName n
  { param? := some { loc := k.paramLoc, name := nm, required := req, multi := mul,
                     flag := flg, atom, constraints } }

/-- Prepend raw string value `v` at slot `(k, n)`. -/
@[reducible] def put : KeyedSlot → String → String → HttpRequest HttpBody → HttpRequest HttpBody
  | .query, n, v, req => { req with query := (n, some v) :: req.query }
  | .header, n, v, req => { req with headers := (normalizeHeaderName n, v) :: req.headers }

/-- Prepend a list of raw values at slot `(k, n)`. -/
@[reducible] def putList (k : KeyedSlot) (n : String) (vs : List String)
    (req : HttpRequest HttpBody) : HttpRequest HttpBody :=
  vs.foldr (k.put n) req

/-- Read the head string value at slot `(k, n)`. -/
@[reducible] def get? : KeyedSlot → String → HttpRequest HttpBody →
    Except DecodeError (Option String)
  | .query, n, req =>
    match lookupQuery req.query n with
    | some (some raw) => .ok (some raw)
    | _ => .ok none
  | .header, n, req => .ok (lookupHeader req.headers n)

/-- Read all non-empty string values at multi-valued slot `(k, n)`. -/
@[reducible] def getList : KeyedSlot → String → HttpRequest HttpBody → List String
  | .query, n, req => (lookupQueryAll req.query n).filterMap id
  | .header, n, req => lookupHeaderAll req.headers n

private theorem slot_norm (k : KeyedSlot) (n : String) : (k.slot n).isNorm = true := by
  cases k <;> simp [RequestSlot.isNorm, asciiToLower_idem]

private theorem put_method (k : KeyedSlot) (n v : String) (req : HttpRequest HttpBody) :
    (k.put n v req).method = req.method := by cases k <;> rfl

private theorem put_path (k : KeyedSlot) (n v : String) (req : HttpRequest HttpBody) :
    (k.put n v req).path = req.path := by cases k <;> rfl

private theorem put_frame (k : KeyedSlot) (n v : String) {s : RequestSlot}
    {req : HttpRequest HttpBody}
    (hwf : k.wf n = true) (hsn : s.isNorm = true) (hd : (k.slot n).disjoint s = true) :
    HttpRequest.SameAt s (k.put n v req) req := by
  cases k with
  | query =>
    cases s with
    | query q =>
      simp only [slot, RequestSlot.disjoint, bne_iff_ne, ne_eq, RequestSlot.query.injEq] at hd
      exact lookupQueryAll_cons_of_ne _ _ hd
    | header _ | body => rfl
  | header =>
    cases s with
    | query _ | body => rfl
    | header q =>
      simp only [RequestSlot.disjoint, bne_iff_ne, ne_eq, RequestSlot.header.injEq] at hd
      have hqn : normalizeHeaderName q = q := by simpa [RequestSlot.isNorm] using hsn
      exact lookupHeaderAll_cons_of_ne v req.headers
        (by simpa [normalizeHeaderName, asciiToLower_idem, hqn] using hd)

private theorem putList_method (k : KeyedSlot) (n : String) (vs : List String)
    (req : HttpRequest HttpBody) : (k.putList n vs req).method = req.method := by
  induction vs with | nil => rfl | cons v _ ih => simp [putList, put_method, ih]

private theorem putList_path (k : KeyedSlot) (n : String) (vs : List String)
    (req : HttpRequest HttpBody) : (k.putList n vs req).path = req.path := by
  induction vs with | nil => rfl | cons v _ ih => simp [putList, put_path, ih]

private theorem putList_frame (k : KeyedSlot) (n : String) (vs : List String) {s : RequestSlot}
    {req : HttpRequest HttpBody} (hwf : k.wf n = true) (hsn : s.isNorm = true)
    (hd : (k.slot n).disjoint s = true) : HttpRequest.SameAt s (k.putList n vs req) req := by
  induction vs with
  | nil => rfl
  | cons v _ ih => exact (k.put_frame n v hwf hsn hd).trans ih

private theorem get?_congr (k : KeyedSlot) (n : String) {r₁ r₂ : HttpRequest HttpBody}
    (hs : HttpRequest.SameAt (k.slot n) r₁ r₂) : k.get? n r₁ = k.get? n r₂ := by
  cases k with
  | query =>
    have hq : lookupQuery r₁.query n = lookupQuery r₂.query n := by
      simpa [lookupQuery_eq_head?_lookupQueryAll] using congrArg List.head? hs
    simp [get?, hq]
  | header =>
    simp only [HttpRequest.SameAt, lookupHeaderAll_norm] at hs
    have hh : lookupHeader r₁.headers n = lookupHeader r₂.headers n := by
      simpa [lookupHeader_eq_head?_lookupHeaderAll] using congrArg List.head? hs
    simp [get?, hh]

private theorem get?_put_self (k : KeyedSlot) (n v : String) (req : HttpRequest HttpBody)
    (_hwf : k.wf n = true) : k.get? n (k.put n v req) = .ok (some v) := by
  cases k with
  | query => simp [get?, lookupQuery_eq_head?_lookupQueryAll, lookupQueryAll_cons_self]
  | header => simp [get?, lookupHeader_eq_head?_lookupHeaderAll, lookupHeaderAll_cons_self]

private theorem get?_empty (k : KeyedSlot) (n : String) (req : HttpRequest HttpBody)
    (he : HttpRequest.EmptyAt (k.slot n) req) : k.get? n req = .ok none := by
  cases k with
  | query =>
    dsimp only [HttpRequest.EmptyAt] at he
    simp [get?, lookupQuery_eq_head?_lookupQueryAll, he]
  | header =>
    simp only [HttpRequest.EmptyAt, lookupHeaderAll_norm] at he
    simp [get?, lookupHeader_eq_head?_lookupHeaderAll, he]

private theorem getList_putList (k : KeyedSlot) (n : String)
    (vs : List String) (req : HttpRequest HttpBody)
    (he : HttpRequest.EmptyAt (k.slot n) req) : k.getList n (k.putList n vs req) = vs := by
  cases k with
  | query =>
    induction vs with
    | nil => dsimp only [HttpRequest.EmptyAt] at he; simp [putList, getList, he]
    | cons _ _ ih =>
      simp only [putList, List.foldr_cons, getList, put, lookupQueryAll_cons_self]
      exact congrArg (_ :: ·) ih
  | header =>
    induction vs with
    | nil =>
      simp only [HttpRequest.EmptyAt, lookupHeaderAll_norm] at he; simp [putList, getList, he]
    | cons _ _ ih =>
      simp only [putList, List.foldr_cons, getList, put, lookupHeaderAll_cons_self, ih]

private theorem getList_putList_of_empty (k : KeyedSlot) (n : String)
    (vs : List String) {reqRest req : HttpRequest HttpBody}
    (hs : HttpRequest.SameAt (k.slot n) req (k.putList n vs reqRest))
    (he : HttpRequest.EmptyAt (k.slot n) reqRest) : k.getList n req = vs := by
  have hc : k.getList n req = k.getList n (k.putList n vs reqRest) := by
    cases k with
    | query => dsimp only [HttpRequest.SameAt] at hs; simp [getList, hs]
    | header => simp only [HttpRequest.SameAt, lookupHeaderAll_norm] at hs; simp [getList, hs]
  rw [hc, getList_putList k n vs reqRest he]

end KeyedSlot

/-- Type-driven codec for `Query` and `Header` (`Option α`, `List α`, `Bool`, `α`). -/
class KeyedSlotCodec (k : KeyedSlot) (α : Type) where
  /-- Encode the typed value onto `req`. -/
  encodeSlot : String → α → HttpRequest HttpBody → HttpRequest HttpBody
  /-- Decode the typed value from `req`. -/
  decodeSlot : String → HttpRequest HttpBody → Except DecodeError α
  /-- Introspection descriptor builder for slot name `n`. -/
  mkMeta : String → PartMeta

/-- Separation-framing and round-trip lawfulness for `KeyedSlotCodec k α`. -/
class LawfulKeyedSlotCodec (k : KeyedSlot) (α : Type) [inst : KeyedSlotCodec k α] : Prop where
  /-- Encoding leaves `method` unchanged. -/
  encode_method : ∀ name v req, (inst.encodeSlot name v req).method = req.method
  /-- Encoding leaves `path` unchanged. -/
  encode_path : ∀ name v req, (inst.encodeSlot name v req).path = req.path
  /-- Encoding preserves all normalized slots disjoint from `k.slot name`. -/
  encode_frame : ∀ name s v req, k.wf name = true → s.isNorm = true →
    (k.slot name).disjoint s = true → HttpRequest.SameAt s (inst.encodeSlot name v req) req
  /-- Decoding recovers `v` when `k.slot name` agrees and is empty in `reqRest`. -/
  decode_encode : ∀ name v reqRest req, k.wf name = true →
    HttpRequest.SameAt (k.slot name) req (inst.encodeSlot name v reqRest) →
    HttpRequest.EmptyAt (k.slot name) reqRest → inst.decodeSlot name req = .ok v

/-- Build a `RequestPart` from a `KeyedSlot` and its `KeyedSlotCodec` instance. -/
@[reducible] def mkSlotPart (k : KeyedSlot) (name : String) (α : Type)
    [fs : KeyedSlotCodec k α] : RequestPart where
  Param := α
  hasParam := true
  unitParam := nofun
  slot? := some (k.slot name)
  wf := k.wf name
  encode := fs.encodeSlot name
  decode rem req := (fs.decodeSlot name req).map (·, rem)
  partMeta := fs.mkMeta name

instance instLawfulMkSlotPart (k : KeyedSlot) (name : String) (α : Type)
    [fs : KeyedSlotCodec k α] [hl : LawfulKeyedSlotCodec k α] : (mkSlotPart k name α).Lawful where
  slot_norm _ h := by cases h; exact k.slot_norm name
  encode_method v req := hl.encode_method name v req
  encode_path v req := hl.encode_path name v req
  encode_frame hwf s v req hsn hd := hl.encode_frame name s v req hwf hsn (hd _ rfl)
  decode_encode hwf v reqRest req _ hs he := by
    simp only [mkSlotPart, Except.map] at hs ⊢
    rw [hl.encode_path name v reqRest,
      hl.decode_encode name v reqRest req hwf (hs _ rfl) (he _ rfl)]

/-- Type-driven query parameter combinator (`Option α`, `List α`, `Bool` flag, or required `α`). -/
abbrev Query (name : String) (α : Type) [KeyedSlotCodec .query α] : RequestPart :=
  mkSlotPart .query name α

instance instLawfulQuery (name : String) (α : Type)
    [KeyedSlotCodec .query α] [LawfulKeyedSlotCodec .query α] : (Query name α).Lawful :=
  instLawfulMkSlotPart .query name α

/-- Type-driven request header combinator (`Option α`, `List α`, or required `α`). -/
abbrev Header (name : String) (α : Type) [KeyedSlotCodec .header α] : RequestPart :=
  mkSlotPart .header name α

instance instLawfulHeader (name : String) (α : Type)
    [KeyedSlotCodec .header α] [LawfulKeyedSlotCodec .header α] : (Header name α).Lawful :=
  instLawfulMkSlotPart .header name α

instance (priority := high) instKeyedSlotCodecOption (k : KeyedSlot) (α : Type)
    [c : ScalarCodec α] : KeyedSlotCodec k (Option α) where
  encodeSlot n v req := match v with | some a => k.put n (c.encodeText a) req | none => req
  decodeSlot n req := do
    match ← k.get? n req with
    | none => pure none
    | some raw => (c.decodeText raw).map some
  mkMeta n := k.mkMeta n false false false c.scalar c.constraints

instance (priority := high) instLawfulKeyedSlotCodecOption (k : KeyedSlot) (α : Type)
    [c : ScalarCodec α] [hl : LawfulScalarCodec α] : LawfulKeyedSlotCodec k (Option α) where
  encode_method _ v _ := by cases v <;> simp [KeyedSlotCodec.encodeSlot, KeyedSlot.put_method]
  encode_path _ v _ := by cases v <;> simp [KeyedSlotCodec.encodeSlot, KeyedSlot.put_path]
  encode_frame n _ v _ hwf hsn hd := by cases v <;> [rfl; exact k.put_frame n _ hwf hsn hd]
  decode_encode n v rr req hwf hs he := by
    simp only [KeyedSlotCodec.decodeSlot, k.get?_congr n hs]
    cases v <;> simp [KeyedSlotCodec.encodeSlot, k.get?_empty n rr he, k.get?_put_self n _ rr hwf,
      hl.decodeText_encodeText, bind, Except.bind, Except.map, pure, Except.pure]

instance (priority := low) instKeyedSlotCodecReq (k : KeyedSlot) (α : Type)
    [c : ScalarCodec α] : KeyedSlotCodec k α where
  encodeSlot n a req := k.put n (c.encodeText a) req
  decodeSlot n req := do
    match ← k.get? n req with
    | none => .error (.missingField n)
    | some raw => c.decodeText raw
  mkMeta n := k.mkMeta n true false false c.scalar c.constraints

instance (priority := low) instLawfulKeyedSlotCodecReq (k : KeyedSlot) (α : Type)
    [c : ScalarCodec α] [hl : LawfulScalarCodec α] : LawfulKeyedSlotCodec k α where
  encode_method _ _ _ := k.put_method ..
  encode_path _ _ _ := k.put_path ..
  encode_frame n _ _ _ hwf hsn hd := k.put_frame n _ hwf hsn hd
  decode_encode n v rr req hwf hs _ := by
    simp [KeyedSlotCodec.decodeSlot, KeyedSlotCodec.encodeSlot, k.get?_congr n hs,
      k.get?_put_self n _ rr hwf, hl.decodeText_encodeText, bind, Except.bind]

instance (priority := high) instKeyedSlotCodecList (k : KeyedSlot) (α : Type)
    [c : ScalarCodec α] : KeyedSlotCodec k (List α) where
  encodeSlot n xs req := k.putList n (xs.map c.encodeText) req
  decodeSlot n req := (k.getList n req).mapM c.decodeText
  mkMeta n := k.mkMeta n false true false c.scalar c.constraints

instance (priority := high) instLawfulKeyedSlotCodecList (k : KeyedSlot) (α : Type)
    [c : ScalarCodec α] [hl : LawfulScalarCodec α] : LawfulKeyedSlotCodec k (List α) where
  encode_method n xs req := k.putList_method n (xs.map c.encodeText) req
  encode_path n xs req := k.putList_path n (xs.map c.encodeText) req
  encode_frame n _ xs _ hwf hsn hd := k.putList_frame n (xs.map c.encodeText) hwf hsn hd
  decode_encode n xs _ _ _ hs he := by
    dsimp only [KeyedSlotCodec.decodeSlot, KeyedSlotCodec.encodeSlot] at hs ⊢
    rw [k.getList_putList_of_empty n (xs.map c.encodeText) hs he,
      list_mapM_decode_encode c hl xs]

instance (priority := high) instKeyedSlotCodecQueryBool : KeyedSlotCodec .query Bool where
  encodeSlot n v req := if v then { req with query := (n, none) :: req.query } else req
  decodeSlot n req := .ok (hasQueryFlag req.query n)
  mkMeta n := KeyedSlot.mkMeta .query n false false true .bool

instance (priority := high) instLawfulKeyedSlotCodecQueryBool :
    LawfulKeyedSlotCodec .query Bool where
  encode_method _ v _ := by cases v <;> rfl
  encode_path _ v _ := by cases v <;> rfl
  encode_frame n s v _ _ _ hd := by
    cases s with
    | query q =>
      simp only [KeyedSlot.slot, RequestSlot.disjoint, bne_iff_ne, ne_eq,
        RequestSlot.query.injEq] at hd
      cases v <;> [rfl; exact lookupQueryAll_cons_of_ne _ _ hd]
    | header _ | body => cases v <;> rfl
  decode_encode n v rr req _ hs he := by
    have hq : lookupQuery req.query n =
        lookupQuery (instKeyedSlotCodecQueryBool.encodeSlot n v rr).query n := by
      simpa [lookupQuery_eq_head?_lookupQueryAll] using congrArg List.head? hs
    have hqe : lookupQuery rr.query n = none := by
      rw [lookupQuery_eq_head?_lookupQueryAll, he]; rfl
    cases v <;> simp [KeyedSlotCodec.encodeSlot, KeyedSlotCodec.decodeSlot, hasQueryFlag, hq, hqe]

/-! ## Request bodies (`Body`, `RawBody`) -/

/-- Type-driven codec resolving JSON `[WireCodec α]` and extensible body formats in leaf
modules. -/
class BodyCodec (α : Type) where
  /-- Encode the typed body onto `req.body`. -/
  encodeBody : α → HttpBody
  /-- Decode the typed body from `req.body`. -/
  decodeBody : HttpBody → Except DecodeError α
  /-- Open introspection descriptor for the request body. -/
  partMeta : PartMeta

/-- Round-trip lawfulness for `BodyCodec α`. -/
class LawfulBodyCodec (α : Type) [inst : BodyCodec α] : Prop where
  /-- Decoding an encoded body recovers the original value. -/
  decode_encode : ∀ v : α, inst.decodeBody (inst.encodeBody v) = .ok v

/-- Type-driven request body combinator (JSON `α`, or form/multipart when imported). -/
@[reducible] def Body (α : Type) [fb : BodyCodec α] : RequestPart where
  Param := α
  hasParam := true
  unitParam := nofun
  slot? := some .body
  encode v req := { req with body := fb.encodeBody v }
  decode rem req := (fb.decodeBody req.body).map (·, rem)
  partMeta := fb.partMeta

instance instLawfulBody (α : Type) [fb : BodyCodec α] [hl : LawfulBodyCodec α] :
    (Body α).Lawful where
  slot_norm _ h := by cases h; rfl
  encode_method _ _ := rfl
  encode_path _ _ := rfl
  encode_frame _ _ _ _ _ hd := body_frame hd
  decode_encode _ v _ req _ hs _ := by
    dsimp only [Body] at v ⊢
    simp [show req.body = fb.encodeBody v from hs .body rfl, Except.map, hl.decode_encode]

instance (priority := low) instBodyCodecJson (α : Type) [c : WireCodec α] : BodyCodec α where
  encodeBody a := .json (c.encodeJson a)
  decodeBody
    | .json j => c.decodeJson j
    | _ => .error (.parse "json body" "non-json")
  partMeta := { body? := some { contentType := "application/json", schema? := some c.schema } }

instance (priority := low) instLawfulBodyCodecJson (α : Type) [c : WireCodec α]
    [hl : LawfulWireCodec α] : LawfulBodyCodec α where
  decode_encode a := by simp [BodyCodec.encodeBody, BodyCodec.decodeBody, hl.decodeJson_encodeJson]

/-- Raw binary request body expecting media type `contentType`. -/
@[reducible] def RawBody (contentType : String) : RequestPart where
  Param := ByteArray
  hasParam := true
  unitParam := nofun
  slot? := some .body
  encode bs req := { req with body := .raw contentType bs }
  decode rem req :=
    match req.body with
    | .raw actualCt bs =>
      if mediaTypeEssence actualCt == mediaTypeEssence contentType then .ok (bs, rem)
      else .error (.parse contentType actualCt)
    | _ => .error (.parse "raw body" "non-raw")
  partMeta := { body? := some { contentType, isBinary := true } }

instance instLawfulRawBody (contentType : String) : (RawBody contentType).Lawful where
  slot_norm _ h := by cases h; rfl
  encode_method _ _ := rfl
  encode_path _ _ := rfl
  encode_frame _ _ _ _ _ hd := body_frame hd
  decode_encode _ _ _ req _ hs _ := by
    have hb : req.body = .raw contentType _ := hs .body rfl
    simp [RawBody, hb]

end PolyFunServer.Api
