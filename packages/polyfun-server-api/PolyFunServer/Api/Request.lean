module

public import PolyFunServer.Api.Parts
public import PolyFunServer.Api.Form

/-!
# Type-driven HTTP request part combinators

Builds lawful `RoutePart` combinators on top of `PolyFunServer.Api.Parts`:
* Path combinators: `RoutePart.lit` (with `Coe String RoutePart`), `Capture`, `CaptureAll`.
* Unified slot combinators via `SlotKind` / `FromSlot`: `Query` (`Option α`, `List α`, `Bool` flag,
  required `α`), `Header` (`Option α`, `List α`, required `α`), and `Cookie` (`Option α`,
  required `α`).
* Body combinators: `Body` (`FromBody`: `UrlEncodedForm`, `MultipartForm`, JSON `[HasSchema α]`)
  and `RawBody`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-! ## Private framing helpers -/

private theorem list_mapM_decode_encode {α : Type} (c : HasAtom α) (hl : @LawfulHasAtom α c)
    (xs : List α) :
    (xs.map (@HasAtom.encodeText _ c)).mapM (@HasAtom.decodeText _ c) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp [LawfulHasAtom.decodeText_encodeText, ih, bind, Except.bind, pure, Except.pure]

private theorem lookupHeaderAll_norm (hs : List (String × String)) (n : String) :
    lookupHeaderAll hs (normalizeHeaderName n) = lookupHeaderAll hs n := by
  simp [lookupHeaderAll, normalizeHeaderName, asciiToLower_idem]

private theorem body_frame {s : ReqSlot} {b : HttpBody} {req : HttpRequest HttpBody}
    (hd : ∀ s₀, some ReqSlot.body = some s₀ → s₀.disjoint s = true) :
    HttpRequest.SameAt s { req with body := b } req := by
  have hne := hd .body rfl
  cases s with
  | body => exact absurd hne (by decide)
  | query _ | header _ | cookie _ => rfl

/-! ## Path combinators (`lit`, `Capture`, `CaptureAll`) -/

/-- Static literal path segment (e.g. `"entries"`). -/
@[reducible] def RoutePart.lit (segment : String) : RoutePart where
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
@[reducible] def Capture (name : String) (α : Type) [c : HasAtom α] : RoutePart where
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
  doc := .capture name c.scalar

instance instLawfulCapture (name : String) (α : Type) [c : HasAtom α] [hl : LawfulHasAtom α] :
    (Capture name α).Lawful where
  slot_norm _ h := nomatch h
  encode_method _ _ := rfl
  encode_path a _ := ⟨c.encodeText a, rfl⟩
  encode_frame _ s _ _ _ _ := by cases s <;> rfl
  decode_encode _ a _ _ _ _ _ := by
    dsimp only [Capture] at a ⊢
    simp [Except.map, hl.decodeText_encodeText]

/-- Trailing catch-all path capture (`*name`) decoded as `List α`. -/
@[reducible] def CaptureAll (name : String) (α : Type := String) [c : HasAtom α] : RoutePart where
  Param := List α
  hasParam := true
  unitParam := nofun
  pathSeg? := some (.captureAll name)
  wf := !name.isEmpty
  encode xs req := { req with path := xs.map c.encodeText ++ req.path }
  decode rem _ := (rem.mapM c.decodeText).map (·, [])
  doc := .captureAll name c.scalar

instance instLawfulCaptureAll (name : String) (α : Type) [c : HasAtom α] [hl : LawfulHasAtom α] :
    (CaptureAll name α).Lawful where
  slot_norm _ h := nomatch h
  encode_method _ _ := rfl
  encode_path _ _ := trivial
  encode_frame _ s _ _ _ _ := by cases s <;> rfl
  decode_encode _ xs _ _ hpe _ _ := by
    simp [CaptureAll, hpe name rfl, list_mapM_decode_encode c hl xs, Except.map]

/-! ## Unified non-body HTTP slots (`Query`, `Header`, `Cookie`) -/

/-- Kind of non-body HTTP request slot (`Query`, `Header`, or `Cookie`). -/
inductive SlotKind : Type where
  /-- URL query parameter. -/
  | query
  /-- Case-insensitive HTTP header. -/
  | header
  /-- Percent-encoded HTTP `Cookie` entry. -/
  | cookie
  deriving DecidableEq, Repr

/-- Proof that a `SlotKind` supports repeated values (`Query` and `Header`). -/
class MultiSlot (k : SlotKind) : Prop where
  /-- Cookies do not carry multi-value lists. -/
  ne_cookie : k ≠ .cookie

instance : MultiSlot .query where ne_cookie := by decide
instance : MultiSlot .header where ne_cookie := by decide

namespace SlotKind

/-- Normalized `ReqSlot` occupied by `(k, name)`. -/
@[reducible] def slot : SlotKind → String → ReqSlot
  | .query, n => .query n
  | .header, n => .header (normalizeHeaderName n)
  | .cookie, n => .cookie n

/-- Local static validity check for slot name `n`. -/
@[reducible] def wf : SlotKind → String → Bool
  | .query, _ => true
  | .header, n => validHeaderName n
  | .cookie, n => validCookieName n

/-- Static introspection descriptor for slot kind `k`. -/
@[reducible] def mkDoc : SlotKind → String → Bool → Bool → Bool → Scalar → PartDoc
  | .query, n, r, m, f, a => .query n r m f a
  | .header, n, r, m, _, a => .header (normalizeHeaderName n) r m a
  | .cookie, n, r, _, _, a => .cookie n r a

/-- Prepend raw string value `v` at slot `(k, n)`. -/
@[reducible] def put : SlotKind → String → String → HttpRequest HttpBody → HttpRequest HttpBody
  | .query, n, v, req => { req with query := (n, some v) :: req.query }
  | .header, n, v, req => { req with headers := (normalizeHeaderName n, v) :: req.headers }
  | .cookie, n, v, req =>
    { req with headers := ("cookie", n ++ "=" ++ percentEncode v) :: req.headers }

/-- Prepend a list of raw values at slot `(k, n)`. -/
@[reducible] def putList (k : SlotKind) (n : String) (vs : List String)
    (req : HttpRequest HttpBody) : HttpRequest HttpBody :=
  vs.foldr (k.put n) req

/-- Read the head string value at slot `(k, n)` (percent-decoding cookies). -/
@[reducible] def get? : SlotKind → String → HttpRequest HttpBody →
    Except DecodeError (Option String)
  | .query, n, req =>
    match lookupQuery req.query n with
    | some (some raw) => .ok (some raw)
    | _ => .ok none
  | .header, n, req => .ok (lookupHeader req.headers n)
  | .cookie, n, req =>
    match lookupCookie req.headers n with
    | none => .ok none
    | some e => (percentDecode e).map some

/-- Read all non-empty string values at multi-valued slot `(k, n)`. -/
@[reducible] def getList : SlotKind → String → HttpRequest HttpBody → List String
  | .query, n, req => (lookupQueryAll req.query n).filterMap id
  | .header, n, req => lookupHeaderAll req.headers n
  | .cookie, _, _ => []

private theorem slot_norm (k : SlotKind) (n : String) : (k.slot n).isNorm = true := by
  cases k <;> simp [ReqSlot.isNorm, asciiToLower_idem]

private theorem put_method (k : SlotKind) (n v : String) (req : HttpRequest HttpBody) :
    (k.put n v req).method = req.method := by cases k <;> rfl

private theorem put_path (k : SlotKind) (n v : String) (req : HttpRequest HttpBody) :
    (k.put n v req).path = req.path := by cases k <;> rfl

private theorem put_frame (k : SlotKind) (n v : String) {s : ReqSlot} {req : HttpRequest HttpBody}
    (hwf : k.wf n = true) (hsn : s.isNorm = true) (hd : (k.slot n).disjoint s = true) :
    HttpRequest.SameAt s (k.put n v req) req := by
  cases k with
  | query =>
    cases s with
    | query q =>
      simp only [slot, ReqSlot.disjoint, bne_iff_ne, ne_eq, ReqSlot.query.injEq] at hd
      exact lookupQueryAll_cons_of_ne _ _ hd
    | header _ | cookie _ | body => rfl
  | header =>
    cases s with
    | query _ | body => rfl
    | header q =>
      simp only [ReqSlot.disjoint, bne_iff_ne, ne_eq, ReqSlot.header.injEq] at hd
      have hqn : normalizeHeaderName q = q := by simpa [ReqSlot.isNorm] using hsn
      exact lookupHeaderAll_cons_of_ne v req.headers
        (by simpa [normalizeHeaderName, asciiToLower_idem, hqn] using hd)
    | cookie _ =>
      simp only [ReqSlot.disjoint, bne_iff_ne] at hd
      exact lookupCookie_cons_nonCookie v req.headers
        (by simpa [normalizeHeaderName, asciiToLower_idem] using hd)
  | cookie =>
    cases s with
    | query _ | body => rfl
    | header q =>
      simp only [ReqSlot.disjoint, bne_iff_ne] at hd
      have hqn : normalizeHeaderName q = q := by simpa [ReqSlot.isNorm] using hsn
      exact lookupHeaderAll_cons_of_ne _ req.headers (by simpa [norm_cookie, hqn] using hd.symm)
    | cookie q =>
      simp only [ReqSlot.disjoint, bne_iff_ne, ne_eq, ReqSlot.cookie.injEq] at hd
      exact lookupCookie_cons_cookie_of_ne hwf hd _

private theorem putList_method (k : SlotKind) (n : String) (vs : List String)
    (req : HttpRequest HttpBody) : (k.putList n vs req).method = req.method := by
  induction vs with | nil => rfl | cons v _ ih => simp [putList, put_method, ih]

private theorem putList_path (k : SlotKind) (n : String) (vs : List String)
    (req : HttpRequest HttpBody) : (k.putList n vs req).path = req.path := by
  induction vs with | nil => rfl | cons v _ ih => simp [putList, put_path, ih]

private theorem putList_frame (k : SlotKind) (n : String) (vs : List String) {s : ReqSlot}
    {req : HttpRequest HttpBody} (hwf : k.wf n = true) (hsn : s.isNorm = true)
    (hd : (k.slot n).disjoint s = true) : HttpRequest.SameAt s (k.putList n vs req) req := by
  induction vs with
  | nil => rfl
  | cons v _ ih => exact (k.put_frame n v hwf hsn hd).trans ih

private theorem get?_congr (k : SlotKind) (n : String) {r₁ r₂ : HttpRequest HttpBody}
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
  | cookie => simp [get?, show lookupCookie r₁.headers n = lookupCookie r₂.headers n from hs]

private theorem get?_put_self (k : SlotKind) (n v : String) (req : HttpRequest HttpBody)
    (hwf : k.wf n = true) : k.get? n (k.put n v req) = .ok (some v) := by
  cases k with
  | query => simp [get?, lookupQuery_eq_head?_lookupQueryAll, lookupQueryAll_cons_self]
  | header => simp [get?, lookupHeader_eq_head?_lookupHeaderAll, lookupHeaderAll_cons_self]
  | cookie =>
    simp [get?, lookupCookie_cons_cookie_self hwf, percentDecode_percentEncode, Except.map]

private theorem get?_empty (k : SlotKind) (n : String) (req : HttpRequest HttpBody)
    (he : HttpRequest.EmptyAt (k.slot n) req) : k.get? n req = .ok none := by
  cases k with
  | query =>
    dsimp only [HttpRequest.EmptyAt] at he
    simp [get?, lookupQuery_eq_head?_lookupQueryAll, he]
  | header =>
    simp only [HttpRequest.EmptyAt, lookupHeaderAll_norm] at he
    simp [get?, lookupHeader_eq_head?_lookupHeaderAll, he]
  | cookie => simp [get?, show lookupCookie req.headers n = none from he]

private theorem getList_putList {k : SlotKind} (hk : k ≠ .cookie) (n : String)
    (vs : List String) (req : HttpRequest HttpBody)
    (he : HttpRequest.EmptyAt (k.slot n) req) : k.getList n (k.putList n vs req) = vs := by
  cases k with
  | cookie => exact absurd rfl hk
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

private theorem getList_putList_of_empty {k : SlotKind} (hk : k ≠ .cookie) (n : String)
    (vs : List String) {reqRest req : HttpRequest HttpBody}
    (hs : HttpRequest.SameAt (k.slot n) req (k.putList n vs reqRest))
    (he : HttpRequest.EmptyAt (k.slot n) reqRest) : k.getList n req = vs := by
  have hc : k.getList n req = k.getList n (k.putList n vs reqRest) := by
    cases k with
    | cookie => exact absurd rfl hk
    | query => dsimp only [HttpRequest.SameAt] at hs; simp [getList, hs]
    | header => simp only [HttpRequest.SameAt, lookupHeaderAll_norm] at hs; simp [getList, hs]
  rw [hc, getList_putList hk n vs reqRest he]

end SlotKind

/-- Type-driven codec for `Query`, `Header`, and `Cookie` (`Option α`, `List α`, `Bool`, `α`). -/
class FromSlot (k : SlotKind) (α : Type) where
  /-- Encode the typed value onto `req`. -/
  encodeSlot : String → α → HttpRequest HttpBody → HttpRequest HttpBody
  /-- Decode the typed value from `req`. -/
  decodeSlot : String → HttpRequest HttpBody → Except DecodeError α
  /-- Introspection descriptor flags `(required, multi, flag, atom)`. -/
  docFlags : Bool × Bool × Bool × Scalar

/-- Separation-framing and round-trip lawfulness for `FromSlot k α`. -/
class LawfulFromSlot (k : SlotKind) (α : Type) [inst : FromSlot k α] : Prop where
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

/-- Build a `RoutePart` from a `SlotKind` and its `FromSlot` instance. -/
@[reducible] def mkSlotPart (k : SlotKind) (name : String) (α : Type)
    [fs : FromSlot k α] : RoutePart where
  Param := α
  hasParam := true
  unitParam := nofun
  slot? := some (k.slot name)
  wf := k.wf name
  encode := fs.encodeSlot name
  decode rem req := (fs.decodeSlot name req).map (·, rem)
  doc := let (r, m, f, a) := fs.docFlags; k.mkDoc name r m f a

instance instLawfulMkSlotPart (k : SlotKind) (name : String) (α : Type)
    [fs : FromSlot k α] [hl : LawfulFromSlot k α] : (mkSlotPart k name α).Lawful where
  slot_norm _ h := by cases h; exact k.slot_norm name
  encode_method v req := hl.encode_method name v req
  encode_path v req := hl.encode_path name v req
  encode_frame hwf s v req hsn hd := hl.encode_frame name s v req hwf hsn (hd _ rfl)
  decode_encode hwf v reqRest req _ hs he := by
    simp only [mkSlotPart, Except.map] at hs ⊢
    rw [hl.encode_path name v reqRest,
      hl.decode_encode name v reqRest req hwf (hs _ rfl) (he _ rfl)]

/-- Type-driven query parameter combinator (`Option α`, `List α`, `Bool` flag, or required `α`). -/
abbrev Query (name : String) (α : Type) [FromSlot .query α] : RoutePart :=
  mkSlotPart .query name α

instance instLawfulQuery (name : String) (α : Type)
    [FromSlot .query α] [LawfulFromSlot .query α] : (Query name α).Lawful :=
  instLawfulMkSlotPart .query name α

/-- Type-driven request header combinator (`Option α`, `List α`, or required `α`). -/
abbrev Header (name : String) (α : Type) [FromSlot .header α] : RoutePart :=
  mkSlotPart .header name α

instance instLawfulHeader (name : String) (α : Type)
    [FromSlot .header α] [LawfulFromSlot .header α] : (Header name α).Lawful :=
  instLawfulMkSlotPart .header name α

/-- Type-driven request cookie combinator (`Option α` or required `α`). -/
abbrev Cookie (name : String) (α : Type := String) [FromSlot .cookie α] : RoutePart :=
  mkSlotPart .cookie name α

instance instLawfulCookie (name : String) (α : Type)
    [FromSlot .cookie α] [LawfulFromSlot .cookie α] : (Cookie name α).Lawful :=
  instLawfulMkSlotPart .cookie name α

instance (priority := high) instFromSlotOption (k : SlotKind) (α : Type) [c : HasAtom α] :
    FromSlot k (Option α) where
  encodeSlot n v req := match v with | some a => k.put n (c.encodeText a) req | none => req
  decodeSlot n req := do
    match ← k.get? n req with
    | none => pure none
    | some raw => (c.decodeText raw).map some
  docFlags := (false, false, false, c.scalar)

instance (priority := high) instLawfulFromSlotOption (k : SlotKind) (α : Type)
    [c : HasAtom α] [hl : LawfulHasAtom α] : LawfulFromSlot k (Option α) where
  encode_method _ v _ := by cases v <;> simp [FromSlot.encodeSlot, SlotKind.put_method]
  encode_path _ v _ := by cases v <;> simp [FromSlot.encodeSlot, SlotKind.put_path]
  encode_frame n _ v _ hwf hsn hd := by cases v <;> [rfl; exact k.put_frame n _ hwf hsn hd]
  decode_encode n v rr req hwf hs he := by
    simp only [FromSlot.decodeSlot, k.get?_congr n hs]
    cases v <;> simp [FromSlot.encodeSlot, k.get?_empty n rr he, k.get?_put_self n _ rr hwf,
      hl.decodeText_encodeText, bind, Except.bind, Except.map, pure, Except.pure]

instance (priority := low) instFromSlotReq (k : SlotKind) (α : Type) [c : HasAtom α] :
    FromSlot k α where
  encodeSlot n a req := k.put n (c.encodeText a) req
  decodeSlot n req := do
    match ← k.get? n req with
    | none => .error (.missingField n)
    | some raw => c.decodeText raw
  docFlags := (true, false, false, c.scalar)

instance (priority := low) instLawfulFromSlotReq (k : SlotKind) (α : Type)
    [c : HasAtom α] [hl : LawfulHasAtom α] : LawfulFromSlot k α where
  encode_method _ _ _ := k.put_method ..
  encode_path _ _ _ := k.put_path ..
  encode_frame n _ _ _ hwf hsn hd := k.put_frame n _ hwf hsn hd
  decode_encode n v rr req hwf hs _ := by
    simp [FromSlot.decodeSlot, FromSlot.encodeSlot, k.get?_congr n hs,
      k.get?_put_self n _ rr hwf, hl.decodeText_encodeText, bind, Except.bind]

@[nolint unusedArguments]
instance (priority := high) instFromSlotList (k : SlotKind) [MultiSlot k] (α : Type)
    [c : HasAtom α] : FromSlot k (List α) where
  encodeSlot n xs req := k.putList n (xs.map c.encodeText) req
  decodeSlot n req := (k.getList n req).mapM c.decodeText
  docFlags := (false, true, false, c.scalar)

instance (priority := high) instLawfulFromSlotList (k : SlotKind) [ms : MultiSlot k] (α : Type)
    [c : HasAtom α] [hl : LawfulHasAtom α] : LawfulFromSlot k (List α) where
  encode_method n xs req := k.putList_method n (xs.map c.encodeText) req
  encode_path n xs req := k.putList_path n (xs.map c.encodeText) req
  encode_frame n _ xs _ hwf hsn hd := k.putList_frame n (xs.map c.encodeText) hwf hsn hd
  decode_encode n xs _ _ _ hs he := by
    dsimp only [FromSlot.decodeSlot, FromSlot.encodeSlot] at hs ⊢
    rw [k.getList_putList_of_empty ms.ne_cookie n (xs.map c.encodeText) hs he,
      list_mapM_decode_encode c hl xs]

instance (priority := high) instFromSlotQueryBool : FromSlot .query Bool where
  encodeSlot n v req := if v then { req with query := (n, none) :: req.query } else req
  decodeSlot n req := .ok (hasQueryFlag req.query n)
  docFlags := (false, false, true, .bool)

instance (priority := high) instLawfulFromSlotQueryBool : LawfulFromSlot .query Bool where
  encode_method _ v _ := by cases v <;> rfl
  encode_path _ v _ := by cases v <;> rfl
  encode_frame n s v _ _ _ hd := by
    cases s with
    | query q =>
      simp only [SlotKind.slot, ReqSlot.disjoint, bne_iff_ne, ne_eq, ReqSlot.query.injEq] at hd
      cases v <;> [rfl; exact lookupQueryAll_cons_of_ne _ _ hd]
    | header _ | cookie _ | body => cases v <;> rfl
  decode_encode n v rr req _ hs he := by
    have hq : lookupQuery req.query n =
        lookupQuery (instFromSlotQueryBool.encodeSlot n v rr).query n := by
      simpa [lookupQuery_eq_head?_lookupQueryAll] using congrArg List.head? hs
    have hqe : lookupQuery rr.query n = none := by
      rw [lookupQuery_eq_head?_lookupQueryAll, he]; rfl
    cases v <;> simp [FromSlot.encodeSlot, FromSlot.decodeSlot, hasQueryFlag, hq, hqe]

/-! ## Request bodies (`Body`, `RawBody`) -/

/-- Type-driven codec resolving `UrlEncodedForm`, `MultipartForm`, and JSON `[HasSchema α]`. -/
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
  encode_frame _ _ _ _ _ hd := body_frame hd
  decode_encode _ v _ req _ hs _ := by
    dsimp only [Body] at v ⊢
    simp [show req.body = fb.encodeBody v from hs .body rfl, Except.map, hl.decode_encode]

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
  encodeBody form := let (ct, bs) := encodeMultipart form; .raw ct bs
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
  decode_encode a := by simp [FromBody.encodeBody, FromBody.decodeBody, hl.decodeJson_encodeJson]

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
  encode_frame _ _ _ _ _ hd := body_frame hd
  decode_encode _ _ _ req _ hs _ := by
    have hb : req.body = .raw contentType _ := hs .body rfl
    simp [RawBody, hb]

end PolyFunServer.Api
