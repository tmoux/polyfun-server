module

public import PolyFunServer.Schema.Soundness

/-!
# Configurable JSON wire styles (`WireStyle`)

Allows encoding and decoding any `Schema` / `[HasSchema α]` in alternative JSON layouts
commonly used by external APIs, with kernel-verified round-trip soundness:

* `TagStyle`:
  * `.adjacent tagField valueField` (default `"tag"` / `"value"`): `{"tag": "A", "value": ...}`.
  * `.external`: `{"A": ...}`.
  * `.internal tagField` (default `"type"`): merges `tagField: "A"` directly into each
    variant's object (requires every variant's unwrapped body to be a `.record` without
    `tagField`).
* `OptionStyle`:
  * `.nullable` (default): `none ↦ null`, `some v ↦ v` (wrapping as `{"some": v}` only when
    `inner.canBeNull = true`).
  * `.wrapped`: always `none ↦ null`, `some v ↦ {"some": v}`.
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

/-- Tagged-union JSON representation style. -/
inductive TagStyle : Type where
  /-- Adjacent tag and payload fields: `{tagField: "<tag>", valueField: <payload>}`. -/
  | adjacent (tagField : String := "tag") (valueField : String := "value")
  /-- Externally tagged single-key object: `{"<tag>": <payload>}`. -/
  | external
  /-- Internally tagged record object: `{tagField: "<tag>", ...<record fields>}`. -/
  | internal (tagField : String := "type")
  deriving DecidableEq, Repr

/-- `Option` JSON representation style. -/
inductive OptionStyle : Type where
  /-- Bare values when `inner.canBeNull = false`; `{"some": ...}` otherwise. -/
  | nullable
  /-- Always wrap `some v` as `{"some": v}` and encode `none` as `null`. -/
  | wrapped
  deriving DecidableEq, Repr

/-- Options controlling JSON wire formatting in `encodeJsonWith` / `decodeJsonWith`. -/
structure JsonEncodingOptions where
  /-- Tagged-union layout. -/
  tagStyle : TagStyle := .adjacent
  /-- Option layout. -/
  optionStyle : OptionStyle := .nullable
  deriving DecidableEq, Repr

instance : Inhabited JsonEncodingOptions := ⟨{}⟩

/-! ## Option-style helper -/

/-- Whether `.option inner` wraps `some` as `{"some": ...}` under `optStyle`. -/
def OptionStyle.wraps (optStyle : OptionStyle) (inner : Schema) : Bool :=
  match optStyle with
  | .nullable => inner.canBeNull
  | .wrapped => true

/-! ## Internal-tag schema inspection -/

/-- Unwrap transparent `.named` wrappers to inspect the underlying schema constructor. -/
def Schema.unwrapNamed : Schema → Schema
  | .named _ _ body => body.unwrapNamed
  | s => s

/-- Check that a tagged-union variant schema is compatible with `.internal tagField`
(its unwrapped body is a `.record` that does not already define `tagField`). -/
def Schema.internalTagVariantOK (tagField : String) (s : Schema) : Bool :=
  match s.unwrapNamed with
  | .record fs => !fs.names.contains tagField
  | _ => false

mutual
  /-- Well-formedness condition guaranteeing lossless round-tripping under `opts`. -/
  def Schema.WFFor (opts : JsonEncodingOptions) : Schema → Bool
    | .scalar _ => true
    | .option inner => inner.WFFor opts
    | .array elem => elem.WFFor opts
    | .dict val => val.WFFor opts
    | .record es => decide (es.names.Pairwise (· ≠ ·)) && es.WFFor opts
    | .tagged es =>
      let tagOK :=
        match opts.tagStyle with
        | .adjacent tf vf => decide (tf ≠ vf)
        | .external => true
        | .internal tf => es.allSchemas (Schema.internalTagVariantOK tf)
      tagOK && decide (es.names.Pairwise (· ≠ ·)) && es.WFFor opts
    | .dynamic _ => true
    | .named _ _ body => body.WFFor opts

  /-- Well-formedness check for an `Entries` spine under `opts`. -/
  def Entries.WFFor (opts : JsonEncodingOptions) : Entries → Bool
    | .nil => true
    | .cons _ _ f r => f.WFFor opts && r.WFFor opts

  /-- Check a predicate on every direct variant/field schema of an `Entries` spine. -/
  def Entries.allSchemas (pred : Schema → Bool) : Entries → Bool
    | .nil => true
    | .cons _ _ f r => pred f && r.allSchemas pred
end

/-! ## Style-parameterized JSON encoder and decoder -/

mutual
  /-- Encode a schema value as `Lean.Json` using `opts`.
  Precondition: `s.WFFor opts = true`. Without `WFFor`, `.adjacent tf tf` overwrites `tf` and
  `.internal tf` falls back to adjacent format for non-objects or overwrites colliding keys. -/
  def Schema.encodeJsonWith (opts : JsonEncodingOptions) : (s : Schema) → s.Denote → Json
    | .scalar s, v => s.encodeJson v
    | .option _, none => Json.null
    | .option inner, some v =>
      if opts.optionStyle.wraps inner then
        mkSingleObj "some" (inner.encodeJsonWith opts v)
      else
        inner.encodeJsonWith opts v
    | .array elem, xs => Json.arr (xs.map (elem.encodeJsonWith opts))
    | .dict val, mp => Json.obj (JsonMap.toTreeMap (mp.map (val.encodeJsonWith opts)))
    | .record fields, v => Json.obj (fields.encodeRecordMapWith opts v)
    | .tagged vars, v => vars.encodeTaggedWith opts v
    | .dynamic _, v => v.toJson
    | .named _ _ body, v => body.encodeJsonWith opts v

  /-- Encode a record spine right-to-left using `opts`. -/
  def Entries.encodeRecordMapWith (opts : JsonEncodingOptions) :
      (fs : Entries) → fs.RecordDenote → Std.TreeMap.Raw String Json compare
    | .nil, _ => Std.TreeMap.Raw.empty
    | .cons name _ f r, (vf, vr) =>
      (r.encodeRecordMapWith opts vr).insert name (f.encodeJsonWith opts vf)

  /-- Encode a tagged union value using `opts.tagStyle`. -/
  def Entries.encodeTaggedWith (opts : JsonEncodingOptions) :
      (vs : Entries) → vs.TaggedDenote → Json
    | .nil, v => nomatch v
    | .cons tag _ p _, .inl vp =>
      let enc := p.encodeJsonWith opts vp
      match opts.tagStyle with
      | .adjacent tf vf => mkPairObj tf (Json.str tag) vf enc
      | .external => mkSingleObj tag enc
      | .internal tf =>
        match enc with
        | Json.obj m => Json.obj (m.insert tf (Json.str tag))
        | other => mkPairObj tf (Json.str tag) "value" other
    | .cons _ _ _ r, .inr vr => r.encodeTaggedWith opts vr
end

mutual
  /-- Decode a `Lean.Json` value under schema `s` using `opts`. -/
  def Schema.decodeJsonWith (opts : JsonEncodingOptions) :
      (s : Schema) → Json → Except DecodeError s.Denote
    | .scalar s, j => s.decodeJson j
    | .option _, Json.null => .ok none
    | .option inner, j =>
      if opts.optionStyle.wraps inner then
        match j with
        | Json.obj m =>
          match m.get? "some" with
          | some v => (inner.decodeJsonWith opts v).map some
          | none => .error (.missingField "some")
        | _ => .error (.parseError "wrapped option object" j.compress)
      else
        (inner.decodeJsonWith opts j).map some
    | .array elem, Json.arr xs => xs.mapM (elem.decodeJsonWith opts)
    | .array _, j => .error (.parseError "array" j.compress)
    | .dict val, Json.obj m => JsonMap.mapM (val.decodeJsonWith opts) (JsonMap.ofTreeMap m)
    | .dict _, j => .error (.parseError "object map" j.compress)
    | .record fields, Json.obj m => fields.decodeRecordMapWith opts m
    | .record _, j => .error (.parseError "object" j.compress)
    | .tagged vars, Json.obj m =>
      match opts.tagStyle with
      | .adjacent tf vf =>
        match m.get? tf, m.get? vf with
        | some (Json.str tag), some val => vars.decodeTaggedWith opts tag val
        | none, _ => .error (.missingField tf)
        | some _, none => .error (.missingField vf)
        | some tj, _ => .error (.parseError "string tag" tj.compress)
      | .external =>
        match m.toList with
        | [(tag, val)] => vars.decodeTaggedWith opts tag val
        | _ => .error (.parseError "externally tagged object" (Json.obj m).compress)
      | .internal tf =>
        match m.get? tf with
        | some (Json.str tag) => vars.decodeTaggedWith opts tag (Json.obj m)
        | none => .error (.missingField tf)
        | some tj => .error (.parseError "string tag" tj.compress)
    | .tagged _, j => .error (.parseError "tagged union object" j.compress)
    | .dynamic _, j => JsonVal.ofJson j
    | .named _ _ body, j => body.decodeJsonWith opts j

  /-- Decode a record spine from a JSON object map using `opts`. -/
  def Entries.decodeRecordMapWith (opts : JsonEncodingOptions) :
      (fs : Entries) → Std.TreeMap.Raw String Json compare → Except DecodeError fs.RecordDenote
    | .nil, _ => .ok ()
    | .cons name _ f r, m =>
      match m.get? name with
      | none => .error (.missingField name)
      | some vj => do
        let vf ← f.decodeJsonWith opts vj
        let vr ← r.decodeRecordMapWith opts m
        pure (vf, vr)

  /-- Decode a tagged union payload given its discriminator `tag` using `opts`. -/
  def Entries.decodeTaggedWith (opts : JsonEncodingOptions) :
      (vs : Entries) → String → Json → Except DecodeError vs.TaggedDenote
    | .nil, tag, _ => .error (.unknownTag tag)
    | .cons vtag _ p r, tag, j =>
      if tag == vtag then
        (p.decodeJsonWith opts j).map .inl
      else
        (r.decodeTaggedWith opts tag j).map .inr
end

/-- Encode any `[HasSchema α]` value as JSON using `opts`.
Precondition: `(HasSchema.schema (α := α)).WFFor opts = true`. Without `WFFor`, `.adjacent tf tf`
overwrites `tf` and `.internal tf` falls back to adjacent format for non-objects or overwrites
colliding keys. -/
def HasSchema.encodeJsonWith {α : Type} [inst : HasSchema α]
    (opts : JsonEncodingOptions) (x : α) : Json :=
  inst.schema.encodeJsonWith opts (inst.toWire x)

/-- Decode any `[HasSchema α]` value from JSON using `opts`. -/
def HasSchema.decodeJsonWith {α : Type} [inst : HasSchema α]
    (opts : JsonEncodingOptions) (j : Json) : Except DecodeError α :=
  inst.schema.decodeJsonWith opts j >>= inst.ofWire

/-! ## Kernel-verified round-trip soundness for `WireStyle` -/

private theorem treeMap_get?_insert_self
    {m : Std.TreeMap.Raw String Json compare} (hwf : m.WF) (k : String) (v : Json) :
    (m.insert k v)[k]? = some v :=
  Std.TreeMap.Raw.getElem?_insert_self hwf

private theorem treeMap_get?_insert_ne
    {m : Std.TreeMap.Raw String Json compare} (hwf : m.WF) {k₁ k₂ : String} (v : Json)
    (hne : k₁ ≠ k₂) : (m.insert k₁ v)[k₂]? = m[k₂]? := by
  rw [Std.TreeMap.Raw.getElem?_insert hwf]
  exact ite_eq_right fun hc ↦ hne (Std.LawfulEqCmp.eq_of_compare hc)

private theorem encodeRecordMapWith_wf (opts : JsonEncodingOptions) :
    ∀ (fs : Entries) (v : fs.RecordDenote), (fs.encodeRecordMapWith opts v).WF
  | .nil, _ => Std.TreeMap.Raw.WF.empty
  | .cons _ _ _ r, (_, vr) => Std.TreeMap.Raw.WF.insert (encodeRecordMapWith_wf opts r vr)

private theorem encodeRecordMapWith_get?_none (opts : JsonEncodingOptions) :
    ∀ (fs : Entries) (v : fs.RecordDenote) (k : String),
      k ∉ fs.names → (fs.encodeRecordMapWith opts v).get? k = none
  | .nil, _, _, _ => by simp [Entries.encodeRecordMapWith, Std.TreeMap.Raw.get?_eq_getElem?]
  | .cons name _ _ r, (_, vr), k, hnot => by
    simp only [Entries.names, List.mem_cons, not_or] at hnot
    simp only [Entries.encodeRecordMapWith, Std.TreeMap.Raw.get?_eq_getElem?]
    rw [treeMap_get?_insert_ne (encodeRecordMapWith_wf opts r vr) _ (Ne.symm hnot.1)]
    simpa [Std.TreeMap.Raw.get?_eq_getElem?] using
      encodeRecordMapWith_get?_none opts r vr k hnot.2

private theorem not_mem_of_contains_eq_false :
    ∀ {xs : List String} {x : String}, xs.contains x = false → x ∉ xs
  | [], _, _, hm => by cases hm
  | y :: ys, x, h, hm => by
    simp only [List.contains, List.elem] at h
    rcases List.mem_cons.mp hm with rfl | hrest
    · simp at h
    · by_cases heq : x == y
      · simp [heq] at h
      · simp only [heq] at h
        exact not_mem_of_contains_eq_false h hrest

private theorem encodeTaggedWith_ne_null (opts : JsonEncodingOptions) :
    ∀ (es : Entries) (v : es.TaggedDenote), es.encodeTaggedWith opts v ≠ Json.null
  | .nil, v => nomatch v
  | .cons _ _ p _, .inl vp => by
    dsimp only [Entries.encodeTaggedWith]
    cases opts.tagStyle with
    | adjacent _ _ => simp [mkPairObj]
    | external => simp [mkSingleObj]
    | internal _ =>
      cases p.encodeJsonWith opts vp <;> simp [mkPairObj]
  | .cons _ _ _ r, .inr vr => encodeTaggedWith_ne_null opts r vr

private theorem encodeJsonWith_ne_null_of_not_canBeNull (opts : JsonEncodingOptions) :
    ∀ (s : Schema), s.canBeNull = false → ∀ (v : s.Denote), s.encodeJsonWith opts v ≠ Json.null
  | .scalar .unit, h, _ => by simp [Schema.canBeNull] at h
  | .scalar .bool, _, _ => by simp [Schema.encodeJsonWith, Scalar.encodeJson]
  | .scalar .nat, _, _ => by simp [Schema.encodeJsonWith, Scalar.encodeJson]
  | .scalar .int, _, _ => by simp [Schema.encodeJsonWith, Scalar.encodeJson]
  | .scalar .string, _, _ => by simp [Schema.encodeJsonWith, Scalar.encodeJson]
  | .scalar .bytes, _, _ => by simp [Schema.encodeJsonWith, Scalar.encodeJson]
  | .option _, h, _ => by simp [Schema.canBeNull] at h
  | .array _, _, _ => by simp [Schema.encodeJsonWith]
  | .dict _, _, _ => by simp [Schema.encodeJsonWith]
  | .record _, _, _ => by simp [Schema.encodeJsonWith]
  | .tagged vars, _, v => encodeTaggedWith_ne_null opts vars v
  | .dynamic _, h, _ => by simp [Schema.canBeNull] at h
  | .named _ _ body, h, v => encodeJsonWith_ne_null_of_not_canBeNull opts body h v

private theorem decodeRecordMapWith_encodeRecordMapWith (opts : JsonEncodingOptions) :
    ∀ (fs : Entries),
      (∀ (f : Schema), sizeOf f < sizeOf fs → f.WFFor opts = true → ∀ vf,
        f.decodeJsonWith opts (f.encodeJsonWith opts vf) = .ok vf) →
      ∀ (v : fs.RecordDenote) (m : Std.TreeMap.Raw String Json compare),
        fs.names.Pairwise (· ≠ ·) → fs.WFFor opts = true →
        (∀ k j, (fs.encodeRecordMapWith opts v).get? k = some j → m.get? k = some j) →
        fs.decodeRecordMapWith opts m = .ok v
  | .nil, _, (), _, _, _, _ => rfl
  | .cons name _ f r, hsub, (vf, vr), m, hd, hwf, hmap => by
    simp only [Entries.names, List.pairwise_cons] at hd
    simp only [Entries.WFFor, Bool.and_eq_true] at hwf
    have hget : m.get? name = some (f.encodeJsonWith opts vf) := by
      apply hmap
      simp only [Entries.encodeRecordMapWith, Std.TreeMap.Raw.get?_eq_getElem?]
      exact treeMap_get?_insert_self (encodeRecordMapWith_wf opts r vr) name _
    have hsub_r : ∀ k j, (r.encodeRecordMapWith opts vr).get? k = some j → m.get? k = some j := by
      intro k j hk
      have hkne : k ≠ name := by
        intro heq; subst heq
        rw [encodeRecordMapWith_get?_none opts r vr k (fun hm ↦ hd.1 k hm rfl)] at hk
        cases hk
      apply hmap
      simp only [Entries.encodeRecordMapWith, Std.TreeMap.Raw.get?_eq_getElem?]
      rw [treeMap_get?_insert_ne (encodeRecordMapWith_wf opts r vr) _ hkne.symm]
      simpa [Std.TreeMap.Raw.get?_eq_getElem?] using hk
    have hf := hsub f (by simp_wf; omega) hwf.1 vf
    have hr := decodeRecordMapWith_encodeRecordMapWith opts r
      (fun g hg ↦ hsub g (by simp_wf; omega)) vr m hd.2 hwf.2 hsub_r
    simp only [Entries.decodeRecordMapWith, hget, hf, hr, bind, Except.bind, pure, Except.pure]

private theorem encodeTaggedWith_adjacent_ok (opts : JsonEncodingOptions)
    (tf vf : String) (hts : opts.tagStyle = .adjacent tf vf) :
    ∀ (es : Entries),
      (∀ (p : Schema), sizeOf p < sizeOf es → p.WFFor opts = true → ∀ vp,
        p.decodeJsonWith opts (p.encodeJsonWith opts vp) = .ok vp) →
      es.names.Pairwise (· ≠ ·) → es.WFFor opts = true → ∀ (u : es.TaggedDenote),
        ∃ tag j, tag ∈ es.names ∧ es.encodeTaggedWith opts u = mkPairObj tf (Json.str tag) vf j ∧
          es.decodeTaggedWith opts tag j = .ok u
  | .nil, _, _, _, u => nomatch u
  | .cons vtag _ p r, hsub, hnd, hwf, .inl vp => by
    simp only [Entries.WFFor, Bool.and_eq_true] at hwf
    refine ⟨vtag, p.encodeJsonWith opts vp, List.mem_cons_self,
      by simp [Entries.encodeTaggedWith, hts], ?_⟩
    simp [Entries.decodeTaggedWith, hsub p (by simp_wf; omega) hwf.1 vp, Except.map]
  | .cons vtag _ _ r, hsub, hnd, hwf, .inr vr => by
    simp only [Entries.names, List.pairwise_cons] at hnd
    simp only [Entries.WFFor, Bool.and_eq_true] at hwf
    obtain ⟨tag, j, hmem, henc, hd⟩ := encodeTaggedWith_adjacent_ok opts tf vf hts r
      (fun g hg ↦ hsub g (by simp_wf; omega)) hnd.2 hwf.2 vr
    have hne : tag ≠ vtag := (hnd.1 tag hmem).symm
    exact ⟨tag, j, List.mem_cons_of_mem _ hmem, henc, by
      simp [Entries.decodeTaggedWith, beq_eq_false_iff_ne.mpr hne, hd, Except.map]⟩

private theorem encodeTaggedWith_external_ok (opts : JsonEncodingOptions)
    (hts : opts.tagStyle = .external) :
    ∀ (es : Entries),
      (∀ (p : Schema), sizeOf p < sizeOf es → p.WFFor opts = true → ∀ vp,
        p.decodeJsonWith opts (p.encodeJsonWith opts vp) = .ok vp) →
      es.names.Pairwise (· ≠ ·) → es.WFFor opts = true → ∀ (u : es.TaggedDenote),
        ∃ tag j, tag ∈ es.names ∧ es.encodeTaggedWith opts u = mkSingleObj tag j ∧
          es.decodeTaggedWith opts tag j = .ok u
  | .nil, _, _, _, u => nomatch u
  | .cons vtag _ p r, hsub, hnd, hwf, .inl vp => by
    simp only [Entries.WFFor, Bool.and_eq_true] at hwf
    refine ⟨vtag, p.encodeJsonWith opts vp, List.mem_cons_self,
      by simp [Entries.encodeTaggedWith, hts], ?_⟩
    simp [Entries.decodeTaggedWith, hsub p (by simp_wf; omega) hwf.1 vp, Except.map]
  | .cons vtag _ _ r, hsub, hnd, hwf, .inr vr => by
    simp only [Entries.names, List.pairwise_cons] at hnd
    simp only [Entries.WFFor, Bool.and_eq_true] at hwf
    obtain ⟨tag, j, hmem, henc, hd⟩ := encodeTaggedWith_external_ok opts hts r
      (fun g hg ↦ hsub g (by simp_wf; omega)) hnd.2 hwf.2 vr
    have hne : tag ≠ vtag := (hnd.1 tag hmem).symm
    exact ⟨tag, j, List.mem_cons_of_mem _ hmem, henc, by
      simp [Entries.decodeTaggedWith, beq_eq_false_iff_ne.mpr hne, hd, Except.map]⟩

private theorem internal_unwrap_decode_ok (opts : JsonEncodingOptions) (tf vtag : String) :
    ∀ (s : Schema),
      (∀ (g : Schema), sizeOf g < sizeOf s → g.WFFor opts = true → ∀ vg,
        g.decodeJsonWith opts (g.encodeJsonWith opts vg) = .ok vg) →
      s.internalTagVariantOK tf = true → s.WFFor opts = true →
      ∀ (vs : s.Denote),
        ∃ m : Std.TreeMap.Raw String Json compare,
          m.WF ∧ m.get? tf = none ∧
          s.encodeJsonWith opts vs = Json.obj m ∧
          s.decodeJsonWith opts (Json.obj (m.insert tf (Json.str vtag))) = .ok vs
  | .named _ _ b, hrec, ho, hw, vs =>
    internal_unwrap_decode_ok opts tf vtag b (fun g hg ↦ hrec g (by simp_wf; omega)) ho hw vs
  | .record fs, hrec, ho, hw, vs => by
    simp only [Schema.internalTagVariantOK, Schema.unwrapNamed, Bool.not_eq_true'] at ho
    have hnot := not_mem_of_contains_eq_false ho
    simp only [Schema.WFFor, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hfwf := encodeRecordMapWith_wf opts fs vs
    refine ⟨fs.encodeRecordMapWith opts vs, hfwf,
      encodeRecordMapWith_get?_none opts fs vs tf hnot, rfl, ?_⟩
    simp only [Schema.decodeJsonWith]
    exact decodeRecordMapWith_encodeRecordMapWith opts fs
      (fun f hf hf' vf ↦ hrec f (by simp_wf; omega) hf' vf) vs _ hw.1 hw.2 (fun k j hk ↦ by
        have hne : k ≠ tf := fun e ↦ by
          subst e; rw [encodeRecordMapWith_get?_none opts fs vs k hnot] at hk; cases hk
        simp only [Std.TreeMap.Raw.get?_eq_getElem?] at hk ⊢
        rw [treeMap_get?_insert_ne hfwf _ hne.symm]
        exact hk)
  | .scalar _, _, ho, _, _ | .option _, _, ho, _, _ | .array _, _, ho, _, _ | .dict _, _, ho, _, _
  | .tagged _, _, ho, _, _ | .dynamic _, _, ho, _, _ => by
    simp [Schema.internalTagVariantOK, Schema.unwrapNamed] at ho

private theorem encodeTaggedWith_internal_ok (opts : JsonEncodingOptions) (tf : String)
    (hts : opts.tagStyle = .internal tf) :
    ∀ (es : Entries),
      (∀ (g : Schema), sizeOf g < sizeOf es → g.WFFor opts = true → ∀ vg,
        g.decodeJsonWith opts (g.encodeJsonWith opts vg) = .ok vg) →
      es.names.Pairwise (· ≠ ·) → es.WFFor opts = true →
      es.allSchemas (Schema.internalTagVariantOK tf) = true → ∀ (u : es.TaggedDenote),
        ∃ (tag : String) (m : Std.TreeMap.Raw String Json compare),
          tag ∈ es.names ∧ m.WF ∧ m.get? tf = some (Json.str tag) ∧
          es.encodeTaggedWith opts u = Json.obj m ∧
          es.decodeTaggedWith opts tag (Json.obj m) = .ok u
  | .nil, _, _, _, _, u => nomatch u
  | .cons vtag _ p _, hrec, _, hwf, hall, .inl vp => by
    simp only [Entries.WFFor, Entries.allSchemas, Bool.and_eq_true] at hwf hall
    obtain ⟨m0, hm0wf, _, henc0, hdec0⟩ :=
      internal_unwrap_decode_ok opts tf vtag p
        (fun g hg ↦ hrec g (by simp_wf; omega)) hall.1 hwf.1 vp
    refine ⟨vtag, m0.insert tf (Json.str vtag), List.mem_cons_self,
      Std.TreeMap.Raw.WF.insert hm0wf,
      by simp [Std.TreeMap.Raw.get?_eq_getElem?, treeMap_get?_insert_self hm0wf],
      by simp [Entries.encodeTaggedWith, hts, henc0],
      by simp [Entries.decodeTaggedWith, hdec0, Except.map]⟩
  | .cons vtag _ _ r, hrec, hnd, hwf, hall, .inr vr => by
    simp only [Entries.names, List.pairwise_cons] at hnd
    simp only [Entries.WFFor, Entries.allSchemas, Bool.and_eq_true] at hwf hall
    obtain ⟨tag, m, hmem, hmwf, hmget, henc, hd⟩ :=
      encodeTaggedWith_internal_ok opts tf hts r
        (fun g hg ↦ hrec g (by simp_wf; omega)) hnd.2 hwf.2 hall.2 vr
    have hne : tag ≠ vtag := (hnd.1 tag hmem).symm
    exact ⟨tag, m, List.mem_cons_of_mem _ hmem, hmwf, hmget, henc, by
      simp [Entries.decodeTaggedWith, beq_eq_false_iff_ne.mpr hne, hd, Except.map]⟩

/-- Kernel-verified JSON round-trip for `encodeJsonWith` / `decodeJsonWith` under any
`opts`-well-formed schema (`Schema.WFFor opts = true`). -/
theorem Schema.decodeJsonWith_encodeJsonWith (opts : JsonEncodingOptions) :
    ∀ (s : Schema), s.WFFor opts = true → ∀ (v : s.Denote),
      s.decodeJsonWith opts (s.encodeJsonWith opts v) = .ok v
  | .scalar _, _, _ => by simp [Schema.encodeJsonWith, Schema.decodeJsonWith]
  | .option _, _, none => by simp [Schema.encodeJsonWith, Schema.decodeJsonWith]
  | .option inner, hwf, some v => by
    simp only [Schema.WFFor] at hwf
    by_cases hw : opts.optionStyle.wraps inner = true
    · have hget : (singleObjMap "some" (inner.encodeJsonWith opts v))["some"]? =
          some (inner.encodeJsonWith opts v) := by
        exact treeMap_get?_insert_self Std.TreeMap.Raw.WF.empty "some" _
      simp [Schema.encodeJsonWith, Schema.decodeJsonWith, mkSingleObj, hw,
        Std.TreeMap.Raw.get?_eq_getElem?, hget,
        Schema.decodeJsonWith_encodeJsonWith opts inner hwf v, Except.map]
    · have hwf' : opts.optionStyle.wraps inner = false := Bool.eq_false_iff.mpr hw
      have hnb : inner.canBeNull = false := by
        cases hopt : opts.optionStyle with
        | nullable => simpa [OptionStyle.wraps, hopt] using hwf'
        | wrapped => simp [OptionStyle.wraps, hopt] at hwf'
      have hne := encodeJsonWith_ne_null_of_not_canBeNull opts inner hnb v
      simp only [Schema.encodeJsonWith, hwf', Bool.false_eq_true, ↓reduceIte]
      cases hj : inner.encodeJsonWith opts v with
      | null => exact absurd hj hne
      | bool _ | num _ | str _ | arr _ | obj _ =>
        simp only [Schema.decodeJsonWith, hwf', Bool.false_eq_true, ↓reduceIte]
        rw [← hj, Schema.decodeJsonWith_encodeJsonWith opts inner hwf v]; rfl
  | .array elem, hwf, xs => by
    simp only [Schema.WFFor] at hwf
    simp only [Schema.encodeJsonWith, Schema.decodeJsonWith]
    exact except_array_mapM_map_ok (elem.encodeJsonWith opts) (elem.decodeJsonWith opts)
      fun x _ ↦ Schema.decodeJsonWith_encodeJsonWith opts elem hwf x
  | .dict val, hwf, mp => by
    simp only [Schema.WFFor] at hwf
    simp only [Schema.encodeJsonWith, Schema.decodeJsonWith, JsonMap.ofTreeMap_toTreeMap]
    exact JsonMap.mapM_map_ok (val.encodeJsonWith opts) (val.decodeJsonWith opts) mp
      fun x ↦ Schema.decodeJsonWith_encodeJsonWith opts val hwf x
  | .record fields, hwf, v => by
    simp only [Schema.WFFor, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [Schema.encodeJsonWith, Schema.decodeJsonWith]
    exact decodeRecordMapWith_encodeRecordMapWith opts fields
      (fun f _ hfwf vf ↦ Schema.decodeJsonWith_encodeJsonWith opts f hfwf vf)
      v (fields.encodeRecordMapWith opts v) hwf.1 hwf.2 (fun _ _ h ↦ h)
  | .tagged vars, hwf, v => by
    simp only [Schema.WFFor, Bool.and_eq_true, decide_eq_true_eq] at hwf
    rcases hwf with ⟨⟨htagOK, hnd⟩, hvs⟩
    cases hts : opts.tagStyle with
    | adjacent tf vf =>
      simp only [hts, decide_eq_true_eq] at htagOK
      obtain ⟨tag, j, _, henc, hd⟩ := encodeTaggedWith_adjacent_ok opts tf vf hts vars
        (fun p _ hpwf vp ↦ Schema.decodeJsonWith_encodeJsonWith opts p hpwf vp) hnd hvs v
      have hm1 : (pairObjMap tf (Json.str tag) vf j)[tf]? = some (Json.str tag) :=
        treeMap_get?_insert_self (Std.TreeMap.Raw.WF.insert Std.TreeMap.Raw.WF.empty) tf _
      have hm2 : (pairObjMap tf (Json.str tag) vf j)[vf]? = some j := by
        simp only [pairObjMap]
        rw [treeMap_get?_insert_ne (Std.TreeMap.Raw.WF.insert Std.TreeMap.Raw.WF.empty) _ htagOK]
        exact treeMap_get?_insert_self Std.TreeMap.Raw.WF.empty vf _
      simp [Schema.encodeJsonWith, Schema.decodeJsonWith, hts, henc, mkPairObj,
        Std.TreeMap.Raw.get?_eq_getElem?, hm1, hm2, hd]
    | external =>
      obtain ⟨tag, j, _, henc, hd⟩ := encodeTaggedWith_external_ok opts hts vars
        (fun p _ hpwf vp ↦ Schema.decodeJsonWith_encodeJsonWith opts p hpwf vp) hnd hvs v
      have hlist : (singleObjMap tag j).toList = [(tag, j)] := by
        simp only [singleObjMap, Std.TreeMap.Raw.toList, Std.DTreeMap.Raw.Const.toList,
          Std.DTreeMap.Internal.Impl.Const.toList]
        rfl
      simp [Schema.encodeJsonWith, Schema.decodeJsonWith, hts, henc, mkSingleObj, hlist, hd]
    | internal tf =>
      simp only [hts] at htagOK
      obtain ⟨tag, m, _, _, hmget, henc, hd⟩ := encodeTaggedWith_internal_ok opts tf hts vars
        (fun p _ hpwf vp ↦ Schema.decodeJsonWith_encodeJsonWith opts p hpwf vp)
        hnd hvs htagOK v
      simp only [Std.TreeMap.Raw.get?_eq_getElem?] at hmget
      simp [Schema.encodeJsonWith, Schema.decodeJsonWith, hts, henc,
        Std.TreeMap.Raw.get?_eq_getElem?, hmget, hd]
  | .dynamic _, _, v => by
    simp only [Schema.encodeJsonWith, Schema.decodeJsonWith]
    exact JsonVal.ofJson_toJson v
  | .named _ _ body, hwf, v => by
    simp only [Schema.WFFor] at hwf
    exact Schema.decodeJsonWith_encodeJsonWith opts body hwf v
termination_by s _ _ => sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Kernel-verified JSON round-trip for `[LawfulHasSchema α]` under any `opts`-well-formed
schema. -/
theorem LawfulHasSchema.decodeJsonWith_encodeJsonWith {α : Type} [inst : HasSchema α]
    [law : LawfulHasSchema α] (opts : JsonEncodingOptions) (hwf : inst.schema.WFFor opts = true)
    (x : α) :
    HasSchema.decodeJsonWith opts (HasSchema.encodeJsonWith opts x) = .ok x := by
  simp [HasSchema.decodeJsonWith, HasSchema.encodeJsonWith,
    Schema.decodeJsonWith_encodeJsonWith opts inst.schema hwf, law.ofWire_toWire,
    bind, Except.bind]

end PolyFunServer.Schema
