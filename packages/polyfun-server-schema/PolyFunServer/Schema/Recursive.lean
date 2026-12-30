module

public import PolyFunServer.Schema.Scalar
public import PolyFunServer.Schema.UrlCodec
public import PolyFunServer.Schema.Map

/-!
# Recursive JSON AST (`JsonVal`) and recursive schema descriptors (`RecSchema`)

* `JsonValRaw`: nested inductive JSON AST with `Repr` and `DecidableEq`.
* `JsonVal`: canonical subtype `{ v : JsonValRaw // v.isCanonical = true }` with strictly sorted
  keys, smart constructors, `toJson`/`ofJson`, and kernel-verified `JsonVal.ofJson_toJson`.
* `RecSchema`: closed recursive schema descriptor supporting `$defs` and `$ref`.
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

/-- Plain recursive JSON AST using integer numbers and association-list objects. -/
inductive JsonValRaw : Type where
  /-- JSON `null`. -/
  | null
  /-- JSON boolean. -/
  | bool (b : Bool)
  /-- JSON exact integer (`JsonNumber` with `exponent = 0`). -/
  | int (n : Int)
  /-- JSON string. -/
  | str (s : String)
  /-- JSON array. -/
  | arr (items : List JsonValRaw)
  /-- JSON object entries. -/
  | obj (fields : List (String × JsonValRaw))
  deriving Repr

/-- Transport decidable equality along an injective unary constructor. -/
abbrev decCongr {α β : Type} (f : α → β) {a b : α} (hinj : f a = f b ↔ a = b)
    (d : Decidable (a = b)) : Decidable (f a = f b) :=
  @decidable_of_iff _ _ hinj.symm d

/-- Transport decidable equality along an injective binary constructor. -/
abbrev decCongr₂ {α₁ α₂ β : Type} (f : α₁ → α₂ → β) {a₁ b₁ : α₁} {a₂ b₂ : α₂}
    (hinj : f a₁ a₂ = f b₁ b₂ ↔ a₁ = b₁ ∧ a₂ = b₂)
    (d₁ : Decidable (a₁ = b₁)) (d₂ : Decidable (a₂ = b₂)) : Decidable (f a₁ a₂ = f b₁ b₂) :=
  @decidable_of_iff _ _ hinj.symm (@instDecidableAnd _ _ d₁ d₂)

mutual
  /-- Computable decidable equality for `JsonValRaw`. -/
  def JsonValRaw.decEq (a b : JsonValRaw) : Decidable (a = b) := by
    cases a <;> cases b <;> first
      | exact .isTrue rfl
      | exact decCongr JsonValRaw.bool (by simp) (_root_.decEq _ _)
      | exact decCongr JsonValRaw.int (by simp) (_root_.decEq _ _)
      | exact decCongr JsonValRaw.str (by simp) (_root_.decEq _ _)
      | exact decCongr JsonValRaw.arr (by simp) (JsonValRaw.decEqList _ _)
      | exact decCongr JsonValRaw.obj (by simp) (JsonValRaw.decEqEntries _ _)
      | exact .isFalse nofun

  /-- Computable decidable equality for `List JsonValRaw`. -/
  def JsonValRaw.decEqList : (a b : List JsonValRaw) → Decidable (a = b)
    | [], [] => .isTrue rfl
    | x :: xs, y :: ys =>
      decCongr₂ List.cons (by simp) (JsonValRaw.decEq x y) (JsonValRaw.decEqList xs ys)
    | [], _ :: _ | _ :: _, [] => .isFalse nofun

  /-- Computable decidable equality for `List (String × JsonValRaw)`. -/
  def JsonValRaw.decEqEntries : (a b : List (String × JsonValRaw)) → Decidable (a = b)
    | [], [] => .isTrue rfl
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      decCongr₂ List.cons (by simp)
        (decCongr₂ Prod.mk (by simp) (_root_.decEq k₁ k₂) (JsonValRaw.decEq v₁ v₂))
        (JsonValRaw.decEqEntries xs ys)
    | [], _ :: _ | _ :: _, [] => .isFalse nofun
end

instance : DecidableEq JsonValRaw := JsonValRaw.decEq
instance : Inhabited JsonValRaw := ⟨.null⟩

namespace JsonValRaw

mutual
  /-- Check that every `.obj` node in `v` has strictly `compare`-sorted keys. -/
  def isCanonical : JsonValRaw → Bool
    | .null | .bool _ | .int _ | .str _ => true
    | .arr items => isCanonicalList items
    | .obj fields => JsonMap.isStrictSorted fields && isCanonicalEntries fields
  /-- Check canonicality across a list of JSON values. -/
  def isCanonicalList : List JsonValRaw → Bool
    | [] => true | x :: xs => x.isCanonical && isCanonicalList xs
  /-- Check canonicality across a list of JSON object entries. -/
  def isCanonicalEntries : List (String × JsonValRaw) → Bool
    | [] => true | (_, v) :: rest => v.isCanonical && isCanonicalEntries rest
end

mutual
  /-- Convert a `JsonValRaw` into `Lean.Json`. -/
  def toJson : JsonValRaw → Json
    | .null => .null
    | .bool b => .bool b
    | .int n => .num { mantissa := n, exponent := 0 }
    | .str s => .str s
    | .arr items => .arr (toJsonList items).toArray
    | .obj fields => .obj (Std.TreeMap.Raw.ofList (toJsonEntries fields) compare)
  /-- Convert a list of `JsonValRaw`s to `List Json`. -/
  def toJsonList : List JsonValRaw → List Json
    | [] => [] | x :: xs => x.toJson :: toJsonList xs
  /-- Convert a list of `(String, JsonValRaw)` pairs to `List (String × Json)`. -/
  def toJsonEntries : List (String × JsonValRaw) → List (String × Json)
    | [] => [] | (k, v) :: rest => (k, v.toJson) :: toJsonEntries rest
end

private theorem sizeOf_snd_lt_of_mem_foldr_pairs {α β : Type} [SizeOf α] [SizeOf β]
    (t : Std.DTreeMap.Internal.Impl α (fun _ ↦ β)) (acc : List (α × β)) {p : α × β}
    (h : p ∈ t.foldr (fun k v l ↦ (k, v) :: l) acc) : p ∈ acc ∨ sizeOf p.2 < sizeOf t := by
  induction t generalizing acc with
  | leaf => exact .inl h
  | inner _ _ _ _ _ ihl ihr =>
    simp only [Std.DTreeMap.Internal.Impl.foldr] at h
    rcases ihl _ h with hmid | hl
    · rcases List.mem_cons.mp hmid with rfl | hr'
      · exact .inr (by simp_wf; omega)
      · exact (ihr acc hr').imp id fun hr ↦ by simp_wf; omega
    · exact .inr (by simp_wf; omega)

/-- Value `sizeOf` is strictly bounded by the enclosing `Std.TreeMap.Raw`'s `sizeOf`. -/
theorem sizeOf_snd_lt_of_mem_treeMap_toList (m : Std.TreeMap.Raw String Json compare)
    {p : String × Json} (h : p ∈ m.toList) : sizeOf p.2 < sizeOf m := by
  have hlt := (sizeOf_snd_lt_of_mem_foldr_pairs (β := Json) m.inner.inner []
    (by simpa [Std.TreeMap.Raw.toList, Std.DTreeMap.Raw.Const.toList,
      Std.DTreeMap.Internal.Impl.Const.toList] using h)).resolve_left (by simp)
  rcases m with ⟨⟨impl⟩⟩; dsimp only at hlt
  have h1 : sizeOf (⟨⟨impl⟩⟩ : Std.TreeMap.Raw String Json compare) = 1 + (1 + sizeOf impl) := by
    simp only [sizeOf, Std.TreeMap.Raw._sizeOf_1, Std.DTreeMap.Raw._sizeOf_1]
  omega

/-- Map `f` over an attached list while preserving order. -/
def mapListM {α β ε : Type} (xs : List α)
    (f : (x : α) → x ∈ xs → Except ε β) : Except ε (List β) :=
  xs.attach.mapM fun ⟨x, hx⟩ ↦ f x hx

/-- `mapListM` reduces to `List.mapM` when membership proofs are ignored. -/
theorem mapListM_eq_mapM {α β ε : Type} (xs : List α) (f : α → Except ε β) :
    mapListM xs (fun x _ ↦ f x) = xs.mapM f := by
  unfold mapListM; induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.attach_cons, List.mapM_cons, List.mapM_map] at ih ⊢
    cases f x with
    | error _ => rfl | ok _ => simp only [bind, Except.bind, pure, Except.pure]; rw [← ih]; rfl

/-- Element `sizeOf` is strictly bounded by the enclosing `Json.arr`'s `sizeOf`. -/
theorem sizeOf_lt_of_mem_arr {xs : Array Json} {j : Json} (h : j ∈ xs.toList) :
    sizeOf j < sizeOf (Json.arr xs) := by
  have := Array.sizeOf_lt_of_mem (Array.mem_def.mpr h); simp_wf; omega

/-- Parse a `Lean.Json` value into a `JsonValRaw`, rejecting non-integer numbers. -/
def ofJson : Json → Except DecodeError JsonValRaw
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .num n =>
    if n.exponent == 0 then .ok (.int n.mantissa) else .error (.parseError "int" n.toString)
  | .str s => .ok (.str s)
  | .arr xs => (mapListM xs.toList fun j hj ↦
      have : sizeOf j < sizeOf (Json.arr xs) := sizeOf_lt_of_mem_arr hj
      ofJson j).map .arr
  | .obj m => (mapListM m.toList fun p hp ↦
      have : sizeOf p.2 < sizeOf (Json.obj m) :=
        Nat.lt_trans (sizeOf_snd_lt_of_mem_treeMap_toList m hp) (by simp_wf)
      (ofJson p.2).map (p.1, ·)).map fun es ↦ .obj (JsonMap.ofList es).toList
termination_by j => sizeOf j
decreasing_by all_goals exact this

end JsonValRaw

/-- Canonical recursive JSON value whose object keys are strictly sorted by `compare`. -/
abbrev JsonVal : Type := { v : JsonValRaw // v.isCanonical = true }

namespace JsonVal

/-- Canonical JSON `null`. -/
def null : JsonVal := ⟨.null, rfl⟩
instance : Inhabited JsonVal := ⟨JsonVal.null⟩
/-- Canonical JSON boolean. -/
def bool (b : Bool) : JsonVal := ⟨.bool b, rfl⟩
/-- Canonical JSON integer. -/
def int (n : Int) : JsonVal := ⟨.int n, rfl⟩
/-- Canonical JSON string. -/
def str (s : String) : JsonVal := ⟨.str s, rfl⟩

/-- Canonicality is preserved across lists of canonical `JsonVal`s. -/
theorem isCanonicalList_map_val (xs : List JsonVal) :
    JsonValRaw.isCanonicalList (xs.map Subtype.val) = true := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, JsonValRaw.isCanonicalList, x.property, Bool.true_and, ih]

/-- Canonicality is preserved across object entry lists of canonical `JsonVal`s. -/
theorem isCanonicalEntries_map_val (xs : List (String × JsonVal)) :
    JsonValRaw.isCanonicalEntries (xs.map fun p ↦ (p.1, p.2.val)) = true := by
  induction xs with
  | nil => rfl
  | cons p _ ih => simp [JsonValRaw.isCanonicalEntries, p.2.property, ih]

/-- Canonical JSON array. -/
def arr (items : List JsonVal) : JsonVal :=
  ⟨.arr (items.map Subtype.val), isCanonicalList_map_val items⟩

/-- Canonical JSON object from a sorted `JsonMap JsonVal`. -/
def obj (fields : JsonMap JsonVal) : JsonVal :=
  ⟨.obj (fields.toList.map fun p ↦ (p.1, p.2.val)), by
    have hpw : (fields.toList.map fun p ↦ (p.1, p.2.val)).Pairwise
        (fun a b ↦ compare a.1 b.1 = .lt) :=
      List.pairwise_map.mpr Std.ExtTreeMap.ordered_keys_toList
    simp [JsonValRaw.isCanonical, (JsonMap.isStrictSorted_eq_true_iff _).mpr hpw,
      isCanonicalEntries_map_val]⟩

/-- Canonical JSON object from an unsorted association list (later duplicate keys win). -/
def objOfList (fields : List (String × JsonVal)) : JsonVal := obj (JsonMap.ofList fields)
/-- Encode a canonical `JsonVal` to `Lean.Json`. -/
def toJson (v : JsonVal) : Json := v.val.toJson
/-- Parse a `Lean.Json` value into a canonical `JsonVal` (rejecting non-integer numbers). -/
def ofJson (j : Json) : Except DecodeError JsonVal := do
  let raw ← JsonValRaw.ofJson j
  if h : raw.isCanonical = true then pure ⟨raw, h⟩
  else .error (.parseError "json" "decoded JsonVal is not canonical")

private theorem isCanonical_of_mem_list {xs : List JsonValRaw} {x : JsonValRaw}
    (hc : JsonValRaw.isCanonicalList xs = true) (hm : x ∈ xs) : x.isCanonical = true := by
  induction xs with
  | nil => cases hm
  | cons _ _ ih =>
    simp only [JsonValRaw.isCanonicalList, Bool.and_eq_true] at hc
    exact (List.mem_cons.mp hm).elim (· ▸ hc.1) (ih hc.2)

private theorem isCanonical_of_mem_entries {xs : List (String × JsonValRaw)}
    {p : String × JsonValRaw} (hc : JsonValRaw.isCanonicalEntries xs = true) (hm : p ∈ xs) :
    p.2.isCanonical = true := by
  induction xs with
  | nil => cases hm
  | cons _ _ ih =>
    simp only [JsonValRaw.isCanonicalEntries, Bool.and_eq_true] at hc
    exact (List.mem_cons.mp hm).elim (· ▸ hc.1) (ih hc.2)

private theorem toJsonEntries_eq_map : ∀ (fs : List (String × JsonValRaw)),
    JsonValRaw.toJsonEntries fs = fs.map fun p ↦ (p.1, p.2.toJson)
  | [] => rfl | (_, _) :: rest => by simp [JsonValRaw.toJsonEntries, toJsonEntries_eq_map rest]

private theorem mapM_ofJson_toJsonList (xs : List JsonValRaw)
    (hall : ∀ x ∈ xs, JsonValRaw.ofJson x.toJson = .ok x) :
    (JsonValRaw.toJsonList xs).mapM JsonValRaw.ofJson = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp [JsonValRaw.toJsonList, List.mapM_cons, hall x List.mem_cons_self,
      ih (fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)), bind, Except.bind, pure, Except.pure]

private theorem mapM_ofJson_toJsonEntries (fs : List (String × JsonValRaw))
    (hall : ∀ p ∈ fs, JsonValRaw.ofJson p.2.toJson = .ok p.2) :
    (fs.map fun p ↦ (p.1, p.2.toJson)).mapM (fun p ↦ (JsonValRaw.ofJson p.2).map (p.1, ·)) =
      .ok fs := by
  induction fs with
  | nil => rfl
  | cons p _ ih =>
    rw [List.map_cons, List.mapM_cons, ih fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)]
    simp [hall p List.mem_cons_self, Except.map, bind, Except.bind, pure, Except.pure]

private theorem ofJson_toJson_obj (fields : List (String × JsonValRaw))
    (hs : fields.Pairwise (fun a b ↦ compare a.1 b.1 = .lt))
    (ih : ∀ p ∈ fields, JsonValRaw.ofJson p.2.toJson = .ok p.2) :
    JsonValRaw.ofJson (.obj (Std.TreeMap.Raw.ofList (JsonValRaw.toJsonEntries fields) compare)) =
      .ok (.obj fields) := by
  let mapped := fields.map fun p ↦ (p.1, p.2.toJson)
  let tree : Std.TreeMap.Raw String Json compare := Std.TreeMap.Raw.ofList mapped compare
  have hwf : tree.WF := Std.TreeMap.Raw.WF.ofList
  have hsm : mapped.Pairwise (fun a b ↦ compare a.1 b.1 = .lt) := List.pairwise_map.mpr hs
  have hnd : mapped.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq) :=
    hsm.imp fun h e ↦ by simp [e] at h
  have htreeEq : tree.toList = mapped :=
    JsonMap.eq_of_pairwise_lt_mem (Std.TreeMap.Raw.ordered_keys_toList hwf) hsm fun ⟨k, v⟩ ↦ by
      rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf]
      refine ⟨fun hg ↦ ?_, fun hm ↦ Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare)
        (k := k) (k' := k) (Std.ReflCmp.compare_self (a := k)) hnd hm⟩
      by_cases hc : (mapped.map Prod.fst).contains k = true
      · obtain ⟨⟨k', v'⟩, hm, hk⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
        cases hk
        have h' := Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) (k := k') (k' := k')
          (Std.ReflCmp.compare_self (a := k')) hnd hm
        rw [h'] at hg; cases hg; exact hm
      · rw [Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (Bool.eq_false_iff.mpr hc)] at hg
        cases hg
  rw [JsonValRaw.ofJson.eq_def, toJsonEntries_eq_map]
  simp only [JsonValRaw.mapListM_eq_mapM]
  exact (show (Except.map (fun es ↦ JsonValRaw.obj (JsonMap.ofList es).toList)
    (tree.toList.mapM fun p ↦ (JsonValRaw.ofJson p.2).map (p.1, ·))) = .ok (.obj fields) by
      rw [htreeEq, mapM_ofJson_toJsonEntries fields ih]
      simp [Except.map, JsonMap.toList_ofList_of_pairwise hs])

/-- Kernel-verified JSON round-trip for every canonical `JsonValRaw`. -/
theorem ofJson_toJson_raw :
    ∀ (v : JsonValRaw), v.isCanonical = true → JsonValRaw.ofJson v.toJson = .ok v
  | .null, _ | .bool _, _ | .int _, _ | .str _, _ => by simp [JsonValRaw.toJson, JsonValRaw.ofJson]
  | .arr items, hcan => by
    have hl := mapM_ofJson_toJsonList items fun x hx ↦
      ofJson_toJson_raw x (isCanonical_of_mem_list hcan hx)
    simp [JsonValRaw.toJson, JsonValRaw.ofJson, JsonValRaw.mapListM_eq_mapM, hl, Except.map]
  | .obj fields, hcan => by
    simp only [JsonValRaw.isCanonical, Bool.and_eq_true] at hcan
    exact ofJson_toJson_obj fields ((JsonMap.isStrictSorted_eq_true_iff fields).mp hcan.1)
      fun p hp ↦ ofJson_toJson_raw p.2 (isCanonical_of_mem_entries hcan.2 hp)
termination_by v _ => sizeOf v
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · have := List.sizeOf_lt_of_mem hp; cases p; simp_wf; simp only [Prod.mk.sizeOf_spec] at this
    omega

/-- Kernel-verified JSON round-trip for every canonical `JsonVal`. -/
@[simp] theorem ofJson_toJson (v : JsonVal) : ofJson v.toJson = .ok v := by
  simp [ofJson, toJson, ofJson_toJson_raw v.val v.property, v.property,
    bind, Except.bind, pure, Except.pure]

end JsonVal

/-- Closed descriptor for recursive JSON wire shapes, exportable with `$defs` and `$ref`. -/
inductive RecSchema : Type where
  /-- Unconstrained dynamic JSON value (`true`). -/
  | any
  /-- Atomic scalar schema with optional JSON Schema constraints. -/
  | scalar (s : Scalar) (constraints : ScalarConstraints := {})
  /-- Optional value. -/
  | option (inner : RecSchema)
  /-- Variable-length array. -/
  | array (elem : RecSchema)
  /-- String-keyed dictionary (`additionalProperties`). -/
  | dict (val : RecSchema)
  /-- Named-field object (`properties`, `required`). -/
  | record (fields : List (String × RecSchema))
  /-- Tagged union (`oneOf` with `tag` and `value`). -/
  | tagged (variants : List (String × RecSchema))
  /-- Named reference (`$ref: "#/$defs/<name>"`). -/
  | ref (name : String)
  /-- Root definition referencing a table of named recursive definitions (`$defs`). -/
  | recDef (root : String) (defs : List (String × RecSchema))
  deriving Repr

mutual
  /-- Check well-formedness of a `RecSchema` under an in-scope `$defs` name list. -/
  def RecSchema.WFWith (scope : List String) : RecSchema → Bool
    | .any | .scalar _ _ => true
    | .option inner => inner.WFWith scope
    | .array elem => elem.WFWith scope
    | .dict val => val.WFWith scope
    | .record fs | .tagged fs =>
      decide ((fs.map Prod.fst).Pairwise (· ≠ ·)) && RecSchema.WFEntries scope fs
    | .ref name => scope.contains name
    | .recDef root defs =>
      let scope' := defs.map Prod.fst ++ scope
      decide ((defs.map Prod.fst).Pairwise (· ≠ ·)) &&
        scope'.contains root && RecSchema.WFEntries scope' defs
  /-- Check `RecSchema.WFWith` across a list of named entries. -/
  def RecSchema.WFEntries (scope : List String) : List (String × RecSchema) → Bool
    | [] => true | (_, s) :: rest => s.WFWith scope && RecSchema.WFEntries scope rest
end

/-- Closed well-formedness check for a top-level `RecSchema`. -/
def RecSchema.WF (r : RecSchema) : Bool := r.WFWith []

/-- Returns `true` when `r` may represent a nullable JSON value. -/
def RecSchema.canBeNull : RecSchema → Bool
  | .any | .scalar .unit _ | .option _ | .ref _ | .recDef _ _ => true | _ => false

mutual
  /-- Computable decidable equality for `RecSchema`. -/
  def RecSchema.decEq (a b : RecSchema) : Decidable (a = b) := by
    cases a <;> cases b <;> first
      | exact .isTrue rfl
      | exact decCongr₂ (@RecSchema.scalar) (by simp) (_root_.decEq _ _) (_root_.decEq _ _)
      | exact decCongr RecSchema.option (by simp) (RecSchema.decEq _ _)
      | exact decCongr RecSchema.array (by simp) (RecSchema.decEq _ _)
      | exact decCongr RecSchema.dict (by simp) (RecSchema.decEq _ _)
      | exact decCongr RecSchema.record (by simp) (RecSchema.decEqEntries _ _)
      | exact decCongr RecSchema.tagged (by simp) (RecSchema.decEqEntries _ _)
      | exact decCongr RecSchema.ref (by simp) (_root_.decEq _ _)
      | exact decCongr₂ RecSchema.recDef (by simp) (_root_.decEq _ _) (RecSchema.decEqEntries _ _)
      | exact .isFalse nofun

  /-- Computable decidable equality for `List (String × RecSchema)`. -/
  def RecSchema.decEqEntries : (a b : List (String × RecSchema)) → Decidable (a = b)
    | [], [] => .isTrue rfl
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      decCongr₂ List.cons (by simp)
        (decCongr₂ Prod.mk (by simp) (_root_.decEq k₁ k₂) (RecSchema.decEq v₁ v₂))
        (RecSchema.decEqEntries xs ys)
    | [], _ :: _ | _ :: _, [] => .isFalse nofun
end

instance : DecidableEq RecSchema := RecSchema.decEq

end PolyFunServer.Schema
