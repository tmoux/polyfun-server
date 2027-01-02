module

public import Lean.Data.Json
public import PolyFunServer.Schema.Scalar
public import PolyFunServer.Schema.DecodeError
public import PolyFunServer.Schema.Map

/-!
# Recursive wire AST (`WireVal`) and recursive schema descriptors (`RecursiveSchema`)

* `WireVal.Raw`: nested inductive JSON-shaped AST with `Repr` and `DecidableEq`.
* `WireVal`: canonical subtype `{ v : WireVal.Raw // v.isCanonical = true }` with strictly sorted
  keys, smart constructors, `toJson`/`ofJson`, and kernel-verified `WireVal.ofJson_toJson`.
* `RecursiveSchema`: closed recursive schema descriptor supporting `$defs` and `$ref`.
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

/-- Plain recursive wire AST using integer numbers and association-list objects. -/
inductive WireVal.Raw : Type where
  /-- JSON `null`. -/
  | null
  /-- JSON boolean. -/
  | bool (b : Bool)
  /-- JSON exact integer (`JsonNumber` with `exponent = 0`). -/
  | int (n : Int)
  /-- JSON string. -/
  | str (s : String)
  /-- JSON array. -/
  | arr (items : List WireVal.Raw)
  /-- JSON object entries. -/
  | obj (fields : List (String × WireVal.Raw))
  deriving Repr

namespace RecursiveInternal

/-- Transport decidable equality along an injective unary constructor. -/
abbrev decCongr {α β : Type} (f : α → β) {a b : α} (hinj : f a = f b ↔ a = b)
    (d : Decidable (a = b)) : Decidable (f a = f b) :=
  @decidable_of_iff _ _ hinj.symm d

/-- Transport decidable equality along an injective binary constructor. -/
abbrev decCongr₂ {α₁ α₂ β : Type} (f : α₁ → α₂ → β) {a₁ b₁ : α₁} {a₂ b₂ : α₂}
    (hinj : f a₁ a₂ = f b₁ b₂ ↔ a₁ = b₁ ∧ a₂ = b₂)
    (d₁ : Decidable (a₁ = b₁)) (d₂ : Decidable (a₂ = b₂)) : Decidable (f a₁ a₂ = f b₁ b₂) :=
  @decidable_of_iff _ _ hinj.symm (@instDecidableAnd _ _ d₁ d₂)

/-- Map `f` over an attached list while preserving order. -/
def mapListM {α β ε : Type} (xs : List α)
    (f : (x : α) → x ∈ xs → Except ε β) : Except ε (List β) :=
  xs.attach.mapM fun ⟨x, hx⟩ ↦ f x hx

end RecursiveInternal

mutual
  /-- Computable decidable equality for `WireVal.Raw`. -/
  def WireVal.Raw.decEq (a b : WireVal.Raw) : Decidable (a = b) := by
    cases a <;> cases b <;> first
      | exact .isTrue rfl
      | exact RecursiveInternal.decCongr WireVal.Raw.bool (by simp) (_root_.decEq _ _)
      | exact RecursiveInternal.decCongr WireVal.Raw.int (by simp) (_root_.decEq _ _)
      | exact RecursiveInternal.decCongr WireVal.Raw.str (by simp) (_root_.decEq _ _)
      | exact RecursiveInternal.decCongr WireVal.Raw.arr (by simp) (WireVal.Raw.decEqList _ _)
      | exact RecursiveInternal.decCongr WireVal.Raw.obj (by simp) (WireVal.Raw.decEqEntries _ _)
      | exact .isFalse nofun

  /-- Computable decidable equality for `List WireVal.Raw`. -/
  def WireVal.Raw.decEqList : (a b : List WireVal.Raw) → Decidable (a = b)
    | [], [] => .isTrue rfl
    | x :: xs, y :: ys =>
      RecursiveInternal.decCongr₂ List.cons (by simp)
        (WireVal.Raw.decEq x y) (WireVal.Raw.decEqList xs ys)
    | [], _ :: _ | _ :: _, [] => .isFalse nofun

  /-- Computable decidable equality for `List (String × WireVal.Raw)`. -/
  def WireVal.Raw.decEqEntries : (a b : List (String × WireVal.Raw)) → Decidable (a = b)
    | [], [] => .isTrue rfl
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      RecursiveInternal.decCongr₂ List.cons (by simp)
        (RecursiveInternal.decCongr₂ Prod.mk (by simp) (_root_.decEq k₁ k₂)
          (WireVal.Raw.decEq v₁ v₂))
        (WireVal.Raw.decEqEntries xs ys)
    | [], _ :: _ | _ :: _, [] => .isFalse nofun
end

instance : DecidableEq WireVal.Raw := WireVal.Raw.decEq
instance : Inhabited WireVal.Raw := ⟨.null⟩

namespace WireVal.Raw

mutual
  /-- Check that every `.obj` node in `v` has strictly `compare`-sorted keys. -/
  def isCanonical : WireVal.Raw → Bool
    | .null | .bool _ | .int _ | .str _ => true
    | .arr items => isCanonicalList items
    | .obj fields => StringMap.isStrictlySorted fields && isCanonicalEntries fields
  /-- Check canonicality across a list of wire values. -/
  def isCanonicalList : List WireVal.Raw → Bool
    | [] => true | x :: xs => x.isCanonical && isCanonicalList xs
  /-- Check canonicality across a list of wire object entries. -/
  def isCanonicalEntries : List (String × WireVal.Raw) → Bool
    | [] => true | (_, v) :: rest => v.isCanonical && isCanonicalEntries rest
end

mutual
  /-- Convert a `WireVal.Raw` into `Lean.Json`. -/
  def toJson : WireVal.Raw → Json
    | .null => .null
    | .bool b => .bool b
    | .int n => .num { mantissa := n, exponent := 0 }
    | .str s => .str s
    | .arr items => .arr (toJsonList items).toArray
    | .obj fields => .obj (Std.TreeMap.Raw.ofList (toJsonEntries fields) compare)
  /-- Convert a list of `WireVal.Raw`s to `List Json`. -/
  def toJsonList : List WireVal.Raw → List Json
    | [] => [] | x :: xs => x.toJson :: toJsonList xs
  /-- Convert a list of `(String, WireVal.Raw)` pairs to `List (String × Json)`. -/
  def toJsonEntries : List (String × WireVal.Raw) → List (String × Json)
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

/-- `mapListM` reduces to `List.mapM` when membership proofs are ignored. -/
private theorem mapListM_eq_mapM {α β ε : Type} (xs : List α) (f : α → Except ε β) :
    RecursiveInternal.mapListM xs (fun x _ ↦ f x) = xs.mapM f := by
  unfold RecursiveInternal.mapListM; induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.attach_cons, List.mapM_cons, List.mapM_map] at ih ⊢
    cases f x with
    | error _ => rfl | ok _ => simp only [bind, Except.bind, pure, Except.pure]; rw [← ih]; rfl

/-- Element `sizeOf` is strictly bounded by the enclosing `Json.arr`'s `sizeOf`. -/
theorem sizeOf_lt_of_mem_arr {xs : Array Json} {j : Json} (h : j ∈ xs.toList) :
    sizeOf j < sizeOf (Json.arr xs) := by
  have := Array.sizeOf_lt_of_mem (Array.mem_def.mpr h); simp_wf; omega

/-- Parse a `Lean.Json` value into a `WireVal.Raw`, rejecting non-integer numbers. -/
def ofJson : Json → Except DecodeError WireVal.Raw
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .num n =>
    if n.exponent == 0 then .ok (.int n.mantissa) else .error (.parse "int" n.toString)
  | .str s => .ok (.str s)
  | .arr xs => (RecursiveInternal.mapListM xs.toList fun j hj ↦
      have : sizeOf j < sizeOf (Json.arr xs) := sizeOf_lt_of_mem_arr hj
      ofJson j).map .arr
  | .obj m => (RecursiveInternal.mapListM m.toList fun p hp ↦
      have : sizeOf p.2 < sizeOf (Json.obj m) :=
        Nat.lt_trans (sizeOf_snd_lt_of_mem_treeMap_toList m hp) (by simp_wf)
      (ofJson p.2).map (p.1, ·)).map fun es ↦ .obj (StringMap.ofList es).toList
termination_by j => sizeOf j
decreasing_by all_goals exact this

private theorem toJsonEntries_eq_map : ∀ (fs : List (String × WireVal.Raw)),
    toJsonEntries fs = fs.map fun p ↦ (p.1, p.2.toJson)
  | [] => rfl | (_, _) :: rest => by simp [toJsonEntries, toJsonEntries_eq_map rest]

private theorem mapM_ofJson_toJsonList (xs : List WireVal.Raw)
    (hall : ∀ x ∈ xs, ofJson x.toJson = .ok x) :
    (toJsonList xs).mapM ofJson = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp [toJsonList, List.mapM_cons, hall x List.mem_cons_self,
      ih (fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)), bind, Except.bind, pure, Except.pure]

private theorem mapM_ofJson_toJsonEntries (fs : List (String × WireVal.Raw))
    (hall : ∀ p ∈ fs, ofJson p.2.toJson = .ok p.2) :
    (fs.map fun p ↦ (p.1, p.2.toJson)).mapM (fun p ↦ (ofJson p.2).map (p.1, ·)) =
      .ok fs := by
  induction fs with
  | nil => rfl
  | cons p _ ih =>
    rw [List.map_cons, List.mapM_cons, ih fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)]
    simp [hall p List.mem_cons_self, Except.map, bind, Except.bind, pure, Except.pure]

private theorem ofJson_toJson_obj (fields : List (String × WireVal.Raw))
    (hs : fields.Pairwise (fun a b ↦ compare a.1 b.1 = .lt))
    (ih : ∀ p ∈ fields, ofJson p.2.toJson = .ok p.2) :
    ofJson (.obj (Std.TreeMap.Raw.ofList (toJsonEntries fields) compare)) =
      .ok (.obj fields) := by
  let mapped := fields.map fun p ↦ (p.1, p.2.toJson)
  let tree : Std.TreeMap.Raw String Json compare := Std.TreeMap.Raw.ofList mapped compare
  have hwf : tree.WF := Std.TreeMap.Raw.WF.ofList
  have hsm : mapped.Pairwise (fun a b ↦ compare a.1 b.1 = .lt) := List.pairwise_map.mpr hs
  have hnd : mapped.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq) :=
    hsm.imp fun h e ↦ by simp [e] at h
  have htreeEq : tree.toList = mapped :=
    StringMap.eq_of_pairwise_lt_mem (Std.TreeMap.Raw.ordered_keys_toList hwf) hsm fun ⟨k, v⟩ ↦ by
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
  rw [ofJson.eq_def, toJsonEntries_eq_map]
  simp only [mapListM_eq_mapM]
  exact (show (Except.map (fun es ↦ WireVal.Raw.obj (StringMap.ofList es).toList)
    (tree.toList.mapM fun p ↦ (ofJson p.2).map (p.1, ·))) = .ok (.obj fields) by
      rw [htreeEq, mapM_ofJson_toJsonEntries fields ih]
      simp [Except.map, StringMap.toList_ofList_of_pairwise hs])

private theorem isCanonical_of_mem_list {xs : List WireVal.Raw} {x : WireVal.Raw}
    (hc : isCanonicalList xs = true) (hm : x ∈ xs) : x.isCanonical = true := by
  induction xs with
  | nil => cases hm
  | cons _ _ ih =>
    simp only [isCanonicalList, Bool.and_eq_true] at hc
    exact (List.mem_cons.mp hm).elim (· ▸ hc.1) (ih hc.2)

private theorem isCanonical_of_mem_entries {xs : List (String × WireVal.Raw)}
    {p : String × WireVal.Raw} (hc : isCanonicalEntries xs = true) (hm : p ∈ xs) :
    p.2.isCanonical = true := by
  induction xs with
  | nil => cases hm
  | cons _ _ ih =>
    simp only [isCanonicalEntries, Bool.and_eq_true] at hc
    exact (List.mem_cons.mp hm).elim (· ▸ hc.1) (ih hc.2)

/-- Kernel-verified JSON round-trip for every canonical `WireVal.Raw`. -/
theorem ofJson_toJson :
    ∀ (v : WireVal.Raw), v.isCanonical = true → ofJson v.toJson = .ok v
  | .null, _ | .bool _, _ | .int _, _ | .str _, _ => by simp [toJson, ofJson]
  | .arr items, hcan => by
    have hl := mapM_ofJson_toJsonList items fun x hx ↦
      ofJson_toJson x (isCanonical_of_mem_list hcan hx)
    simp [toJson, ofJson, mapListM_eq_mapM, hl, Except.map]
  | .obj fields, hcan => by
    simp only [isCanonical, Bool.and_eq_true] at hcan
    exact ofJson_toJson_obj fields ((StringMap.isStrictlySorted_eq_true_iff fields).mp hcan.1)
      fun p hp ↦ ofJson_toJson p.2 (isCanonical_of_mem_entries hcan.2 hp)
termination_by v _ => sizeOf v
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · have := List.sizeOf_lt_of_mem hp; cases p; simp_wf; simp only [Prod.mk.sizeOf_spec] at this
    omega

end WireVal.Raw

/-- Canonical recursive wire value whose object keys are strictly sorted by `compare`. -/
abbrev WireVal : Type := { v : WireVal.Raw // v.isCanonical = true }

namespace WireVal

/-- Canonical wire `null`. -/
def null : WireVal := ⟨.null, rfl⟩
instance : Inhabited WireVal := ⟨WireVal.null⟩
/-- Canonical wire boolean. -/
def bool (b : Bool) : WireVal := ⟨.bool b, rfl⟩
/-- Canonical wire integer. -/
def int (n : Int) : WireVal := ⟨.int n, rfl⟩
/-- Canonical wire string. -/
def str (s : String) : WireVal := ⟨.str s, rfl⟩

/-- Canonicality is preserved across lists of canonical `WireVal`s. -/
theorem isCanonicalList_map_val (xs : List WireVal) :
    WireVal.Raw.isCanonicalList (xs.map Subtype.val) = true := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, WireVal.Raw.isCanonicalList, x.property, Bool.true_and, ih]

/-- Canonicality is preserved across object entry lists of canonical `WireVal`s. -/
theorem isCanonicalEntries_map_val (xs : List (String × WireVal)) :
    WireVal.Raw.isCanonicalEntries (xs.map fun p ↦ (p.1, p.2.val)) = true := by
  induction xs with
  | nil => rfl
  | cons p _ ih => simp [WireVal.Raw.isCanonicalEntries, p.2.property, ih]

/-- Canonical wire array. -/
def arr (items : List WireVal) : WireVal :=
  ⟨.arr (items.map Subtype.val), isCanonicalList_map_val items⟩

/-- Canonical wire object from a sorted `StringMap WireVal`. -/
def obj (fields : StringMap WireVal) : WireVal :=
  ⟨.obj (fields.toList.map fun p ↦ (p.1, p.2.val)), by
    have hpw : (fields.toList.map fun p ↦ (p.1, p.2.val)).Pairwise
        (fun a b ↦ compare a.1 b.1 = .lt) :=
      List.pairwise_map.mpr Std.ExtTreeMap.ordered_keys_toList
    simp [WireVal.Raw.isCanonical, (StringMap.isStrictlySorted_eq_true_iff _).mpr hpw,
      isCanonicalEntries_map_val]⟩

/-- Canonical wire object from an unsorted association list (later duplicate keys win). -/
def objOfList (fields : List (String × WireVal)) : WireVal := obj (StringMap.ofList fields)
/-- Encode a canonical `WireVal` to `Lean.Json`. -/
def toJson (v : WireVal) : Json := v.val.toJson
/-- Parse a `Lean.Json` value into a canonical `WireVal` (rejecting non-integer numbers). -/
def ofJson (j : Json) : Except DecodeError WireVal := do
  let raw ← WireVal.Raw.ofJson j
  if h : raw.isCanonical = true then pure ⟨raw, h⟩
  else .error (.parse "json" "decoded WireVal is not canonical")

/-- Kernel-verified JSON round-trip for every canonical `WireVal`. -/
@[simp] theorem ofJson_toJson (v : WireVal) : ofJson v.toJson = .ok v := by
  simp [ofJson, toJson, WireVal.Raw.ofJson_toJson v.val v.property, v.property,
    bind, Except.bind, pure, Except.pure]

end WireVal

/-- Closed descriptor for recursive wire shapes, exportable with `$defs` and `$ref`. -/
inductive RecursiveSchema : Type where
  /-- Unconstrained dynamic value (`true`). -/
  | any
  /-- Atomic scalar schema with optional JSON Schema constraints. -/
  | scalar (s : Scalar) (constraints : ScalarConstraints := {})
  /-- Optional value. -/
  | option (inner : RecursiveSchema)
  /-- Variable-length array. -/
  | array (elem : RecursiveSchema)
  /-- String-keyed dictionary (`additionalProperties`). -/
  | dict (val : RecursiveSchema)
  /-- Named-field object (`properties`, `required`). -/
  | record (fields : List (String × RecursiveSchema))
  /-- Tagged union (`oneOf` with `tag` and `value`). -/
  | tagged (variants : List (String × RecursiveSchema))
  /-- Named reference (`$ref: "#/$defs/<name>"`). -/
  | ref (name : String)
  /-- Root definition referencing a table of named recursive definitions (`$defs`). -/
  | defs (root : String) (table : List (String × RecursiveSchema))
  deriving Repr

mutual
  /-- Check well-formedness of a `RecursiveSchema` under an in-scope `$defs` name list. -/
  def RecursiveSchema.isWFWith (scope : List String) : RecursiveSchema → Bool
    | .any | .scalar _ _ => true
    | .option inner => inner.isWFWith scope
    | .array elem => elem.isWFWith scope
    | .dict val => val.isWFWith scope
    | .record fs | .tagged fs =>
      decide ((fs.map Prod.fst).Pairwise (· ≠ ·)) && RecursiveSchema.isWFEntries scope fs
    | .ref name => scope.contains name
    | .defs root table =>
      let scope' := table.map Prod.fst ++ scope
      decide ((table.map Prod.fst).Pairwise (· ≠ ·)) &&
        scope'.contains root && RecursiveSchema.isWFEntries scope' table
  /-- Check `RecursiveSchema.isWFWith` across a list of named entries. -/
  def RecursiveSchema.isWFEntries (scope : List String) : List (String × RecursiveSchema) → Bool
    | [] => true | (_, s) :: rest => s.isWFWith scope && RecursiveSchema.isWFEntries scope rest
end

/-- Closed well-formedness check for a top-level `RecursiveSchema`. -/
def RecursiveSchema.isWF (r : RecursiveSchema) : Bool := r.isWFWith []

/-- Returns `true` when `r` may represent a nullable JSON value. -/
def RecursiveSchema.canBeNull : RecursiveSchema → Bool
  | .any | .scalar .unit _ | .option _ | .ref _ | .defs _ _ => true | _ => false

mutual
  /-- Computable decidable equality for `RecursiveSchema`. -/
  def RecursiveSchema.decEq (a b : RecursiveSchema) : Decidable (a = b) := by
    cases a <;> cases b <;> first
      | exact .isTrue rfl
      | exact RecursiveInternal.decCongr₂ (@RecursiveSchema.scalar) (by simp)
          (_root_.decEq _ _) (_root_.decEq _ _)
      | exact RecursiveInternal.decCongr RecursiveSchema.option (by simp)
          (RecursiveSchema.decEq _ _)
      | exact RecursiveInternal.decCongr RecursiveSchema.array (by simp)
          (RecursiveSchema.decEq _ _)
      | exact RecursiveInternal.decCongr RecursiveSchema.dict (by simp)
          (RecursiveSchema.decEq _ _)
      | exact RecursiveInternal.decCongr RecursiveSchema.record (by simp)
          (RecursiveSchema.decEqEntries _ _)
      | exact RecursiveInternal.decCongr RecursiveSchema.tagged (by simp)
          (RecursiveSchema.decEqEntries _ _)
      | exact RecursiveInternal.decCongr RecursiveSchema.ref (by simp) (_root_.decEq _ _)
      | exact RecursiveInternal.decCongr₂ RecursiveSchema.defs (by simp) (_root_.decEq _ _)
          (RecursiveSchema.decEqEntries _ _)
      | exact .isFalse nofun

  /-- Computable decidable equality for `List (String × RecursiveSchema)`. -/
  def RecursiveSchema.decEqEntries : (a b : List (String × RecursiveSchema)) → Decidable (a = b)
    | [], [] => .isTrue rfl
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      RecursiveInternal.decCongr₂ List.cons (by simp)
        (RecursiveInternal.decCongr₂ Prod.mk (by simp) (_root_.decEq k₁ k₂)
          (RecursiveSchema.decEq v₁ v₂))
        (RecursiveSchema.decEqEntries xs ys)
    | [], _ :: _ | _ :: _, [] => .isFalse nofun
end

instance : DecidableEq RecursiveSchema := RecursiveSchema.decEq

end PolyFunServer.Schema
