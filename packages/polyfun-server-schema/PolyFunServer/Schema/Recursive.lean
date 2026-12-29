module

public import PolyFunServer.Schema.Scalar
public import PolyFunServer.Schema.UrlCodec
public import PolyFunServer.Schema.Map

/-!
# Recursive JSON AST (`JsonVal`) and recursive schema descriptors (`RecSchema`)

Provides:

* `JsonValRaw`: a plain nested inductive JSON AST with `Repr` and `DecidableEq`.
* `JsonVal`: the canonical subtype `{ v : JsonValRaw // v.isCanonical = true }` whose object
  keys are strictly sorted ascending by `compare`, equipped with smart constructors
  (`JsonVal.null`, `bool`, `int`, `str`, `arr`, `obj`), total `toJson` / `ofJson`
  conversions, and kernel-verified `JsonVal.ofJson_toJson`.
* `RecSchema`: a closed recursive schema descriptor supporting named `$defs` and `$ref`
  references for structured export of recursive types (such as folder/comment trees).
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

/-! ## Raw and canonical recursive JSON AST -/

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

/-- Transport decidable equality along an injective constructor. -/
abbrev decCongr {α β : Type} (f : α → β) {a b : α} (hinj : f a = f b ↔ a = b)
    (d : Decidable (a = b)) : Decidable (f a = f b) :=
  @decidable_of_iff _ _ hinj.symm d

mutual
  /-- Computable decidable equality for `JsonValRaw`. -/
  def JsonValRaw.decEq : (a b : JsonValRaw) → Decidable (a = b)
    | .null, .null => .isTrue rfl
    | .bool a, .bool b => decCongr JsonValRaw.bool (by simp) (_root_.decEq a b)
    | .int a, .int b => decCongr JsonValRaw.int (by simp) (_root_.decEq a b)
    | .str a, .str b => decCongr JsonValRaw.str (by simp) (_root_.decEq a b)
    | .arr a, .arr b => decCongr JsonValRaw.arr (by simp) (JsonValRaw.decEqList a b)
    | .obj a, .obj b => decCongr JsonValRaw.obj (by simp) (JsonValRaw.decEqEntries a b)
    | .null, .bool _ | .null, .int _ | .null, .str _ | .null, .arr _ | .null, .obj _
    | .bool _, .null | .bool _, .int _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
    | .int _, .null | .int _, .bool _ | .int _, .str _ | .int _, .arr _ | .int _, .obj _
    | .str _, .null | .str _, .bool _ | .str _, .int _ | .str _, .arr _ | .str _, .obj _
    | .arr _, .null | .arr _, .bool _ | .arr _, .int _ | .arr _, .str _ | .arr _, .obj _
    | .obj _, .null | .obj _, .bool _ | .obj _, .int _ | .obj _, .str _ | .obj _, .arr _ =>
      .isFalse nofun

  /-- Computable decidable equality for `List JsonValRaw`. -/
  def JsonValRaw.decEqList : (a b : List JsonValRaw) → Decidable (a = b)
    | [], [] => .isTrue rfl
    | x :: xs, y :: ys =>
      match JsonValRaw.decEq x y, JsonValRaw.decEqList xs ys with
      | .isTrue hx, .isTrue hxs => .isTrue (hx ▸ hxs ▸ rfl)
      | .isFalse hx, _ => .isFalse fun h ↦ hx (List.cons.inj h).1
      | _, .isFalse hxs => .isFalse fun h ↦ hxs (List.cons.inj h).2
    | [], _ :: _ | _ :: _, [] => .isFalse nofun

  /-- Computable decidable equality for `List (String × JsonValRaw)`. -/
  def JsonValRaw.decEqEntries : (a b : List (String × JsonValRaw)) → Decidable (a = b)
    | [], [] => .isTrue rfl
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      match _root_.decEq k₁ k₂, JsonValRaw.decEq v₁ v₂, JsonValRaw.decEqEntries xs ys with
      | .isTrue hk, .isTrue hv, .isTrue hxs => .isTrue (hk ▸ hv ▸ hxs ▸ rfl)
      | .isFalse hk, _, _ => .isFalse fun h ↦ hk (congrArg Prod.fst (List.cons.inj h).1)
      | _, .isFalse hv, _ => .isFalse fun h ↦ hv (congrArg Prod.snd (List.cons.inj h).1)
      | _, _, .isFalse hxs => .isFalse fun h ↦ hxs (List.cons.inj h).2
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
    | [] => true
    | x :: xs => x.isCanonical && isCanonicalList xs

  /-- Check canonicality across a list of JSON object entries. -/
  def isCanonicalEntries : List (String × JsonValRaw) → Bool
    | [] => true
    | (_, v) :: rest => v.isCanonical && isCanonicalEntries rest
end

mutual
  /-- Convert a `JsonValRaw` into `Lean.Json`. -/
  def toJson : JsonValRaw → Json
    | .null => Json.null
    | .bool b => Json.bool b
    | .int n => Json.num { mantissa := n, exponent := 0 }
    | .str s => Json.str s
    | .arr items => Json.arr (toJsonList items).toArray
    | .obj fields =>
      Json.obj ((toJsonEntries fields).foldr (fun p acc ↦ acc.insert p.1 p.2) Std.TreeMap.Raw.empty)

  /-- Convert a list of `JsonValRaw`s to `List Json`. -/
  def toJsonList : List JsonValRaw → List Json
    | [] => []
    | x :: xs => x.toJson :: toJsonList xs

  /-- Convert a list of `(String, JsonValRaw)` pairs to `List (String × Json)`. -/
  def toJsonEntries : List (String × JsonValRaw) → List (String × Json)
    | [] => []
    | (k, v) :: rest => (k, v.toJson) :: toJsonEntries rest
end

private theorem sizeOf_snd_lt_of_mem_foldr_pairs {α β : Type} [SizeOf α] [SizeOf β]
    (t : Std.DTreeMap.Internal.Impl α (fun _ ↦ β)) (acc : List (α × β)) {p : α × β}
    (h : p ∈ t.foldr (fun k v l ↦ (k, v) :: l) acc) : p ∈ acc ∨ sizeOf p.2 < sizeOf t := by
  induction t generalizing acc with
  | leaf => exact Or.inl h
  | inner _ k v l r ihl ihr =>
    simp only [Std.DTreeMap.Internal.Impl.foldr] at h
    rcases ihl _ h with hmid | hl
    · rcases List.mem_cons.mp hmid with rfl | hr'
      · exact Or.inr (by simp_wf; omega)
      · rcases ihr acc hr' with ha | hr
        · exact Or.inl ha
        · exact Or.inr (by simp_wf; omega)
    · exact Or.inr (by simp_wf; omega)

/-- Value `sizeOf` is strictly bounded by the enclosing `Std.TreeMap.Raw`'s `sizeOf`. -/
theorem sizeOf_snd_lt_of_mem_treeMap_toList
    (m : Std.TreeMap.Raw String Json compare) {p : String × Json}
    (h : p ∈ m.toList) : sizeOf p.2 < sizeOf m := by
  have hfold : p ∈ m.inner.inner.foldr (fun k v l ↦ (k, v) :: l) [] := by
    simpa [Std.TreeMap.Raw.toList, Std.DTreeMap.Raw.Const.toList,
      Std.DTreeMap.Internal.Impl.Const.toList] using h
  have hlt := (sizeOf_snd_lt_of_mem_foldr_pairs (β := Json) m.inner.inner [] hfold).resolve_left
    (by simp)
  rcases m with ⟨⟨impl⟩⟩
  dsimp only at hlt
  have h1 : sizeOf (⟨⟨impl⟩⟩ : Std.TreeMap.Raw String Json compare) = 1 + (1 + sizeOf impl) := by
    simp only [sizeOf, Std.TreeMap.Raw._sizeOf_1, Std.DTreeMap.Raw._sizeOf_1]
  omega

/-- Helper mapping `f` over an attached list while preserving order. -/
def mapListM {α β ε : Type} (xs : List α)
    (f : (x : α) → x ∈ xs → Except ε β) : Except ε (List β) :=
  xs.attach.mapM fun ⟨x, hx⟩ ↦ f x hx

/-- `mapListM` reduces to `List.mapM` when the function ignores membership proofs. -/
theorem mapListM_eq_mapM {α β ε : Type} (xs : List α) (f : α → Except ε β) :
    mapListM xs (fun x _ ↦ f x) = xs.mapM f := by
  unfold mapListM
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.attach_cons, List.mapM_cons, List.mapM_map] at ih ⊢
    cases f x with
    | error _ => rfl
    | ok _ => simp only [bind, Except.bind, pure, Except.pure]; rw [← ih]; rfl

/-- Element `sizeOf` is strictly bounded by the enclosing `Json.arr`'s `sizeOf`. -/
theorem sizeOf_lt_of_mem_arr {xs : Array Json} {j : Json} (h : j ∈ xs.toList) :
    sizeOf j < sizeOf (Json.arr xs) := by
  have hlt := Array.sizeOf_lt_of_mem (Array.mem_def.mpr h)
  simp_wf; omega

/-- Parse a `Lean.Json` value into a `JsonValRaw`, rejecting non-integer numbers. -/
def ofJson : Json → Except DecodeError JsonValRaw
  | Json.null => .ok .null
  | Json.bool b => .ok (.bool b)
  | Json.num n =>
    if n.exponent == 0 then .ok (.int n.mantissa)
    else .error (.parseError "int" n.toString)
  | Json.str s => .ok (.str s)
  | Json.arr xs =>
    (mapListM xs.toList fun j hj ↦
      have : sizeOf j < sizeOf (Json.arr xs) := sizeOf_lt_of_mem_arr hj
      ofJson j).map .arr
  | Json.obj m =>
    (mapListM m.toList fun p hp ↦
      have : sizeOf p.2 < sizeOf (Json.obj m) :=
        Nat.lt_trans (sizeOf_snd_lt_of_mem_treeMap_toList m hp) (by simp_wf)
      (ofJson p.2).map (p.1, ·)).map fun es ↦ .obj (JsonMap.ofList es).toList
termination_by j => sizeOf j
decreasing_by
  · exact this
  · exact this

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
def objOfList (fields : List (String × JsonVal)) : JsonVal :=
  obj (JsonMap.ofList fields)

/-- Encode a canonical `JsonVal` to `Lean.Json`. -/
def toJson (v : JsonVal) : Json := v.val.toJson

/-- Parse a `Lean.Json` value into a canonical `JsonVal` (rejecting non-integer numbers). -/
def ofJson (j : Json) : Except DecodeError JsonVal := do
  let raw ← JsonValRaw.ofJson j
  if h : raw.isCanonical = true then
    pure ⟨raw, h⟩
  else
    .error (.parseError "json" "decoded JsonVal is not canonical")

private theorem isCanonical_of_mem_list {xs : List JsonValRaw} {x : JsonValRaw}
    (hc : JsonValRaw.isCanonicalList xs = true) (hm : x ∈ xs) : x.isCanonical = true := by
  induction xs with
  | nil => cases hm
  | cons _ _ ih =>
    simp only [JsonValRaw.isCanonicalList, Bool.and_eq_true] at hc
    exact (List.mem_cons.mp hm).elim (fun h ↦ h ▸ hc.1) (ih hc.2)

private theorem isCanonical_of_mem_entries {xs : List (String × JsonValRaw)}
    {p : String × JsonValRaw} (hc : JsonValRaw.isCanonicalEntries xs = true) (hm : p ∈ xs) :
    p.2.isCanonical = true := by
  induction xs with
  | nil => cases hm
  | cons _ _ ih =>
    simp only [JsonValRaw.isCanonicalEntries, Bool.and_eq_true] at hc
    exact (List.mem_cons.mp hm).elim (fun h ↦ h ▸ hc.1) (ih hc.2)

private theorem mapM_ofJson_toJsonList (xs : List JsonValRaw)
    (hall : ∀ x ∈ xs, JsonValRaw.ofJson x.toJson = .ok x) :
    (JsonValRaw.toJsonList xs).mapM JsonValRaw.ofJson = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp [JsonValRaw.toJsonList, List.mapM_cons, hall x List.mem_cons_self,
      ih (fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)),
      bind, Except.bind, pure, Except.pure]

private theorem mapM_ofJson_entries {xs : List (String × Json)}
    (hdec : ∀ p ∈ xs, ∃ rv, JsonValRaw.ofJson p.2 = .ok rv) :
    ∃ ys, xs.mapM (fun p ↦ (JsonValRaw.ofJson p.2).map (p.1, ·)) = .ok ys ∧
      ys.map Prod.fst = xs.map Prod.fst ∧
      ∀ q, q ∈ ys ↔ ∃ p ∈ xs, q.1 = p.1 ∧ JsonValRaw.ofJson p.2 = .ok q.2 := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons p _ ih =>
    obtain ⟨rv, hok⟩ := hdec p List.mem_cons_self
    obtain ⟨ys, hys, hysKeys, hysMem⟩ := ih fun q hq ↦ hdec q (List.mem_cons_of_mem _ hq)
    refine ⟨(p.1, rv) :: ys, ?_, by simp [hysKeys], fun q ↦ ?_⟩
    · rw [List.mapM_cons, show ((JsonValRaw.ofJson p.2).map (p.1, ·)) = .ok (p.1, rv) by
        simp [hok, Except.map]]
      simp only [bind, Except.bind, pure, Except.pure, hys]
    simp only [List.mem_cons, hysMem]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨r, hr, hk, hd⟩)
      · exact ⟨p, Or.inl rfl, rfl, hok⟩
      · exact ⟨r, Or.inr hr, hk, hd⟩
    · rintro ⟨r, rfl | hr, hk, hd⟩
      · rw [hok] at hd; cases hd; exact Or.inl (Prod.ext hk rfl)
      · exact Or.inr ⟨r, hr, hk, hd⟩

private theorem lookup_toJsonEntries {fs : List (String × JsonValRaw)} {k : String} :
    (JsonValRaw.toJsonEntries fs).lookup k = (fs.lookup k).map JsonValRaw.toJson := by
  induction fs with
  | nil => rfl
  | cons p _ ih =>
    rcases p with ⟨kp, vp⟩
    simp only [JsonValRaw.toJsonEntries, List.lookup_cons, ih]
    cases k == kp <;> simp

private theorem ofJson_toJson_obj (fields : List (String × JsonValRaw))
    (hs : fields.Pairwise (fun a b ↦ compare a.1 b.1 = .lt))
    (ih : ∀ p ∈ fields, JsonValRaw.ofJson p.2.toJson = .ok p.2) :
    JsonValRaw.ofJson (.obj ((JsonValRaw.toJsonEntries fields).foldr
      (fun p acc ↦ acc.insert p.1 p.2) .empty)) = .ok (.obj fields) := by
  have hndF : fields.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq) :=
    hs.imp fun h e ↦ by simp [e] at h
  let tree : Std.TreeMap.Raw String Json compare :=
    (JsonValRaw.toJsonEntries fields).foldr (fun p acc ↦ acc.insert p.1 p.2) .empty
  have hwf : tree.WF := JsonMap.foldr_insert_treeMap_wf _
  have htreeMem : ∀ p, p ∈ tree.toList ↔ ∃ rv, (p.1, rv) ∈ fields ∧ p.2 = rv.toJson := fun p ↦ by
    rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf,
      JsonMap.foldr_insert_treeMap_getElem?, lookup_toJsonEntries, Option.map_eq_some_iff]
    exact ⟨fun ⟨rv, hl, hp2⟩ ↦ ⟨rv, JsonMap.mem_of_lookup_eq_some hl, hp2.symm⟩,
      fun ⟨rv, hm, hp2⟩ ↦ ⟨rv, JsonMap.lookup_eq_of_mem_distinct hndF hm, hp2.symm⟩⟩
  obtain ⟨ys, hys, hysKeys, hysMem⟩ := mapM_ofJson_entries (xs := tree.toList) fun p hp ↦ by
    obtain ⟨rv, hmem, hp2⟩ := (htreeMem p).mp hp
    exact ⟨rv, hp2 ▸ ih (p.1, rv) hmem⟩
  have hysNd : ys.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq) := by
    have htnd : (tree.toList.map Prod.fst).Nodup :=
      List.pairwise_map.mpr ((Std.TreeMap.Raw.distinct_keys_toList hwf).imp fun h e ↦
        h (by simp [e]))
    exact (List.pairwise_map.mp (hysKeys ▸ htnd)).imp fun h e ↦
      h (Std.LawfulEqCmp.eq_of_compare e)
  have hmapEq : (JsonMap.ofList ys).toList = fields := by
    refine JsonMap.eq_of_pairwise_lt_mem Std.ExtTreeMap.ordered_keys_toList hs fun ⟨k, rv⟩ ↦ ?_
    rw [← JsonMap.get?_eq_some_iff_mem, JsonMap.get?_ofList_distinct hysNd]
    refine ⟨fun hl ↦ ?_, fun hm ↦ JsonMap.lookup_eq_of_mem_distinct hysNd ?_⟩
    · obtain ⟨p, hpT, hpk, hpd⟩ := (hysMem (k, rv)).mp (JsonMap.mem_of_lookup_eq_some hl)
      obtain ⟨rv', hmem', hp2'⟩ := (htreeMem p).mp hpT
      have hih : JsonValRaw.ofJson p.2 = .ok rv' := hp2'.symm ▸ ih (p.1, rv') hmem'
      rw [hih] at hpd; cases hpd
      exact (show p.1 = k from hpk.symm) ▸ hmem'
    · exact (hysMem (k, rv)).mpr ⟨(k, rv.toJson), (htreeMem _).mpr ⟨rv, hm, rfl⟩, rfl,
        ih (k, rv) hm⟩
  rw [JsonValRaw.ofJson.eq_def]
  simp only [JsonValRaw.mapListM_eq_mapM]
  simpa only [tree, Except.map, hmapEq] using
    congrArg (Except.map fun es ↦ JsonValRaw.obj (JsonMap.ofList es).toList) hys

/-- Kernel-verified JSON round-trip for every canonical `JsonValRaw`. -/
theorem ofJson_toJson_raw :
    ∀ (v : JsonValRaw), v.isCanonical = true → JsonValRaw.ofJson v.toJson = .ok v
  | .null, _ | .bool _, _ | .int _, _ | .str _, _ => by simp [JsonValRaw.toJson, JsonValRaw.ofJson]
  | .arr items, hcan => by
    have hlist := mapM_ofJson_toJsonList items
      fun x hx ↦ ofJson_toJson_raw x (isCanonical_of_mem_list hcan hx)
    simp [JsonValRaw.toJson, JsonValRaw.ofJson, JsonValRaw.mapListM_eq_mapM, hlist, Except.map]
  | .obj fields, hcan => by
    simp only [JsonValRaw.isCanonical, Bool.and_eq_true] at hcan
    exact ofJson_toJson_obj fields ((JsonMap.isStrictSorted_eq_true_iff fields).mp hcan.1)
      fun p hp ↦ ofJson_toJson_raw p.2 (isCanonical_of_mem_entries hcan.2 hp)
termination_by v _ => sizeOf v
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · have := List.sizeOf_lt_of_mem hp
    cases p; simp_wf; simp only [Prod.mk.sizeOf_spec] at this; omega

/-- Kernel-verified JSON round-trip for every canonical `JsonVal`. -/
@[simp] theorem ofJson_toJson (v : JsonVal) : ofJson v.toJson = .ok v := by
  simp [ofJson, toJson, ofJson_toJson_raw v.val v.property, v.property, bind, Except.bind,
    pure, Except.pure]

end JsonVal

/-! ## Recursive schema descriptors (`$defs` / `$ref`) -/

/-- Closed descriptor for recursive JSON wire shapes, exportable with `$defs` and `$ref`. -/
inductive RecSchema : Type where
  /-- Unconstrained dynamic JSON value (`true`). -/
  | any
  /-- Atomic scalar schema. -/
  | scalar (s : Scalar)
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
  /-- Check well-formedness of a `RecSchema` under a set of in-scope `$defs` names:
  distinct record field names, distinct tagged union discriminators, distinct `$defs` names,
  and all `.ref` / `.recDef` targets resolvable in scope. -/
  def RecSchema.WFWith (scope : List String) : RecSchema → Bool
    | .any | .scalar _ => true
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
    | [] => true
    | (_, s) :: rest => s.WFWith scope && RecSchema.WFEntries scope rest
end

/-- Closed well-formedness check for a top-level `RecSchema` (empty initial `$defs` scope). -/
def RecSchema.WF (r : RecSchema) : Bool := r.WFWith []

/-- Returns `true` when `r` may represent a nullable JSON value, conservatively returning `true`
for `.ref` and `.recDef` whose targets may resolve to a nullable schema. -/
def RecSchema.canBeNull : RecSchema → Bool
  | .any | .scalar .unit | .option _ | .ref _ | .recDef _ _ => true
  | _ => false

mutual
  /-- Computable decidable equality for `RecSchema`. -/
  def RecSchema.decEq : (a b : RecSchema) → Decidable (a = b)
    | .any, .any => .isTrue rfl
    | .scalar a, .scalar b => decCongr RecSchema.scalar (by simp) (_root_.decEq a b)
    | .option a, .option b => decCongr RecSchema.option (by simp) (RecSchema.decEq a b)
    | .array a, .array b => decCongr RecSchema.array (by simp) (RecSchema.decEq a b)
    | .dict a, .dict b => decCongr RecSchema.dict (by simp) (RecSchema.decEq a b)
    | .record a, .record b => decCongr RecSchema.record (by simp) (RecSchema.decEqEntries a b)
    | .tagged a, .tagged b => decCongr RecSchema.tagged (by simp) (RecSchema.decEqEntries a b)
    | .ref a, .ref b => decCongr RecSchema.ref (by simp) (_root_.decEq a b)
    | .recDef r₁ d₁, .recDef r₂ d₂ =>
      match _root_.decEq r₁ r₂, RecSchema.decEqEntries d₁ d₂ with
      | .isTrue hr, .isTrue hd => .isTrue (hr ▸ hd ▸ rfl)
      | .isFalse hr, _ => .isFalse fun h ↦ hr (RecSchema.recDef.inj h).1
      | _, .isFalse hd => .isFalse fun h ↦ hd (RecSchema.recDef.inj h).2
    | .any, .scalar _ | .any, .option _ | .any, .array _ | .any, .dict _
    | .any, .record _ | .any, .tagged _ | .any, .ref _ | .any, .recDef _ _
    | .scalar _, .any | .option _, .any | .array _, .any | .dict _, .any
    | .record _, .any | .tagged _, .any | .ref _, .any | .recDef _ _, .any
    | .scalar _, .option _ | .scalar _, .array _ | .scalar _, .dict _
    | .scalar _, .record _ | .scalar _, .tagged _ | .scalar _, .ref _ | .scalar _, .recDef _ _
    | .option _, .scalar _ | .option _, .array _ | .option _, .dict _
    | .option _, .record _ | .option _, .tagged _ | .option _, .ref _ | .option _, .recDef _ _
    | .array _, .scalar _ | .array _, .option _ | .array _, .dict _
    | .array _, .record _ | .array _, .tagged _ | .array _, .ref _ | .array _, .recDef _ _
    | .dict _, .scalar _ | .dict _, .option _ | .dict _, .array _
    | .dict _, .record _ | .dict _, .tagged _ | .dict _, .ref _ | .dict _, .recDef _ _
    | .record _, .scalar _ | .record _, .option _ | .record _, .array _
    | .record _, .dict _ | .record _, .tagged _ | .record _, .ref _ | .record _, .recDef _ _
    | .tagged _, .scalar _ | .tagged _, .option _ | .tagged _, .array _
    | .tagged _, .dict _ | .tagged _, .record _ | .tagged _, .ref _ | .tagged _, .recDef _ _
    | .ref _, .scalar _ | .ref _, .option _ | .ref _, .array _
    | .ref _, .dict _ | .ref _, .record _ | .ref _, .tagged _ | .ref _, .recDef _ _
    | .recDef _ _, .scalar _ | .recDef _ _, .option _ | .recDef _ _, .array _
    | .recDef _ _, .dict _ | .recDef _ _, .record _ | .recDef _ _, .tagged _
    | .recDef _ _, .ref _ => .isFalse nofun

  /-- Computable decidable equality for `List (String × RecSchema)`. -/
  def RecSchema.decEqEntries : (a b : List (String × RecSchema)) → Decidable (a = b)
    | [], [] => .isTrue rfl
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      match _root_.decEq k₁ k₂, RecSchema.decEq v₁ v₂, RecSchema.decEqEntries xs ys with
      | .isTrue hk, .isTrue hv, .isTrue hxs => .isTrue (hk ▸ hv ▸ hxs ▸ rfl)
      | .isFalse hk, _, _ => .isFalse fun h ↦ hk (congrArg Prod.fst (List.cons.inj h).1)
      | _, .isFalse hv, _ => .isFalse fun h ↦ hv (congrArg Prod.snd (List.cons.inj h).1)
      | _, _, .isFalse hxs => .isFalse fun h ↦ hxs (List.cons.inj h).2
    | [], _ :: _ | _ :: _, [] => .isFalse nofun
end

instance : DecidableEq RecSchema := RecSchema.decEq

end PolyFunServer.Schema
