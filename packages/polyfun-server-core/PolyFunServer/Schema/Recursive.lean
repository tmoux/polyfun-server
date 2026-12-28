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

mutual
  /-- Computable decidable equality for `JsonValRaw`. -/
  def JsonValRaw.decEq : (a b : JsonValRaw) → Decidable (a = b)
    | .null, .null => .isTrue rfl
    | .bool a, .bool b =>
      match _root_.decEq a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (JsonValRaw.bool.inj heq))
    | .int a, .int b =>
      match _root_.decEq a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (JsonValRaw.int.inj heq))
    | .str a, .str b =>
      match _root_.decEq a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (JsonValRaw.str.inj heq))
    | .arr a, .arr b =>
      match JsonValRaw.decEqList a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (JsonValRaw.arr.inj heq))
    | .obj a, .obj b =>
      match JsonValRaw.decEqEntries a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (JsonValRaw.obj.inj heq))
    | .null, .bool _ | .null, .int _ | .null, .str _ | .null, .arr _ | .null, .obj _
    | .bool _, .null | .bool _, .int _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
    | .int _, .null | .int _, .bool _ | .int _, .str _ | .int _, .arr _ | .int _, .obj _
    | .str _, .null | .str _, .bool _ | .str _, .int _ | .str _, .arr _ | .str _, .obj _
    | .arr _, .null | .arr _, .bool _ | .arr _, .int _ | .arr _, .str _ | .arr _, .obj _
    | .obj _, .null | .obj _, .bool _ | .obj _, .int _ | .obj _, .str _ | .obj _, .arr _ =>
      .isFalse (fun h ↦ by cases h)

  /-- Computable decidable equality for `List JsonValRaw`. -/
  def JsonValRaw.decEqList (a b : List JsonValRaw) : Decidable (a = b) :=
    match a, b with
    | [], [] => .isTrue rfl
    | x :: xs, y :: ys =>
      match JsonValRaw.decEq x y, JsonValRaw.decEqList xs ys with
      | .isTrue hx, .isTrue hxs => .isTrue (hx ▸ hxs ▸ rfl)
      | .isFalse hx, _ => .isFalse (fun h ↦ hx (List.cons.inj h).1)
      | _, .isFalse hxs => .isFalse (fun h ↦ hxs (List.cons.inj h).2)
    | [], _ :: _ => .isFalse (fun h ↦ by cases h)
    | _ :: _, [] => .isFalse (fun h ↦ by cases h)

  /-- Computable decidable equality for `List (String × JsonValRaw)`. -/
  def JsonValRaw.decEqEntries (a b : List (String × JsonValRaw)) : Decidable (a = b) :=
    match a, b with
    | [], [] => .isTrue rfl
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      match _root_.decEq k₁ k₂, JsonValRaw.decEq v₁ v₂, JsonValRaw.decEqEntries xs ys with
      | .isTrue hk, .isTrue hv, .isTrue hxs => .isTrue (hk ▸ hv ▸ hxs ▸ rfl)
      | .isFalse hk, _, _ => .isFalse (fun h ↦ hk (congrArg Prod.fst (List.cons.inj h).1))
      | _, .isFalse hv, _ => .isFalse (fun h ↦ hv (congrArg Prod.snd (List.cons.inj h).1))
      | _, _, .isFalse hxs => .isFalse (fun h ↦ hxs (List.cons.inj h).2)
    | [], _ :: _ => .isFalse (fun h ↦ by cases h)
    | _ :: _, [] => .isFalse (fun h ↦ by cases h)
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

/-- `toJsonEntries` preserves key lists. -/
theorem toJsonEntries_keys :
    ∀ (xs : List (String × JsonValRaw)), (toJsonEntries xs).map Prod.fst = xs.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => by simp [toJsonEntries, toJsonEntries_keys rest]

private theorem sizeOf_snd_lt_of_mem_foldr_pairs {α β : Type} [SizeOf α] [SizeOf β]
    (t : Std.DTreeMap.Internal.Impl α (fun _ ↦ β)) (acc : List (α × β)) {p : α × β}
    (h : p ∈ t.foldr (fun k v l ↦ (k, v) :: l) acc) : p ∈ acc ∨ sizeOf p.2 < sizeOf t := by
  induction t generalizing acc with
  | leaf => exact Or.inl h
  | inner _ k v l r ihl ihr =>
    change p ∈ l.foldr (fun k v l ↦ (k, v) :: l)
      ((k, v) :: r.foldr (fun k v l ↦ (k, v) :: l) acc) at h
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
  cases m with
  | mk inner =>
    cases inner with
    | mk impl =>
      change sizeOf p.2 < sizeOf impl at hlt
      change sizeOf p.2 < 1 + (1 + sizeOf impl)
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
  | cons x rest ih =>
    simp only [List.attach_cons, List.mapM_cons, List.mapM_map] at ih ⊢
    cases hfx : f x with
    | error _ => rfl
    | ok a =>
      simp only [bind, Except.bind, pure, Except.pure]
      rw [← ih]
      rfl

/-- Element `sizeOf` is strictly bounded by the enclosing `Json.arr`'s `sizeOf`. -/
theorem sizeOf_lt_of_mem_arr {xs : Array Json} {j : Json} (h : j ∈ xs.toList) :
    sizeOf j < sizeOf (Json.arr xs) := by
  have hmem := List.sizeOf_lt_of_mem h
  cases xs with
  | mk l =>
    change sizeOf j < sizeOf l at hmem
    simp_wf
    omega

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
      have : sizeOf p.2 < sizeOf (Json.obj m) := by
        have hlt := sizeOf_snd_lt_of_mem_treeMap_toList m hp
        exact Nat.lt_trans hlt (by simp_wf)
      (ofJson p.2).map (p.1, ·)).map (fun es ↦ .obj (JsonMap.ofList es).entries)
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
  | cons x rest ih =>
    change (x.val.isCanonical && JsonValRaw.isCanonicalList (rest.map Subtype.val)) = true
    rw [x.property, ih]; rfl

/-- Canonicality is preserved across object entry lists of canonical `JsonVal`s. -/
theorem isCanonicalEntries_map_val (xs : List (String × JsonVal)) :
    JsonValRaw.isCanonicalEntries (xs.map fun p ↦ (p.1, p.2.val)) = true := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    change (p.2.val.isCanonical &&
      JsonValRaw.isCanonicalEntries (rest.map fun q ↦ (q.1, q.2.val))) = true
    rw [p.2.property, ih]; rfl

/-- Canonical JSON array. -/
def arr (items : List JsonVal) : JsonVal :=
  ⟨.arr (items.map Subtype.val), isCanonicalList_map_val items⟩

/-- Canonical JSON object from a sorted `JsonMap JsonVal`. -/
def obj (fields : JsonMap JsonVal) : JsonVal :=
  ⟨.obj (fields.entries.map fun p ↦ (p.1, p.2.val)), by
    have hkeys : (fields.entries.map fun p ↦ (p.1, p.2.val)).map Prod.fst =
        fields.entries.map Prod.fst := by
      simp [List.map_map, Function.comp]
    have hsorted : JsonMap.isStrictSorted (fields.entries.map fun p ↦ (p.1, p.2.val)) = true :=
      (JsonMap.isStrictSorted_eq_true_iff _).mpr (hkeys ▸ fields.sorted)
    simp [JsonValRaw.isCanonical, hsorted, isCanonicalEntries_map_val]⟩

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

private theorem mapM_ofJson_toJsonList :
    ∀ (xs : List JsonValRaw),
      (∀ x ∈ xs, JsonValRaw.ofJson x.toJson = .ok x) →
      (JsonValRaw.toJsonList xs).mapM JsonValRaw.ofJson = .ok xs
  | [], _ => rfl
  | x :: xs, hall => by
    simp [JsonValRaw.toJsonList, List.mapM_cons, hall x List.mem_cons_self,
      mapM_ofJson_toJsonList xs (fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)),
      bind, Except.bind, pure, Except.pure]

private theorem isCanonical_of_mem_list :
    ∀ {xs : List JsonValRaw} {x : JsonValRaw},
      JsonValRaw.isCanonicalList xs = true → x ∈ xs → x.isCanonical = true
  | [], _, _, hm => by cases hm
  | _ :: _, x, hc, hm => by
    simp only [JsonValRaw.isCanonicalList, Bool.and_eq_true] at hc
    exact (List.mem_cons.mp hm).elim (fun h ↦ h ▸ hc.1) (isCanonical_of_mem_list hc.2)

private theorem isCanonical_of_mem_entries :
    ∀ {xs : List (String × JsonValRaw)} {p : String × JsonValRaw},
      JsonValRaw.isCanonicalEntries xs = true → p ∈ xs → p.2.isCanonical = true
  | [], _, _, hm => by cases hm
  | _ :: _, p, hc, hm => by
    simp only [JsonValRaw.isCanonicalEntries, Bool.and_eq_true] at hc
    exact (List.mem_cons.mp hm).elim (fun h ↦ h ▸ hc.1) (isCanonical_of_mem_entries hc.2)

private theorem mem_toJsonEntries_exists {p : String × Json} :
    ∀ {fs : List (String × JsonValRaw)},
      JsonValRaw.isCanonicalEntries fs = true →
      p ∈ JsonValRaw.toJsonEntries fs →
      ∃ rv, rv.isCanonical = true ∧ (p.1, rv) ∈ fs ∧ p.2 = rv.toJson
  | [], _, hp => by cases hp
  | f :: _, hfs, hp => by
    simp only [JsonValRaw.isCanonicalEntries, Bool.and_eq_true] at hfs
    simp only [JsonValRaw.toJsonEntries, List.mem_cons] at hp
    rcases hp with heq | hrest
    · exact ⟨f.2, hfs.1, by rw [heq]; simp, by rw [heq]⟩
    · obtain ⟨rv, hc, hm, hp2⟩ := mem_toJsonEntries_exists hfs.2 hrest
      exact ⟨rv, hc, List.mem_cons_of_mem _ hm, hp2⟩

private theorem mem_of_mem_toJsonEntries {k : String} {rv : JsonValRaw} :
    ∀ {fs : List (String × JsonValRaw)},
      (k, rv) ∈ fs → (k, rv.toJson) ∈ JsonValRaw.toJsonEntries fs
  | [], hf => by cases hf
  | _ :: _, hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hr
    · simp [JsonValRaw.toJsonEntries]
    · exact List.mem_cons_of_mem _ (mem_of_mem_toJsonEntries hr)

/-- Kernel-verified JSON round-trip for every canonical `JsonValRaw`. -/
theorem ofJson_toJson_raw :
    ∀ (v : JsonValRaw), v.isCanonical = true → JsonValRaw.ofJson v.toJson = .ok v
  | .null, _ => by simp [JsonValRaw.toJson, JsonValRaw.ofJson]
  | .bool _, _ => by simp [JsonValRaw.toJson, JsonValRaw.ofJson]
  | .int _, _ => by simp [JsonValRaw.toJson, JsonValRaw.ofJson]
  | .str _, _ => by simp [JsonValRaw.toJson, JsonValRaw.ofJson]
  | .arr items, hcan => by
    have hlist := mapM_ofJson_toJsonList items
      (fun x hx ↦ ofJson_toJson_raw x (isCanonical_of_mem_list hcan hx))
    have heq : (JsonValRaw.arr items).toJson = Json.arr (JsonValRaw.toJsonList items).toArray := rfl
    rw [heq, JsonValRaw.ofJson, JsonValRaw.mapListM_eq_mapM]
    simp only [Except.map]
    rw [hlist]
  | .obj fields, hcan => by
    simp only [JsonValRaw.isCanonical, Bool.and_eq_true] at hcan
    have hkeys : (JsonValRaw.toJsonEntries fields).map Prod.fst = fields.map Prod.fst :=
      JsonValRaw.toJsonEntries_keys fields
    let jm : JsonMap Json := ⟨JsonValRaw.toJsonEntries fields,
      hkeys ▸ (JsonMap.isStrictSorted_eq_true_iff fields).mp hcan.1⟩
    let fm : JsonMap JsonValRaw := ⟨fields, (JsonMap.isStrictSorted_eq_true_iff fields).mp hcan.1⟩
    have hwf : (JsonMap.toTreeMap jm).WF := JsonMap.toTreeMap_wf jm
    have hdecAll : ∀ (xs : List (String × Json)),
        (∀ p ∈ xs, p ∈ (JsonMap.toTreeMap jm).toList) →
        ∃ ys, xs.mapM (fun p ↦ (JsonValRaw.ofJson p.2).map (p.1, ·)) = .ok ys ∧
          ys.map Prod.fst = xs.map Prod.fst ∧
          ∀ q, q ∈ ys ↔ ∃ p ∈ xs, q.1 = p.1 ∧ JsonValRaw.ofJson p.2 = .ok q.2 := by
      intro xs hsub
      induction xs with
      | nil => exact ⟨[], rfl, rfl, by simp⟩
      | cons p rest ih =>
        have hget := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mp
          (hsub p List.mem_cons_self)
        have hpin : p ∈ jm.entries :=
          (JsonMap.get?_eq_some_iff_mem jm p.1 p.2).mp (by simpa using hget)
        obtain ⟨rv, hrvCan, _, hp2⟩ := mem_toJsonEntries_exists hcan.2 hpin
        have hok : JsonValRaw.ofJson p.2 = .ok rv := hp2 ▸ ofJson_toJson_raw rv hrvCan
        obtain ⟨ys, hys, hysKeys, hysMem⟩ := ih (fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq))
        refine ⟨(p.1, rv) :: ys, ?_, by simp [hysKeys], fun q ↦ ?_⟩
        · rw [List.mapM_cons, hok]
          simp only [Except.map, bind, Except.bind, pure, Except.pure] at hys ⊢
          rw [hys]
        · simp only [List.mem_cons, hysMem]
          constructor
          · rintro (rfl | ⟨r, hr, hk, hd⟩)
            · exact ⟨p, Or.inl rfl, rfl, hok⟩
            · exact ⟨r, Or.inr hr, hk, hd⟩
          · rintro ⟨r, rfl | hr, hk, hd⟩
            · rw [hok] at hd; cases hd; exact Or.inl (Prod.ext hk rfl)
            · exact Or.inr ⟨r, hr, hk, hd⟩
    obtain ⟨ys, hys, hysKeys, hysMem⟩ := hdecAll (JsonMap.toTreeMap jm).toList (fun _ h ↦ h)
    have hysNd : (ys.map Prod.fst).Nodup := hysKeys ▸ JsonMap.nodup_keys_of_treeMap_wf hwf
    have heqMap : JsonMap.ofList ys = fm := by
      apply JsonMap.ext_get?
      intro k
      rw [JsonMap.get?_ofList_nodup hysNd k]
      cases hget : JsonMap.listGet? k ys with
      | some rv =>
        obtain ⟨p, hpMem, hpk, hpd⟩ :=
          (hysMem (k, rv)).mp (JsonMap.listGet?_eq_some_imp_mem k rv hget)
        have hpg : jm.get? p.1 = some p.2 := by
          have := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mp hpMem
          simpa using this
        have hpin := (JsonMap.get?_eq_some_iff_mem jm p.1 p.2).mp hpg
        obtain ⟨rv', hrv'Can, hrv'Mem, hp2'⟩ := mem_toJsonEntries_exists hcan.2 hpin
        have hok' : JsonValRaw.ofJson p.2 = .ok rv' := hp2' ▸ ofJson_toJson_raw rv' hrv'Can
        rw [hok'] at hpd; cases hpd
        have hkmem : (k, rv) ∈ fields := by
          have : p.1 = k := hpk.symm
          rwa [this] at hrv'Mem
        exact ((JsonMap.get?_eq_some_iff_mem fm k rv).mpr hkmem).symm
      | none =>
        cases hfm : fm.get? k with
        | none => rfl
        | some rv =>
          have hmemF : (k, rv) ∈ fields := (JsonMap.get?_eq_some_iff_mem fm k rv).mp hfm
          have hmemJ : (k, rv.toJson) ∈ jm.entries := mem_of_mem_toJsonEntries hmemF
          have hgetJ : (JsonMap.toTreeMap jm)[k]? = some rv.toJson := by
            simpa using (JsonMap.get?_eq_some_iff_mem jm k rv.toJson).mpr hmemJ
          have hmemT := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mpr hgetJ
          have hrvCan := isCanonical_of_mem_entries hcan.2 hmemF
          have hmemY : (k, rv) ∈ ys :=
            (hysMem (k, rv)).mpr ⟨(k, rv.toJson), hmemT, rfl, ofJson_toJson_raw rv hrvCan⟩
          obtain ⟨w, hw⟩ := JsonMap.mem_imp_exists_listGet? k rv hmemY
          rw [hget] at hw; cases hw
    rw [JsonValRaw.toJson, JsonValRaw.ofJson.eq_def]
    simp only [JsonValRaw.mapListM_eq_mapM]
    change (List.mapM (fun p ↦ (JsonValRaw.ofJson p.2).map (p.1, ·))
      (JsonMap.toTreeMap jm).toList).map
      (fun es ↦ JsonValRaw.obj (JsonMap.ofList es).entries) = .ok (.obj fields)
    rw [hys]
    simp [Except.map, heqMap, fm]
termination_by v _ => sizeOf v
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ‹_›) (by omega)
  · have h := List.sizeOf_lt_of_mem ‹(_, _) ∈ fields›
    have hs : sizeOf (p.1, rv) = 1 + sizeOf p.1 + sizeOf rv := Prod.mk.sizeOf_spec ..
    omega
  · have h := List.sizeOf_lt_of_mem ‹(_, _) ∈ fields›
    have hs : sizeOf (k, rv) = 1 + sizeOf k + sizeOf rv := Prod.mk.sizeOf_spec ..
    omega
  · have h := List.sizeOf_lt_of_mem ‹(_, _) ∈ fields›
    have hs : sizeOf ((p.1, p.2).1, rv') = 1 + sizeOf (p.1, p.2).1 + sizeOf rv' :=
      Prod.mk.sizeOf_spec ..
    omega

/-- Kernel-verified JSON round-trip for every canonical `JsonVal`. -/
@[simp]
theorem ofJson_toJson (v : JsonVal) : ofJson v.toJson = .ok v := by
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
    | .record fs =>
      decide ((fs.map Prod.fst).Pairwise (· ≠ ·)) && RecSchema.WFEntries scope fs
    | .tagged vs =>
      decide ((vs.map Prod.fst).Pairwise (· ≠ ·)) && RecSchema.WFEntries scope vs
    | .ref name => scope.contains name
    | .recDef root defs =>
      let names := defs.map Prod.fst
      let scope' := names ++ scope
      decide (names.Pairwise (· ≠ ·)) && scope'.contains root && RecSchema.WFEntries scope' defs

  /-- Check `RecSchema.WFWith` across a list of named entries. -/
  def RecSchema.WFEntries (scope : List String) : List (String × RecSchema) → Bool
    | [] => true
    | (_, s) :: rest => s.WFWith scope && RecSchema.WFEntries scope rest
end

/-- Closed well-formedness check for a top-level `RecSchema` (empty initial `$defs` scope). -/
def RecSchema.WF (r : RecSchema) : Bool := r.WFWith []

mutual
  /-- Computable decidable equality for `RecSchema`. -/
  def RecSchema.decEq : (a b : RecSchema) → Decidable (a = b)
    | .any, .any => .isTrue rfl
    | .scalar a, .scalar b =>
      match _root_.decEq a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (RecSchema.scalar.inj heq))
    | .option a, .option b =>
      match RecSchema.decEq a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (RecSchema.option.inj heq))
    | .array a, .array b =>
      match RecSchema.decEq a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (RecSchema.array.inj heq))
    | .dict a, .dict b =>
      match RecSchema.decEq a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (RecSchema.dict.inj heq))
    | .record a, .record b =>
      match RecSchema.decEqEntries a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (RecSchema.record.inj heq))
    | .tagged a, .tagged b =>
      match RecSchema.decEqEntries a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (RecSchema.tagged.inj heq))
    | .ref a, .ref b =>
      match _root_.decEq a b with
      | .isTrue h => .isTrue (h ▸ rfl)
      | .isFalse h => .isFalse (fun heq ↦ h (RecSchema.ref.inj heq))
    | .recDef r₁ d₁, .recDef r₂ d₂ =>
      match _root_.decEq r₁ r₂, RecSchema.decEqEntries d₁ d₂ with
      | .isTrue hr, .isTrue hd => .isTrue (hr ▸ hd ▸ rfl)
      | .isFalse hr, _ => .isFalse (fun heq ↦ hr (RecSchema.recDef.inj heq).1)
      | _, .isFalse hd => .isFalse (fun heq ↦ hd (RecSchema.recDef.inj heq).2)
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
    | .recDef _ _, .ref _ =>
      .isFalse (fun h ↦ by cases h)

  /-- Computable decidable equality for `List (String × RecSchema)`. -/
  def RecSchema.decEqEntries (a b : List (String × RecSchema)) : Decidable (a = b) :=
    match a, b with
    | [], [] => .isTrue rfl
    | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      match _root_.decEq k₁ k₂, RecSchema.decEq v₁ v₂, RecSchema.decEqEntries xs ys with
      | .isTrue hk, .isTrue hv, .isTrue hxs => .isTrue (hk ▸ hv ▸ hxs ▸ rfl)
      | .isFalse hk, _, _ => .isFalse (fun h ↦ hk (congrArg Prod.fst (List.cons.inj h).1))
      | _, .isFalse hv, _ => .isFalse (fun h ↦ hv (congrArg Prod.snd (List.cons.inj h).1))
      | _, _, .isFalse hxs => .isFalse (fun h ↦ hxs (List.cons.inj h).2)
    | [], _ :: _ => .isFalse (fun h ↦ by cases h)
    | _ :: _, [] => .isFalse (fun h ↦ by cases h)
end

instance : DecidableEq RecSchema := RecSchema.decEq

end PolyFunServer.Schema
