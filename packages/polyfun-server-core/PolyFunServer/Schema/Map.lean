module

public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.TreeMap.Raw.Lemmas
public import Std.Data.TreeMap.Raw.WF

/-!
# Canonical key-sorted maps (`JsonMap`)

Defines `JsonMap α`: an association list strictly sorted ascending by `compare` on `String`
keys. Strict ordering yields:

* Canonical structural equality (`JsonMap.ext` and `DecidableEq`).
* Extensionality by key lookup (`JsonMap.ext_get?`).
* Exact round-tripping with `Lean.Json.obj` (`Std.TreeMap.Raw String Json compare`) and
  `Std.HashMap String α`.
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

/-- Strict ordering relation on `String` keys induced by `compare`. -/
abbrev strLt (a b : String) : Prop := compare a b = .lt

/-- Transitivity of `strLt`. -/
theorem strLt_trans {a b c : String} (h1 : strLt a b) (h2 : strLt b c) : strLt a c := by
  have hle1 : (compare a b).isLE := by simp [strLt] at h1; simp [h1]
  have hle2 : (compare b c).isLE := by simp [strLt] at h2; simp [h2]
  have hle3 : (compare a c).isLE := Std.TransCmp.isLE_trans hle1 hle2
  cases hc : compare a c with
  | lt => exact hc
  | eq =>
    have heq : a = c := Std.LawfulEqCmp.eq_of_compare hc
    subst heq
    have hsw := Std.OrientedCmp.eq_swap (cmp := compare) (a := a) (b := b)
    rw [h2] at hsw
    rw [h1] at hsw
    cases hsw
  | gt =>
    rw [hc] at hle3
    cases hle3

/-- Irreflexivity of `strLt`. -/
theorem strLt_irrefl (a : String) : ¬strLt a a := by
  simp [strLt]

/-- Asymmetry of `strLt`. -/
theorem strLt_asymm {a b : String} (h : strLt a b) : ¬strLt b a := by
  intro h2
  have hsw := Std.OrientedCmp.eq_swap (cmp := compare) (a := a) (b := b)
  rw [h2] at hsw
  simp only [strLt] at h
  rw [h] at hsw
  cases hsw

/-- Trichotomy equality for `strLt`. -/
theorem strLt_eq_of_not_lt {a b : String} (h1 : ¬strLt a b) (h2 : ¬strLt b a) : a = b := by
  cases hc : compare a b with
  | lt => exact absurd hc h1
  | eq => exact Std.LawfulEqCmp.eq_of_compare hc
  | gt =>
    have hsw := Std.OrientedCmp.eq_swap (cmp := compare) (a := b) (b := a)
    rw [hc] at hsw
    exact absurd hsw h2

/-- Canonical key-sorted association map (`entries` strictly ascending by `compare`). -/
structure JsonMap (α : Type) where
  /-- Key-value pairs in strictly ascending lexicographic key order. -/
  entries : List (String × α)
  /-- Strict ordering invariant guaranteeing uniqueness and canonical representation. -/
  sorted : (entries.map Prod.fst).Pairwise strLt

namespace JsonMap

/-- Two `JsonMap`s are equal iff their canonical `entries` lists are equal. -/
@[ext]
theorem ext {α : Type} {m₁ m₂ : JsonMap α} (h : m₁.entries = m₂.entries) : m₁ = m₂ := by
  cases m₁; cases m₂; simp_all

/-- Computable decidable equality for `JsonMap`. -/
def decEq {α : Type} [DecidableEq α] : DecidableEq (JsonMap α) := fun m₁ m₂ ↦
  if h : m₁.entries = m₂.entries then .isTrue (ext h)
  else .isFalse (fun heq ↦ h (congrArg JsonMap.entries heq))

instance {α : Type} [DecidableEq α] : DecidableEq (JsonMap α) := decEq

instance {α : Type} [Repr α] : Repr (JsonMap α) where
  reprPrec m p := reprPrec m.entries p

instance {α : Type} : Inhabited (JsonMap α) := ⟨⟨[], List.Pairwise.nil⟩⟩

/-- The empty `JsonMap`. -/
def empty {α : Type} : JsonMap α :=
  ⟨[], List.Pairwise.nil⟩

/-- Look up `k` in an association list. -/
def listGet? {α : Type} (k : String) : List (String × α) → Option α
  | [] => none
  | (k', v) :: rest => if k = k' then some v else listGet? k rest

/-- Look up key `k` in `m`. -/
def get? {α : Type} (m : JsonMap α) (k : String) : Option α :=
  listGet? k m.entries

/-- Return the canonical sorted list of `(key, value)` pairs. -/
def toList {α : Type} (m : JsonMap α) : List (String × α) :=
  m.entries

/-- Insert `(k, v)` into a raw sorted association list, replacing any existing entry for `k`. -/
def listInsert {α : Type} (k : String) (v : α) : List (String × α) → List (String × α)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    match compare k k' with
    | .lt => (k, v) :: (k', v') :: rest
    | .eq => (k, v) :: rest
    | .gt => (k', v') :: listInsert k v rest

/-- Keys present after `listInsert`. -/
theorem mem_fst_listInsert {α : Type} (k : String) (v : α) :
    ∀ (xs : List (String × α)) (x : String),
      x ∈ (listInsert k v xs).map Prod.fst ↔ x = k ∨ x ∈ xs.map Prod.fst
  | [], _ => by simp [listInsert]
  | (k', v') :: rest, x => by
    unfold listInsert
    cases hc : compare k k' with
    | lt => simp [List.mem_cons]
    | eq =>
      have hk : k = k' := Std.LawfulEqCmp.eq_of_compare hc
      subst hk
      simp [List.mem_cons]
    | gt =>
      simp only [List.map_cons, List.mem_cons, mem_fst_listInsert k v rest x, or_left_comm]

/-- `listInsert` preserves strict key ordering. -/
theorem pairwise_listInsert {α : Type} (k : String) (v : α) :
    ∀ (xs : List (String × α)),
      (xs.map Prod.fst).Pairwise strLt →
      ((listInsert k v xs).map Prod.fst).Pairwise strLt
  | [], _ => by simp [listInsert]
  | (k', v') :: rest, hs => by
    simp only [List.map_cons, List.pairwise_cons] at hs
    unfold listInsert
    cases hc : compare k k' with
    | lt =>
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, hs.1, hs.2⟩
      simp only [List.mem_cons] at hx
      exact hx.elim (fun h ↦ h ▸ hc) (fun h ↦ strLt_trans hc (hs.1 x h))
    | eq =>
      have hk : k = k' := Std.LawfulEqCmp.eq_of_compare hc
      subst hk
      simpa only [List.map_cons, List.pairwise_cons] using hs
    | gt =>
      have hlt : strLt k' k := by
        have hsw := Std.OrientedCmp.eq_swap (cmp := compare) (a := k') (b := k)
        rw [hc] at hsw
        exact hsw
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, pairwise_listInsert k v rest hs.2⟩
      rw [mem_fst_listInsert] at hx
      exact hx.elim (fun h ↦ h ▸ hlt) (hs.1 x)

/-- Insert `(k, v)` into `m`, overwriting any previous value for `k`. -/
def insert {α : Type} (m : JsonMap α) (k : String) (v : α) : JsonMap α :=
  ⟨listInsert k v m.entries, pairwise_listInsert k v m.entries m.sorted⟩

/-- Build a canonical `JsonMap` from an arbitrary list (later duplicate keys win). -/
def ofList {α : Type} (xs : List (String × α)) : JsonMap α :=
  xs.foldl (fun acc p ↦ acc.insert p.1 p.2) empty

/-- Convert a `JsonMap` to a `Std.HashMap`. -/
def toHashMap {α : Type} (m : JsonMap α) : Std.HashMap String α :=
  m.entries.foldl (fun acc p ↦ acc.insert p.1 p.2)
    (Std.HashMap.emptyWithCapacity m.entries.length)

/-- Convert a `Std.HashMap` to a canonical `JsonMap`. -/
def ofHashMap {α : Type} (hm : Std.HashMap String α) : JsonMap α :=
  ofList hm.toList

/-- Map a function over all values while preserving the canonical key ordering. -/
def map {α β : Type} (f : α → β) (m : JsonMap α) : JsonMap β where
  entries := m.entries.map fun p ↦ (p.1, f p.2)
  sorted := by
    have hmap : ((m.entries.map fun p ↦ (p.1, f p.2)).map Prod.fst) = m.entries.map Prod.fst := by
      simp [List.map_map, Function.comp]
    exact hmap ▸ m.sorted

/-- Helper mapping a monadic action over a list of `(key, value)` pairs while preserving keys. -/
def mapEntriesM {α β : Type} {m : Type → Type} [Monad m] (f : α → m β) :
    List (String × α) → m (List (String × β))
  | [] => pure []
  | (k, v) :: rest => do
    let v' ← f v
    let rest' ← mapEntriesM f rest
    pure ((k, v') :: rest')

/-- `mapEntriesM` preserves the list of keys. -/
theorem mapEntriesM_keys {α β ε : Type} (f : α → Except ε β) :
    ∀ {xs : List (String × α)} {ys : List (String × β)},
      mapEntriesM f xs = .ok ys → ys.map Prod.fst = xs.map Prod.fst
  | [], ys, h => by
    simp [mapEntriesM, pure, Except.pure] at h
    subst h; rfl
  | (k, v) :: rest, ys, h => by
    simp only [mapEntriesM, bind, Except.bind, pure, Except.pure] at h
    cases hf : f v with
    | error e => simp [hf] at h
    | ok v' =>
      simp only [hf] at h
      cases hr : mapEntriesM f rest with
      | error e => simp [hr] at h
      | ok rest' =>
        simp only [hr, Except.ok.injEq] at h
        subst h
        simp [mapEntriesM_keys f hr]

/-- Map a fallible `Except` function over all values, preserving the sorted key invariant. -/
def mapM {α β ε : Type} (f : α → Except ε β) (mp : JsonMap α) : Except ε (JsonMap β) :=
  match h : mapEntriesM f mp.entries with
  | .error e => .error e
  | .ok entries' => .ok ⟨entries', (mapEntriesM_keys f h).symm ▸ mp.sorted⟩

/-- Mapping `f` then `g` recovers the original `JsonMap` when `g (f v) = .ok v`. -/
theorem mapM_map_ok {α β ε : Type} (f : α → β) (g : β → Except ε α)
    (mp : JsonMap α) (h : ∀ v, g (f v) = .ok v) :
    (mp.map f).mapM g = .ok mp := by
  have hloop : ∀ (xs : List (String × α)),
      mapEntriesM g (xs.map fun p ↦ (p.1, f p.2)) = .ok xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      simp [mapEntriesM, h p.2, ih, bind, Except.bind, pure, Except.pure]
  unfold mapM map
  split
  · rename_i e he; rw [hloop mp.entries] at he; cases he
  · rename_i es hes
    rw [hloop mp.entries] at hes
    cases hes
    rfl

/-! ## Lookup, insertion, and extensionality lemmas -/

private theorem listGet?_eq_none_of_not_mem {α : Type} (k : String) :
    ∀ {xs : List (String × α)}, k ∉ xs.map Prod.fst → listGet? k xs = none
  | [], _ => rfl
  | (k', _) :: rest, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [listGet?, h.1, listGet?_eq_none_of_not_mem k h.2]

/-- If `listGet? k xs = some v`, then `(k, v) ∈ xs`. -/
theorem listGet?_eq_some_imp_mem {α : Type} (k : String) (v : α) :
    ∀ {xs : List (String × α)}, listGet? k xs = some v → (k, v) ∈ xs
  | [], h => by cases h
  | (kh, vh) :: rest, h => by
    simp only [listGet?] at h
    by_cases hk : k = kh
    · subst hk; simp at h; subst h; simp
    · simp [hk] at h; exact List.mem_cons_of_mem _ (listGet?_eq_some_imp_mem k v h)

/-- If `(k, v) ∈ xs`, then `listGet? k xs` returns `some w` for some entry value `w`. -/
theorem mem_imp_exists_listGet? {α : Type} (k : String) (v : α) :
    ∀ {xs : List (String × α)}, (k, v) ∈ xs → ∃ w, listGet? k xs = some w
  | [], h => by cases h
  | (kh, vh) :: rest, h => by
    rcases List.mem_cons.mp h with heq | hrest
    · cases heq; exact ⟨v, by simp [listGet?]⟩
    · by_cases hk : k = kh
      · exact ⟨vh, by simp [listGet?, hk]⟩
      · obtain ⟨w, hw⟩ := mem_imp_exists_listGet? k v hrest
        exact ⟨w, by simp [listGet?, hk, hw]⟩

/-- Lookup after `listInsert` returns `some v` for the inserted key and leaves others unchanged. -/
theorem listGet?_listInsert {α : Type} (k k' : String) (v : α) :
    ∀ (xs : List (String × α)),
      listGet? k' (listInsert k v xs) = if k' = k then some v else listGet? k' xs
  | [] => by simp [listInsert, listGet?]
  | (kh, vh) :: rest => by
    unfold listInsert
    cases hc : compare k kh with
    | lt => simp [listGet?]
    | eq =>
      have hk : k = kh := Std.LawfulEqCmp.eq_of_compare hc
      subst hk
      simp only [listGet?]
      by_cases h1 : k' = k <;> simp [h1]
    | gt =>
      simp only [listGet?]
      by_cases h1 : k' = kh
      · subst h1
        have hne : k' ≠ k := fun heq ↦ by subst heq; simp at hc
        simp [hne]
      · simp [h1, listGet?_listInsert k k' v rest]

/-- Lookup after `JsonMap.insert`. -/
@[simp]
theorem get?_insert {α : Type} (m : JsonMap α) (k k' : String) (v : α) :
    (m.insert k v).get? k' = if k' = k then some v else m.get? k' :=
  listGet?_listInsert k k' v m.entries

/-- Lookup in a `JsonMap` characterizes membership in `entries`. -/
theorem get?_eq_some_iff_mem {α : Type} (m : JsonMap α) (k : String) (v : α) :
    m.get? k = some v ↔ (k, v) ∈ m.entries := by
  have go : ∀ (xs : List (String × α)),
      (xs.map Prod.fst).Pairwise strLt → (listGet? k xs = some v ↔ (k, v) ∈ xs) := by
    intro xs h
    induction xs with
    | nil => simp [listGet?]
    | cons p rest ih =>
      rcases p with ⟨kh, vh⟩
      simp only [List.map_cons, List.pairwise_cons] at h
      have ih' := ih h.2
      simp only [listGet?, List.mem_cons]
      by_cases hk : k = kh
      · subst hk
        have hnot : k ∉ rest.map Prod.fst := fun hm ↦ strLt_irrefl k (h.1 k hm)
        have hnone : ∀ w, (k, w) ∉ rest := fun w hw ↦
          hnot (List.mem_map_of_mem (f := Prod.fst) hw)
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, hnone, or_false]
        exact ⟨Eq.symm, Eq.symm⟩
      · simp only [↓reduceIte, hk, ih', Prod.mk.injEq, false_and, false_or]
  exact go m.entries m.sorted

/-- Two strictly `compare`-sorted association lists with identical `listGet?` are equal. -/
private theorem list_ext_get? {α : Type} :
    ∀ {xs ys : List (String × α)},
      (xs.map Prod.fst).Pairwise strLt →
      (ys.map Prod.fst).Pairwise strLt →
      (∀ k, listGet? k xs = listGet? k ys) →
      xs = ys
  | [], [], _, _, _ => rfl
  | [], (k, _) :: _, _, _, h => by
    have := h k; simp [listGet?] at this
  | (k, _) :: _, [], _, _, h => by
    have := h k; simp [listGet?] at this
  | (k₁, v₁) :: xs, (k₂, v₂) :: ys, hxs, hys, h => by
    simp only [List.map_cons, List.pairwise_cons] at hxs hys
    have hk12 : k₁ = k₂ := by
      apply strLt_eq_of_not_lt
      · intro hlt
        have := h k₁
        have hnot : k₁ ∉ ((k₂, v₂) :: ys).map Prod.fst := by
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨fun heq ↦ strLt_irrefl k₁ (heq ▸ hlt),
            fun hm ↦ strLt_asymm hlt (hys.1 k₁ hm)⟩
        rw [listGet?_eq_none_of_not_mem k₁ hnot] at this
        simp [listGet?] at this
      · intro hlt
        have := h k₂
        have hnot : k₂ ∉ ((k₁, v₁) :: xs).map Prod.fst := by
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨fun heq ↦ strLt_irrefl k₂ (heq ▸ hlt),
            fun hm ↦ strLt_asymm hlt (hxs.1 k₂ hm)⟩
        rw [listGet?_eq_none_of_not_mem k₂ hnot] at this
        simp [listGet?] at this
    subst hk12
    have hv : v₁ = v₂ := by
      have := h k₁; simpa [listGet?] using this
    subst hv
    have hrest : ∀ k, listGet? k xs = listGet? k ys := by
      intro k
      by_cases hk : k = k₁
      · subst hk
        have hx : k ∉ xs.map Prod.fst := fun hm ↦ strLt_irrefl k (hxs.1 k hm)
        have hy : k ∉ ys.map Prod.fst := fun hm ↦ strLt_irrefl k (hys.1 k hm)
        rw [listGet?_eq_none_of_not_mem k hx, listGet?_eq_none_of_not_mem k hy]
      · have := h k; simpa [listGet?, hk] using this
    exact congrArg ((k₁, v₁) :: ·) (list_ext_get? hxs.2 hys.2 hrest)

/-- Extensionality for `JsonMap` via key lookup. -/
theorem ext_get? {α : Type} {m₁ m₂ : JsonMap α} (h : ∀ k, m₁.get? k = m₂.get? k) : m₁ = m₂ :=
  ext (list_ext_get? m₁.sorted m₂.sorted h)

/-- For a key-unique list `xs`, `foldl insert` maps `k` to `listGet? k xs` (falling back to `m`). -/
theorem get?_foldl_insert_nodup {α : Type} :
    ∀ (xs : List (String × α)) (m : JsonMap α) (k : String),
      (xs.map Prod.fst).Nodup →
      (xs.foldl (fun acc p ↦ acc.insert p.1 p.2) m).get? k =
        match listGet? k xs with
        | some v => some v
        | none => m.get? k
  | [], _, _, _ => rfl
  | (kh, vh) :: rest, m, k, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, get?_foldl_insert_nodup rest (m.insert kh vh) k hnd.2]
    by_cases hk : k = kh
    · subst hk
      rw [listGet?_eq_none_of_not_mem k hnd.1]
      simp [listGet?]
    · simp [listGet?, hk]

/-- Inserting a `JsonMap`'s entries into a `Std.TreeMap.Raw` recovers the exact same lookup. -/
def toTreeMap (m : JsonMap Json) : Std.TreeMap.Raw String Json compare :=
  m.entries.foldr (fun p acc ↦ acc.insert p.1 p.2) Std.TreeMap.Raw.empty

/-- Decode a `Std.TreeMap.Raw String Json compare` into a canonical `JsonMap Json`. -/
def ofTreeMap (tree : Std.TreeMap.Raw String Json compare) : JsonMap Json :=
  ofList tree.toList

private theorem toTreeMap_wf_list :
    ∀ (xs : List (String × Json)),
      (xs.foldr (fun p acc ↦ acc.insert p.1 p.2)
        (Std.TreeMap.Raw.empty : Std.TreeMap.Raw String Json compare)).WF
  | [] => Std.TreeMap.Raw.WF.empty
  | _ :: rest => Std.TreeMap.Raw.WF.insert (toTreeMap_wf_list rest)

private theorem toTreeMap_getElem?_list :
    ∀ (xs : List (String × Json)) (k : String),
      (xs.foldr (fun p acc ↦ acc.insert p.1 p.2)
        (Std.TreeMap.Raw.empty : Std.TreeMap.Raw String Json compare))[k]? =
      listGet? k xs
  | [], _ => by simp [listGet?]
  | (kh, vh) :: rest, k => by
    simp only [List.foldr_cons, listGet?]
    rw [Std.TreeMap.Raw.getElem?_insert (toTreeMap_wf_list rest)]
    by_cases hk : k = kh
    · subst hk; simp
    · have hne : compare kh k ≠ .eq := fun hc ↦ hk (Std.LawfulEqCmp.eq_of_compare hc).symm
      simp only [hk, ↓reduceIte, hne]
      exact toTreeMap_getElem?_list rest k

/-- `toTreeMap` always satisfies `Std.TreeMap.Raw.WF`. -/
theorem toTreeMap_wf (m : JsonMap Json) : (toTreeMap m).WF :=
  toTreeMap_wf_list m.entries

/-- Lookup in `toTreeMap` matches `JsonMap.get?`. -/
@[simp]
theorem toTreeMap_getElem? (m : JsonMap Json) (k : String) :
    (toTreeMap m)[k]? = m.get? k :=
  toTreeMap_getElem?_list m.entries k

/-- Key uniqueness for `Std.TreeMap.Raw.toList`. -/
theorem nodup_keys_of_treeMap_wf {tree : Std.TreeMap.Raw String Json compare}
    (hwf : tree.WF) : (tree.toList.map Prod.fst).Nodup :=
  List.pairwise_map.mpr
    ((Std.TreeMap.Raw.distinct_keys_toList hwf).imp fun {a b} hne heq ↦
      hne (by simp [heq]))

/-- Lookup in `ofList xs` equals `listGet? k xs` when `xs` has distinct keys. -/
theorem get?_ofList_nodup {α : Type} {xs : List (String × α)}
    (hnd : (xs.map Prod.fst).Nodup) (k : String) :
    (ofList xs).get? k = listGet? k xs := by
  unfold ofList
  rw [get?_foldl_insert_nodup xs empty k hnd]
  change (match listGet? k xs with | some v => some v | none => none) = listGet? k xs
  cases listGet? k xs <;> rfl

private theorem nodup_keys_of_pairwise {α : Type} {xs : List (String × α)}
    (h : (xs.map Prod.fst).Pairwise strLt) : (xs.map Prod.fst).Nodup :=
  List.Pairwise.imp (R := strLt) (S := (· ≠ ·))
    (fun {a _} hlt heq ↦ strLt_irrefl a (heq ▸ hlt)) h

/-- Round-trip identity: `ofTreeMap (toTreeMap m) = m`. -/
@[simp]
theorem ofTreeMap_toTreeMap (m : JsonMap Json) : ofTreeMap (toTreeMap m) = m := by
  apply ext_get?
  intro k
  unfold ofTreeMap ofList
  have hwf : (toTreeMap m).WF := toTreeMap_wf_list m.entries
  rw [get?_foldl_insert_nodup (toTreeMap m).toList empty k (nodup_keys_of_treeMap_wf hwf)]
  cases hl : listGet? k (toTreeMap m).toList with
  | some v =>
    have hmem := listGet?_eq_some_imp_mem k v hl
    have hget := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mp hmem
    rw [toTreeMap, toTreeMap_getElem?_list] at hget
    exact hget.symm
  | none =>
    cases hm : m.get? k with
    | none => rfl
    | some v =>
      have hget : (toTreeMap m)[k]? = some v := by
        rw [toTreeMap, toTreeMap_getElem?_list]; exact hm
      have hmem := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).mpr hget
      obtain ⟨w, hw⟩ := mem_imp_exists_listGet? k v hmem
      rw [hl] at hw; cases hw

/-- Round-trip identity: `ofList m.entries = m`. -/
@[simp]
theorem ofList_entries {α : Type} (m : JsonMap α) : ofList m.entries = m := by
  apply ext_get?
  intro k
  unfold ofList
  rw [get?_foldl_insert_nodup m.entries empty k (nodup_keys_of_pairwise m.sorted)]
  change (match m.get? k with | some v => some v | none => none) = m.get? k
  cases m.get? k <;> rfl

private theorem foldl_insert_hashMap_getElem? {α : Type} :
    ∀ (xs : List (String × α)) (hm : Std.HashMap String α) (key : String),
      (xs.foldl (fun acc p ↦ acc.insert p.1 p.2) hm)[key]? =
        match xs.reverse.find? (fun p ↦ p.1 == key) with
        | some p => some p.2
        | none => hm[key]?
  | [], _, _ => by simp
  | (kh, vh) :: rest, hm, key => by
    simp only [List.foldl_cons, List.reverse_cons, List.find?_append,
      foldl_insert_hashMap_getElem? rest (hm.insert kh vh) key]
    cases rest.reverse.find? (fun p ↦ p.1 == key) with
    | some _ => simp
    | none =>
      simp only [List.find?_cons, List.find?_nil]
      by_cases hk : kh = key
      · subst hk; simp
      · have hb : (kh == key) = false := by simp [hk]
        simp [hb, Std.HashMap.getElem?_insert]

private theorem find?_reverse_nodup_eq_listGet? {α : Type} :
    ∀ (xs : List (String × α)) (k : String),
      (xs.map Prod.fst).Nodup →
      (xs.reverse.find? (fun p ↦ p.1 == k)).map Prod.snd = listGet? k xs
  | [], _, _ => by simp [listGet?]
  | (kh, vh) :: rest, k, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.reverse_cons, List.find?_append, listGet?]
    cases hrf : rest.reverse.find? (fun p ↦ p.1 == k) with
    | some q =>
      have hqmem : q ∈ rest := by
        simpa using List.mem_of_find?_eq_some hrf
      have hqkey : q.1 = k := by
        have := List.find?_some hrf
        exact eq_of_beq this
      have hne : k ≠ kh := fun heq ↦
        hnd.1 (heq ▸ hqkey ▸ List.mem_map_of_mem (f := Prod.fst) hqmem)
      simp only [hne, ↓reduceIte]
      simpa [hrf] using find?_reverse_nodup_eq_listGet? rest k hnd.2
    | none =>
      simp only [List.find?_cons, List.find?_nil]
      by_cases hk : k = kh
      · subst hk; simp
      · have hb : (kh == k) = false := by simp [Ne.symm hk]
        simp only [hb, ↓reduceIte, hk]
        simpa [hrf] using find?_reverse_nodup_eq_listGet? rest k hnd.2

/-- Converting a `JsonMap` to `Std.HashMap` and back recovers the exact `JsonMap`. -/
theorem get?_ofHashMap_toHashMap {α : Type} (m : JsonMap α) (k : String) :
    (ofHashMap m.toHashMap).get? k = m.get? k := by
  have hgetHm : m.toHashMap[k]? = m.get? k := by
    unfold toHashMap get?
    rw [foldl_insert_hashMap_getElem? m.entries _ k]
    have hf := find?_reverse_nodup_eq_listGet? m.entries k (nodup_keys_of_pairwise m.sorted)
    cases hrf : m.entries.reverse.find? (fun p ↦ p.1 == k) with
    | some q => simpa [hrf] using hf
    | none =>
      simp only [hrf, Option.map_none] at hf
      simpa [Std.HashMap.getElem?_emptyWithCapacity] using hf
  unfold ofHashMap ofList
  have hnd : (m.toHashMap.toList.map Prod.fst).Nodup :=
    List.pairwise_map.mpr
      (m.toHashMap.distinct_keys_toList.imp fun {a b} hne heq ↦ by simp [heq] at hne)
  rw [get?_foldl_insert_nodup m.toHashMap.toList empty k hnd]
  cases hl : listGet? k m.toHashMap.toList with
  | some v =>
    have hmem := listGet?_eq_some_imp_mem k v hl
    exact (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmem).symm.trans hgetHm
  | none =>
    cases hm : m.get? k with
    | none => rfl
    | some v =>
      have hmem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (hgetHm.trans hm)
      obtain ⟨w, hw⟩ := mem_imp_exists_listGet? k v hmem
      rw [hl] at hw; cases hw

/-- Round-trip identity: `ofHashMap (toHashMap m) = m`. -/
@[simp]
theorem ofHashMap_toHashMap {α : Type} (m : JsonMap α) : ofHashMap m.toHashMap = m :=
  ext_get? (get?_ofHashMap_toHashMap m)

/-- Check whether an association list's keys are strictly ascending under `compare`. -/
def isStrictSorted {α : Type} : List (String × α) → Bool
  | [] => true
  | [_] => true
  | (k₁, _) :: (k₂, v₂) :: rest =>
    (compare k₁ k₂ == .lt) && isStrictSorted ((k₂, v₂) :: rest)

/-- `isStrictSorted` decides `(xs.map Prod.fst).Pairwise strLt`. -/
theorem isStrictSorted_eq_true_iff {α : Type} :
    ∀ (xs : List (String × α)), isStrictSorted xs = true ↔ (xs.map Prod.fst).Pairwise strLt
  | [] => by simp [isStrictSorted]
  | [_] => by simp [isStrictSorted]
  | (k₁, _) :: (k₂, v₂) :: rest => by
    simp only [isStrictSorted, Bool.and_eq_true, beq_iff_eq,
      isStrictSorted_eq_true_iff ((k₂, v₂) :: rest), List.map_cons, List.pairwise_cons]
    constructor
    · rintro ⟨h12, h2rest, hrest⟩
      refine ⟨fun x hx ↦ ?_, h2rest, hrest⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h12
      · exact strLt_trans h12 (h2rest x hx')
    · rintro ⟨h1, h2rest, hrest⟩
      exact ⟨h1 k₂ List.mem_cons_self, h2rest, hrest⟩

/-- Validate that `xs` is strictly sorted by `compare` and wrap it as a `JsonMap`. -/
def ofSorted? {α : Type} (xs : List (String × α)) : Option (JsonMap α) :=
  if h : isStrictSorted xs = true then
    some ⟨xs, (isStrictSorted_eq_true_iff xs).mp h⟩
  else
    none

/-- `ofSorted?` always succeeds on the canonical entry list of an existing `JsonMap`. -/
@[simp]
theorem ofSorted?_entries {α : Type} (m : JsonMap α) :
    ofSorted? m.entries = some m := by
  have h : isStrictSorted m.entries = true := (isStrictSorted_eq_true_iff m.entries).mpr m.sorted
  simp [ofSorted?, h]

end JsonMap

end PolyFunServer.Schema
