module

public import Lean.Data.Json
public import Std.Data.ExtTreeMap
public import Std.Data.HashMap
public import Std.Data.TreeMap.Raw.Lemmas
public import Std.Data.TreeMap.Raw.WF

/-!
# Canonical key-sorted maps (`JsonMap`)

`JsonMap α` wraps `Std.ExtTreeMap String α compare`, giving `O(log n)` lookup and insertion,
extensionality by key lookup (`JsonMap.ext_get?`), strictly `compare`-sorted `toList` output, and
verified round-trips with `Lean.Json.obj` (`Std.TreeMap.Raw String Json compare`) and
`Std.HashMap String α`.
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

/-- Canonical string-keyed map backed by `Std.ExtTreeMap String α compare`. -/
structure JsonMap (α : Type) where
  /-- Underlying extensional ordered tree map. -/
  inner : Std.ExtTreeMap String α compare

namespace JsonMap

variable {α : Type}

/-- Two `JsonMap`s are equal iff their underlying tree maps are equal. -/
@[ext] theorem ext {m₁ m₂ : JsonMap α} (h : m₁.inner = m₂.inner) : m₁ = m₂ := by
  cases m₁; cases m₂; cases h; rfl

/-- Computable decidable equality comparing canonical sorted `toList` representations. -/
instance [DecidableEq α] : DecidableEq (JsonMap α) := fun m₁ m₂ ↦
  if h : m₁.inner.toList = m₂.inner.toList then
    .isTrue (ext (Std.ExtTreeMap.ext_toList (h ▸ List.Perm.refl _)))
  else
    .isFalse fun heq ↦ h (by cases heq; rfl)

instance [Repr α] : Repr (JsonMap α) where
  reprPrec m p := reprPrec m.inner.toList p

instance : Inhabited (JsonMap α) := ⟨⟨∅⟩⟩

/-- The empty `JsonMap`. -/
def empty : JsonMap α := ⟨∅⟩

/-- Look up key `k` in `m`. -/
def get? (m : JsonMap α) (k : String) : Option α := m.inner[k]?

/-- Extensionality by key lookup. -/
theorem ext_get? {m₁ m₂ : JsonMap α} (h : ∀ k, m₁.get? k = m₂.get? k) : m₁ = m₂ :=
  ext (Std.ExtTreeMap.ext_getElem? h)

/-- Insert `(k, v)` into `m`, overwriting any previous value for `k`. -/
def insert (m : JsonMap α) (k : String) (v : α) : JsonMap α := ⟨m.inner.insert k v⟩

/-- Canonical strictly `compare`-sorted list of `(key, value)` pairs. -/
def toList (m : JsonMap α) : List (String × α) := m.inner.toList

/-- Alias for `JsonMap.toList`. -/
abbrev entries (m : JsonMap α) : List (String × α) := m.toList

/-- Build a canonical `JsonMap` from an arbitrary list (later duplicate keys win). -/
def ofList (xs : List (String × α)) : JsonMap α := ⟨Std.ExtTreeMap.ofList xs compare⟩

/-- Convert a `JsonMap` to a `Std.HashMap`. -/
def toHashMap (m : JsonMap α) : Std.HashMap String α := Std.HashMap.ofList m.toList

/-- Convert a `Std.HashMap` to a canonical `JsonMap`. -/
def ofHashMap (hm : Std.HashMap String α) : JsonMap α := ofList hm.toList

/-- Convert a `JsonMap Json` to a `Std.TreeMap.Raw String Json compare`. -/
def toTreeMap (m : JsonMap Json) : Std.TreeMap.Raw String Json compare :=
  m.toList.foldr (fun p acc ↦ acc.insert p.1 p.2) Std.TreeMap.Raw.empty

/-- Convert a `Std.TreeMap.Raw String Json compare` to a canonical `JsonMap Json`. -/
def ofTreeMap (tree : Std.TreeMap.Raw String Json compare) : JsonMap Json := ofList tree.toList

/-- Map a pure function over all values while preserving keys. -/
def map {β : Type} (f : α → β) (m : JsonMap α) : JsonMap β := ⟨m.inner.map fun _ v ↦ f v⟩

/-- Map a fallible `Except` function over all values while preserving keys. -/
def mapM {β ε : Type} (f : α → Except ε β) (mp : JsonMap α) : Except ε (JsonMap β) :=
  (mp.toList.mapM fun p ↦ (f p.2).map (p.1, ·)).map ofList

/-- Check whether an association list's keys are strictly ascending under `compare`. -/
def isStrictSorted : List (String × α) → Bool
  | [] | [_] => true
  | (k₁, _) :: (k₂, v₂) :: rest =>
    (compare k₁ k₂ == .lt) && isStrictSorted ((k₂, v₂) :: rest)

private theorem distinct_toList (m : JsonMap α) :
    m.toList.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq) :=
  Std.ExtTreeMap.distinct_keys_toList

/-- If `xs.lookup k = some v`, then `(k, v) ∈ xs`. -/
theorem mem_of_lookup_eq_some {xs : List (String × α)} {k : String} {v : α}
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h; simp

/-- Two strictly `compare`-sorted association lists with identical membership are equal. -/
theorem eq_of_pairwise_lt_mem :
    ∀ {xs ys : List (String × α)},
      xs.Pairwise (fun a b ↦ compare a.1 b.1 = .lt) →
      ys.Pairwise (fun a b ↦ compare a.1 b.1 = .lt) →
      (∀ p, p ∈ xs ↔ p ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], p :: _, _, _, hm => by simpa using (hm p).mpr List.mem_cons_self
  | p :: _, [], _, _, hm => by simpa using (hm p).mp List.mem_cons_self
  | p :: xs, q :: ys, hxs, hys, hm => by
    rw [List.pairwise_cons] at hxs hys
    have hpq : p = q :=
      (List.mem_cons.mp ((hm p).mp List.mem_cons_self)).elim id fun hpy ↦
        (List.mem_cons.mp ((hm q).mpr List.mem_cons_self)).elim Eq.symm fun hqx ↦
          absurd (hxs.1 q hqx) (Std.OrientedCmp.not_lt_of_lt (hys.1 p hpy))
    subst hpq
    have hne : ∀ {zs : List (String × α)}, (∀ z ∈ zs, compare p.1 z.1 = .lt) →
        ∀ {r}, r ∈ zs → r ≠ p := fun hzr _ hrm e ↦ by have := hzr _ hrm; simp [e] at this
    refine congrArg (p :: ·) (eq_of_pairwise_lt_mem hxs.2 hys.2 fun r ↦ ⟨fun hrx ↦
      (List.mem_cons.mp ((hm r).mp (List.mem_cons_of_mem _ hrx))).resolve_left (hne hxs.1 hrx),
      fun hry ↦ (List.mem_cons.mp ((hm r).mpr (List.mem_cons_of_mem _ hry))).resolve_left
        (hne hys.1 hry)⟩)

/-- `isStrictSorted` decides `List.Pairwise (fun a b => compare a.1 b.1 = .lt)`. -/
theorem isStrictSorted_eq_true_iff :
    ∀ (xs : List (String × α)),
      isStrictSorted xs = true ↔ xs.Pairwise (fun a b ↦ compare a.1 b.1 = .lt)
  | [] | [_] => by simp [isStrictSorted]
  | (k₁, v₁) :: (k₂, v₂) :: rest => by
    simp only [isStrictSorted, Bool.and_eq_true, beq_iff_eq,
      isStrictSorted_eq_true_iff ((k₂, v₂) :: rest), List.pairwise_cons]
    refine ⟨fun ⟨h12, h2r, hr⟩ ↦ ⟨fun p hp ↦ (List.mem_cons.mp hp).elim (· ▸ h12)
      (fun h ↦ Std.TransCmp.lt_trans h12 (h2r p h)), h2r, hr⟩,
      fun ⟨h1, h2r, hr⟩ ↦ ⟨h1 (k₂, v₂) List.mem_cons_self, h2r, hr⟩⟩

/-- Validate that `xs` is strictly sorted by `compare` and wrap it as a `JsonMap`. -/
def ofSorted? (xs : List (String × α)) : Option (JsonMap α) :=
  if isStrictSorted xs then some (ofList xs) else none

@[simp] theorem get?_insert (m : JsonMap α) (k k' : String) (v : α) :
    (m.insert k v).get? k' = if k' = k then some v else m.get? k' := by
  simp only [get?, insert, Std.ExtTreeMap.getElem?_insert]
  by_cases h : k' = k
  · subst h; simp
  · have hc : compare k k' ≠ .eq := fun e ↦ h (Std.LawfulEqCmp.eq_of_compare e).symm
    simp [h, hc]

/-- `m.get? k = some v` holds iff `(k, v)` appears in `m.toList`. -/
theorem get?_eq_some_iff_mem (m : JsonMap α) (k : String) (v : α) :
    m.get? k = some v ↔ (k, v) ∈ m.toList :=
  (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).symm

/-- Lookup in a list with pairwise distinct keys recovers any member's value. -/
theorem lookup_eq_of_mem_distinct {xs : List (String × α)}
    (hnd : xs.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq)) {k : String} {v : α}
    (hm : (k, v) ∈ xs) : xs.lookup k = some v := by
  induction xs with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨kp, vp⟩; rw [List.pairwise_cons] at hnd
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq; simp
    · have hne : (k == kp) = false :=
        beq_eq_false_iff_ne.mpr fun e ↦ hnd.1 (k, v) hrest (by rw [e]; simp)
      simp only [List.lookup_cons, hne]; exact ih hnd.2 hrest

private theorem findSomeRev?_eq_lookup_of_distinct {xs : List (String × α)}
    (hnd : xs.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq)) (k : String) :
    xs.reverse.findSome? (fun p ↦ if p.1 = k then some p.2 else none) = xs.lookup k := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    rw [List.pairwise_cons] at hnd
    rw [List.reverse_cons, List.findSome?_append, ih hnd.2, List.lookup_cons]
    by_cases hk : k = p.1
    · subst hk
      have hnone : rest.lookup p.1 = none := by
        cases hl : rest.lookup p.1 with
        | none => rfl
        | some w => exact absurd (by simp) (hnd.1 (p.1, w) (mem_of_lookup_eq_some hl))
      simp [hnone]
    · simp [Ne.symm hk, beq_eq_false_iff_ne.mpr hk]

/-- Lookup in `ofList xs` when `xs` has pairwise distinct keys. -/
theorem get?_ofList_distinct {xs : List (String × α)}
    (hnd : xs.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq)) (k : String) :
    (ofList xs).get? k = xs.lookup k := by
  have hf : (fun x : String × α ↦
      match x with | (a, b) => if compare a k = .eq then some b else none) =
      (fun p ↦ if p.1 = k then some p.2 else none) := by
    funext ⟨a, b⟩; simp [Std.LawfulEqCmp.compare_eq_iff_eq]
  rw [get?, ofList, Std.ExtTreeMap.ofList_eq_insertMany_empty,
    Std.ExtTreeMap.getElem?_insertMany_list, Std.ExtTreeMap.getElem?_empty, Option.or_none, hf]
  simpa [List.findSomeRev?] using findSomeRev?_eq_lookup_of_distinct hnd k

/-- Lookup in `m.toList` agrees with `m.get?`. -/
@[simp] theorem lookup_toList (m : JsonMap α) (k : String) :
    m.toList.lookup k = m.get? k := by
  cases hm : m.get? k with
  | some v =>
    exact lookup_eq_of_mem_distinct (distinct_toList m) ((get?_eq_some_iff_mem m k v).mp hm)
  | none =>
    cases hl : m.toList.lookup k with
    | none => rfl
    | some v =>
      have := (get?_eq_some_iff_mem m k v).mpr (mem_of_lookup_eq_some hl)
      rw [hm] at this; cases this

/-- `ofList xs` preserves `xs` verbatim when `xs` is already strictly sorted. -/
theorem toList_ofList_of_pairwise {xs : List (String × α)}
    (hs : xs.Pairwise (fun a b ↦ compare a.1 b.1 = .lt)) : (ofList xs).toList = xs := by
  have hnd : xs.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq) := hs.imp fun h e ↦ by simp [e] at h
  refine eq_of_pairwise_lt_mem Std.ExtTreeMap.ordered_keys_toList hs fun p ↦ ?_
  rw [← get?_eq_some_iff_mem, get?_ofList_distinct hnd]
  exact ⟨mem_of_lookup_eq_some, lookup_eq_of_mem_distinct hnd⟩

@[simp] theorem ofList_toList (m : JsonMap α) : ofList m.toList = m :=
  ext_get? fun k ↦ by rw [get?_ofList_distinct (distinct_toList m), lookup_toList]

@[simp] theorem ofSorted?_toList (m : JsonMap α) : ofSorted? m.toList = some m := by
  have hs : isStrictSorted m.toList = true :=
    (isStrictSorted_eq_true_iff m.toList).mpr Std.ExtTreeMap.ordered_keys_toList
  simp [ofSorted?, hs]

/-- Right-folding `Std.TreeMap.Raw.insert` always produces a well-formed tree map. -/
theorem foldr_insert_treeMap_wf :
    ∀ (xs : List (String × Json)),
      (xs.foldr (fun p acc ↦ acc.insert p.1 p.2)
        (Std.TreeMap.Raw.empty : Std.TreeMap.Raw String Json compare)).WF
  | [] => Std.TreeMap.Raw.WF.empty
  | _ :: rest => Std.TreeMap.Raw.WF.insert (foldr_insert_treeMap_wf rest)

/-- Lookup in a right-fold of `Std.TreeMap.Raw.insert` agrees with `List.lookup`. -/
theorem foldr_insert_treeMap_getElem? :
    ∀ (xs : List (String × Json)) (k : String),
      (xs.foldr (fun p acc ↦ acc.insert p.1 p.2)
        (Std.TreeMap.Raw.empty : Std.TreeMap.Raw String Json compare))[k]? = xs.lookup k
  | [], _ => by simp
  | (kh, vh) :: rest, k => by
    simp only [List.foldr_cons, List.lookup_cons]
    rw [Std.TreeMap.Raw.getElem?_insert (foldr_insert_treeMap_wf rest)]
    by_cases hk : k = kh
    · subst hk; simp
    · have hne : compare kh k ≠ .eq := fun e ↦ hk (Std.LawfulEqCmp.eq_of_compare e).symm
      simp only [hne, ↓reduceIte, beq_eq_false_iff_ne.mpr hk]
      exact foldr_insert_treeMap_getElem? rest k

/-- `toTreeMap` always satisfies `Std.TreeMap.Raw.WF`. -/
theorem toTreeMap_wf (m : JsonMap Json) : (toTreeMap m).WF := foldr_insert_treeMap_wf m.toList

@[simp] theorem toTreeMap_getElem? (m : JsonMap Json) (k : String) :
    (toTreeMap m)[k]? = m.get? k := by
  rw [toTreeMap, foldr_insert_treeMap_getElem?, lookup_toList]

private theorem get?_ofList_eq_of_mem_iff {xs : List (String × α)}
    (hnd : xs.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq)) (f : String → Option α)
    (hmem : ∀ k v, (k, v) ∈ xs ↔ f k = some v) (k : String) : (ofList xs).get? k = f k := by
  rw [get?_ofList_distinct hnd]
  cases hl : xs.lookup k with
  | some v => exact ((hmem k v).mp (mem_of_lookup_eq_some hl)).symm
  | none =>
    cases hf : f k with
    | none => rfl
    | some v => rw [lookup_eq_of_mem_distinct hnd ((hmem k v).mpr hf)] at hl; cases hl

@[simp] theorem ofTreeMap_toTreeMap (m : JsonMap Json) : ofTreeMap (toTreeMap m) = m :=
  ext_get? fun k ↦
    have hwf := toTreeMap_wf m
    have hnd := (Std.TreeMap.Raw.distinct_keys_toList hwf).imp fun h e ↦
      h (by simp [Std.LawfulEqCmp.eq_of_compare e])
    get?_ofList_eq_of_mem_iff hnd m.get? (fun k' v ↦ by
      rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf, toTreeMap_getElem?]) k

/-- Lookup in `m.toHashMap` agrees with `m.get?`. -/
@[simp] theorem toHashMap_getElem? (m : JsonMap α) (k : String) :
    m.toHashMap[k]? = m.get? k := by
  have hf : (fun x : String × α ↦
      match x with | (a, b) => if (a == k) = true then some b else none) =
      (fun p ↦ if p.1 = k then some p.2 else none) := by funext ⟨a, b⟩; simp
  rw [toHashMap, Std.HashMap.ofList_eq_insertMany_empty,
    Std.HashMap.getElem?_insertMany_list, Std.HashMap.getElem?_empty, Option.or_none, hf]
  simpa [List.findSomeRev?] using
    (findSomeRev?_eq_lookup_of_distinct (distinct_toList m) k).trans (lookup_toList m k)

/-- Converting a `JsonMap` to `Std.HashMap` and back agrees on every key lookup. -/
theorem get?_ofHashMap_toHashMap (m : JsonMap α) (k : String) :
    (ofHashMap m.toHashMap).get? k = m.get? k :=
  have hnd := m.toHashMap.distinct_keys_toList.imp fun h e ↦
    by simp [Std.LawfulEqCmp.eq_of_compare e] at h
  get?_ofList_eq_of_mem_iff hnd m.get? (fun k' v ↦ by
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, toHashMap_getElem?]) k

/-- Round-trip identity: `ofHashMap (toHashMap m) = m`. -/
@[simp] theorem ofHashMap_toHashMap (m : JsonMap α) : ofHashMap m.toHashMap = m :=
  ext_get? (get?_ofHashMap_toHashMap m)

/-- Mapping `f` then `g` recovers the original `JsonMap` when `g (f v) = .ok v`. -/
theorem mapM_map_ok {β ε : Type} (f : α → β) (g : β → Except ε α)
    (mp : JsonMap α) (h : ∀ v, g (f v) = .ok v) : (mp.map f).mapM g = .ok mp := by
  have hloop : ∀ (xs : List (String × α)),
      (xs.map fun p ↦ (p.1, f p.2)).mapM (fun p ↦ (g p.2).map (p.1, ·)) = .ok xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons p _ ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      simp [h p.2, Except.map, bind, Except.bind, pure, Except.pure]
  rw [mapM, show (mp.map f).toList = mp.toList.map fun p ↦ (p.1, f p.2) from
    Std.ExtTreeMap.toList_map, hloop]
  exact congrArg Except.ok (ofList_toList mp)

end JsonMap

end PolyFunServer.Schema
