module
public import Lean.Data.Json
public import Std.Data.ExtTreeMap
public import Std.Data.TreeMap.Raw.Lemmas
public import Std.Data.TreeMap.Raw.WF
/-!
# Canonical key-sorted maps (`JsonMap`)
`JsonMap α` wraps `Std.ExtTreeMap String α compare`, giving `O(log n)` ops, `ext_get?`,
strictly `compare`-sorted `toList`, and verified `Lean.Json.obj` round-trips.
-/
@[expose] public section
namespace PolyFunServer.Schema
open Lean
/-- Canonical string-keyed map backed by `Std.ExtTreeMap String α compare`. -/
structure JsonMap (α : Type) where
  /-- Underlying extensional ordered tree map. -/ inner : Std.ExtTreeMap String α compare
namespace JsonMap
variable {α : Type}
@[ext] theorem ext {m₁ m₂ : JsonMap α} (h : m₁.inner = m₂.inner) : m₁ = m₂ := by
  cases m₁; cases m₂; cases h; rfl
instance [DecidableEq α] : DecidableEq (JsonMap α) := fun m₁ m₂ ↦
  if h : m₁.inner.toList = m₂.inner.toList then
    .isTrue (ext (Std.ExtTreeMap.ext_toList (h ▸ List.Perm.refl _)))
  else .isFalse fun heq ↦ h (by cases heq; rfl)
instance [Repr α] : Repr (JsonMap α) where reprPrec m p := reprPrec m.inner.toList p
instance : Inhabited (JsonMap α) := ⟨⟨∅⟩⟩

/-- Empty `JsonMap`. -/ def empty : JsonMap α := ⟨∅⟩
/-- Look up key `k` in `m`. -/ def get? (m : JsonMap α) (k : String) : Option α := m.inner[k]?
/-- Extensionality by key lookup. -/
theorem ext_get? {m₁ m₂ : JsonMap α} (h : ∀ k, m₁.get? k = m₂.get? k) : m₁ = m₂ :=
  ext (Std.ExtTreeMap.ext_getElem? h)
/-- Insert `(k, v)`, overwriting any previous binding for `k`. -/
def insert (m : JsonMap α) (k : String) (v : α) : JsonMap α := ⟨m.inner.insert k v⟩
/-- Canonical strictly `compare`-sorted `(key, value)` list. -/
def toList (m : JsonMap α) : List (String × α) := m.inner.toList
/-- Alias for `JsonMap.toList`. -/ abbrev entries (m : JsonMap α) : List (String × α) := m.toList
/-- Build a `JsonMap` from a list (later duplicate keys win). -/
def ofList (xs : List (String × α)) : JsonMap α := ⟨Std.ExtTreeMap.ofList xs compare⟩
/-- Convert `JsonMap Json` to `Std.TreeMap.Raw String Json compare`. -/
def toTreeMap (m : JsonMap Json) : Std.TreeMap.Raw String Json compare :=
  Std.TreeMap.Raw.ofList m.toList compare
/-- Convert `Std.TreeMap.Raw String Json compare` to a canonical `JsonMap Json`. -/
def ofTreeMap (tree : Std.TreeMap.Raw String Json compare) : JsonMap Json := ofList tree.toList
/-- Map a pure function over values while preserving keys. -/
def map {β : Type} (f : α → β) (m : JsonMap α) : JsonMap β := ⟨m.inner.map fun _ v ↦ f v⟩
/-- Map a fallible `Except` function over values while preserving keys. -/
def mapM {β ε : Type} (f : α → Except ε β) (mp : JsonMap α) : Except ε (JsonMap β) :=
  (mp.toList.mapM fun p ↦ (f p.2).map (p.1, ·)).map ofList
/-- Check whether an association list's keys are strictly ascending under `compare`. -/
def isStrictSorted : List (String × α) → Bool
  | [] | [_] => true
  | (k₁, _) :: (k₂, v₂) :: r => (compare k₁ k₂ == .lt) && isStrictSorted ((k₂, v₂) :: r)
/-- Validate that `xs` is strictly sorted by `compare` and wrap it as a `JsonMap`. -/
def ofSorted? (xs : List (String × α)) : Option (JsonMap α) :=
  if isStrictSorted xs then some (ofList xs) else none

theorem eq_of_pairwise_lt_mem :
    ∀ {xs ys : List (String × α)}, xs.Pairwise (fun a b ↦ compare a.1 b.1 = .lt) →
      ys.Pairwise (fun a b ↦ compare a.1 b.1 = .lt) → (∀ p, p ∈ xs ↔ p ∈ ys) → xs = ys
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
    refine congrArg (p :: ·) (eq_of_pairwise_lt_mem hxs.2 hys.2 fun r ↦ ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩)
    · exact (List.mem_cons.mp ((hm r).mp (List.mem_cons_of_mem _ hx))).resolve_left
        fun e ↦ by have := hxs.1 r hx; simp [e] at this
    · exact (List.mem_cons.mp ((hm r).mpr (List.mem_cons_of_mem _ hy))).resolve_left
        fun e ↦ by have := hys.1 r hy; simp [e] at this

theorem isStrictSorted_eq_true_iff :
    ∀ (xs : List (String × α)),
      isStrictSorted xs = true ↔ xs.Pairwise (fun a b ↦ compare a.1 b.1 = .lt)
  | [] | [_] => by simp [isStrictSorted]
  | (k₁, _) :: (k₂, v₂) :: r => by
    simp only [isStrictSorted, Bool.and_eq_true, beq_iff_eq,
      isStrictSorted_eq_true_iff ((k₂, v₂) :: r), List.pairwise_cons]
    exact ⟨fun ⟨h12, h2r, hr⟩ ↦ ⟨fun p hp ↦ (List.mem_cons.mp hp).elim (· ▸ h12)
      (fun h ↦ Std.TransCmp.lt_trans h12 (h2r p h)), h2r, hr⟩,
      fun ⟨h1, h2r, hr⟩ ↦ ⟨h1 (k₂, v₂) List.mem_cons_self, h2r, hr⟩⟩

theorem get?_eq_some_iff_mem (m : JsonMap α) (k : String) (v : α) :
    m.get? k = some v ↔ (k, v) ∈ m.toList := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.symm

theorem toList_ofList_of_pairwise {xs : List (String × α)}
    (hs : xs.Pairwise (fun a b ↦ compare a.1 b.1 = .lt)) : (ofList xs).toList = xs := by
  have hnd : xs.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq) := hs.imp fun h e ↦ by simp [e] at h
  refine eq_of_pairwise_lt_mem Std.ExtTreeMap.ordered_keys_toList hs fun ⟨k, v⟩ ↦ ?_
  rw [← get?_eq_some_iff_mem, ofList, get?]
  refine ⟨fun h ↦ ?_, fun hm ↦
    Std.ExtTreeMap.getElem?_ofList_of_mem (cmp := compare) (k := k) (k' := k)
      (Std.ReflCmp.compare_self (a := k)) hnd hm⟩
  by_cases hc : (xs.map Prod.fst).contains k = true
  · obtain ⟨⟨k', v'⟩, hm, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
    have hg := Std.ExtTreeMap.getElem?_ofList_of_mem (cmp := compare) (k := k') (k' := k')
      (Std.ReflCmp.compare_self (a := k')) hnd hm
    cases hg.symm.trans h; exact hm
  · rw [Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false (Bool.eq_false_iff.mpr hc)] at h
    cases h

@[simp] theorem ofList_toList (m : JsonMap α) : ofList m.toList = m :=
  ext (Std.ExtTreeMap.ext_toList (by
    rw [show (ofList m.toList).inner.toList = m.toList from
      toList_ofList_of_pairwise Std.ExtTreeMap.ordered_keys_toList]; exact List.Perm.refl _))

@[simp] theorem ofSorted?_toList (m : JsonMap α) : ofSorted? m.toList = some m := by
  simp [ofSorted?, (isStrictSorted_eq_true_iff m.toList).mpr Std.ExtTreeMap.ordered_keys_toList]

@[simp] theorem ofTreeMap_toTreeMap (m : JsonMap Json) : ofTreeMap (toTreeMap m) = m := by
  have hwf : (toTreeMap m).WF := Std.TreeMap.Raw.WF.ofList
  have hnd : m.toList.Pairwise (fun a b ↦ ¬compare a.1 b.1 = .eq) :=
    Std.ExtTreeMap.distinct_keys_toList
  have htl : (toTreeMap m).toList = m.toList :=
    eq_of_pairwise_lt_mem (Std.TreeMap.Raw.ordered_keys_toList hwf)
      Std.ExtTreeMap.ordered_keys_toList fun ⟨k, v⟩ ↦ by
        rw [Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf, ← get?_eq_some_iff_mem, toTreeMap]
        cases hm : m.get? k with
        | some v' =>
          rw [Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) (k := k) (k' := k)
            (Std.ReflCmp.compare_self (a := k)) hnd ((get?_eq_some_iff_mem m k v').mp hm)]
        | none =>
          rw [Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false (l := m.toList)
            (cmp := compare) (k := k) (by
              rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
              rintro ⟨⟨k', v'⟩, hmem, rfl⟩
              rw [(get?_eq_some_iff_mem m k' v').mpr hmem] at hm; cases hm)]
  rw [ofTreeMap, htl, ofList_toList]

theorem mapM_map_ok {β ε : Type} (f : α → β) (g : β → Except ε α) (mp : JsonMap α)
    (h : ∀ v, g (f v) = .ok v) : (mp.map f).mapM g = .ok mp := by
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
