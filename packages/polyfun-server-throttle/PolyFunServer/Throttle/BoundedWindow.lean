module

public import Std.Data.HashMap
public import Std.Sync.Mutex
public import PolyFun.PFunctor.Handler.Stateful.Projection
public import PolyFunServer.Throttle.FixedWindow

/-!
# Bounded, evicting fixed-window rate limiter

Provides a memory-bounded `Std.HashMap`-backed fixed-window state machine (`BoundedWindowState`,
`ensureCapacity`, `stepBounded`, `runTraceBounded`), its pure stateful adapter
(`boundedFixedWindow`), and a thread-safe `Std.Mutex` `IO` handler (`concurrentFixedWindow` /
`mkConcurrentFixedWindow`).

`stepBounded` destructures `BoundedWindowState` before updating `entries` so the underlying
`Std.HashMap` retains unique ownership (`RC = 1`) for in-place mutation.

## Main statements

* `evictExpired_size_le`, `stepBounded_size_le`, `runTraceBounded_size_le`: OOM bound preserving
  `entries.size ≤ maxKeys`.
* `stepBounded_preserves_withinLimit`: every stored counter stays at most `cfg.limit`.
* `stepBounded_existing_fst_eq`, `stepBounded_eq_of_mem_or_lt`, `stepBounded_eq_of_lt`:
  agreement with the reference `step` function when capacity is available or the key is present.
* `runTraceBounded_monotone_admittedCost_le`: global nondecreasing-window bound under eviction.
* `boundedFixedWindow_isProjection`, `boundedFixedWindow_isProjection_of_allMem`:
  `PFunctor.Handler.Stateful.IsProjection` refinements onto `fixedWindow`.
-/

@[expose] public section

namespace PolyFunServer.Throttle

open PFunctor PolyFunServer.Core

universe v

/-- State held by a bounded, evicting fixed-window limiter. Tracks `lastEvictWindow` so a
saturated active window scans the table for expired entries at most once per window. -/
structure BoundedWindowState (Key Win : Type) [BEq Key] [Hashable Key] where
  /-- Active per-key `(window, usedCost)` counters. -/
  entries : Std.HashMap Key (Win × Nat) := ∅
  /-- Last window in which a full-table eviction left the map saturated. -/
  lastEvictWindow : Option Win := none

/-- Remove all entries from `st` whose stored window differs from `w`. Assumes nondecreasing
window identifiers (monotonic clock and `windowOf`). -/
def evictExpired {Key Win : Type} [BEq Key] [Hashable Key] [DecidableEq Win]
    (w : Win) (st : Std.HashMap Key (Win × Nat)) : Std.HashMap Key (Win × Nat) :=
  st.filter fun _ entry ↦ decide (entry.1 = w)

/-- Removing expired entries never increases the map size. -/
theorem evictExpired_size_le {Key Win : Type}
    [BEq Key] [Hashable Key] [EquivBEq Key] [LawfulHashable Key] [DecidableEq Win]
    (w : Win) (st : Std.HashMap Key (Win × Nat)) :
    (evictExpired w st).size ≤ st.size :=
  Std.HashMap.size_filter_le_size

/-- Return `true` when full-table eviction should be skipped because `maxKeys` is zero or the
current window `w` already stayed saturated after an eviction. -/
@[inline] def shouldSkipEvict {Win : Type} [DecidableEq Win]
    (maxKeys : Nat) (w : Win) (lastEvict : Option Win) : Bool :=
  maxKeys == 0 || match lastEvict with | some w' => decide (w' = w) | none => false

/-- Ensure room for one new key in window `w`, scanning expired entries at most once per saturated
window (assumes nondecreasing window identifiers, matching `evictExpired`). Returns `.inl` when
`st'.size < maxKeys`, or `.inr` when saturated. -/
def ensureCapacity {Key Win : Type} [BEq Key] [Hashable Key] [DecidableEq Win]
    (maxKeys : Nat) (w : Win) (st : Std.HashMap Key (Win × Nat)) (lastEvict : Option Win) :
    (Std.HashMap Key (Win × Nat) × Option Win) ⊕ (Std.HashMap Key (Win × Nat) × Option Win) :=
  if st.size < maxKeys then
    .inl (st, lastEvict)
  else if shouldSkipEvict maxKeys w lastEvict then
    .inr (st, lastEvict)
  else
    let st1 := evictExpired w st
    if st1.size < maxKeys then .inl (st1, none) else .inr (st1, some w)

/-- Bounded, evicting fixed-window transition over `BoundedWindowState`. Destructures `bstate`
immediately so `entries` retains unique ownership for in-place `Std.HashMap` mutation. -/
def stepBounded {Key Win Time : Type} [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win) : Decision Time × BoundedWindowState Key Win :=
  let w := cfg.windowOf now
  match bstate with
  | ⟨st, lastEvict⟩ =>
    match st[k]? with
    | some (w', used) =>
      let cur := if w' = w then used else 0
      if cur + cost ≤ cfg.limit then
        (.allow, ⟨st.insert k (w, cur + cost), lastEvict⟩)
      else
        (.deny (cfg.windowEnd w), ⟨st, lastEvict⟩)
    | none =>
      if cost ≤ cfg.limit then
        match ensureCapacity maxKeys w st lastEvict with
        | .inl (st1, le1) => (.allow, ⟨st1.insert k (w, cost), le1⟩)
        | .inr (st1, le1) => (.deny (cfg.windowEnd w), ⟨st1, le1⟩)
      else
        (.deny (cfg.windowEnd w), ⟨st, lastEvict⟩)

/-- Run a sequence of `(time, key, cost)` requests through `stepBounded`, recording decisions. -/
def runTraceBounded {Key Win Time : Type} [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (bs : BoundedWindowState Key Win) :
    List (Time × Key × Nat) →
      List ((Time × Key × Nat) × Decision Time) × BoundedWindowState Key Win
  | [] => ([], bs)
  | (now, k, cost) :: rest =>
    let (d, bs') := stepBounded cfg maxKeys now k cost bs
    let (out, bsFinal) := runTraceBounded cfg maxKeys bs' rest
    (((now, k, cost), d) :: out, bsFinal)

section CapacityProofs

variable {Key Win Time : Type} [BEq Key] [Hashable Key] [DecidableEq Win]

private theorem evictExpired_getElem?_eq_or_none [EquivBEq Key] [LawfulHashable Key]
    (w : Win) (st : Std.HashMap Key (Win × Nat)) (x : Key) :
    (evictExpired w st)[x]? = st[x]? ∨ (evictExpired w st)[x]? = none := by
  dsimp only [evictExpired]
  rw [Std.HashMap.getElem?_filter]
  cases hb : st[x]? with
  | none => right; simp
  | some e =>
    by_cases hw : e.1 = w
    · left; simp [hw]
    · right; simp [hw]

private theorem evictExpired_usedIn_eq [LawfulBEq Key] [LawfulHashable Key]
    (w : Win) (st : Std.HashMap Key (Win × Nat)) (x : Key) :
    usedIn (fun k ↦ (evictExpired w st)[k]?) x w = usedIn (fun k ↦ st[k]?) x w := by
  dsimp only [usedIn, evictExpired]
  rw [Std.HashMap.getElem?_filter]
  cases hb : st[x]? with
  | none => rfl
  | some e =>
    by_cases hw : e.1 = w <;> simp [Option.pfilter, hw]

/-- Any map returned in `.inl` by `ensureCapacity` has size strictly below `maxKeys`. -/
theorem ensureCapacity_inl_size_lt {maxKeys : Nat} {w : Win}
    {st st1 : Std.HashMap Key (Win × Nat)} {le le1 : Option Win}
    (h : ensureCapacity maxKeys w st le = .inl (st1, le1)) : st1.size < maxKeys := by
  unfold ensureCapacity at h
  by_cases hlt : st.size < maxKeys
  · simp only [hlt, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hlt
  · simp only [hlt, ↓reduceIte] at h
    by_cases hskip : shouldSkipEvict maxKeys w le = true
    · simp only [hskip, ↓reduceIte, reduceCtorEq] at h
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt1 : (evictExpired w st).size < maxKeys
      · simp only [hlt1, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hlt1
      · simp only [hlt1, ↓reduceIte, reduceCtorEq] at h

/-- Any map returned in `.inr` by `ensureCapacity` never exceeds `maxKeys` when `st` does. -/
theorem ensureCapacity_inr_size_le [EquivBEq Key] [LawfulHashable Key] {maxKeys : Nat} {w : Win}
    {st st1 : Std.HashMap Key (Win × Nat)} {le le1 : Option Win}
    (hsize : st.size ≤ maxKeys)
    (h : ensureCapacity maxKeys w st le = .inr (st1, le1)) : st1.size ≤ maxKeys := by
  unfold ensureCapacity at h
  by_cases hlt : st.size < maxKeys
  · simp only [hlt, ↓reduceIte, reduceCtorEq] at h
  · simp only [hlt, ↓reduceIte] at h
    by_cases hskip : shouldSkipEvict maxKeys w le = true
    · simp only [hskip, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hsize
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt1 : (evictExpired w st).size < maxKeys
      · simp only [hlt1, ↓reduceIte, reduceCtorEq] at h
      · simp only [hlt1, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ Nat.le_trans (evictExpired_size_le w st) hsize

/-- Whenever `st.size < maxKeys`, `ensureCapacity` returns `.inl (st, le)` without scanning. -/
theorem ensureCapacity_of_lt {maxKeys : Nat} {w : Win} {st : Std.HashMap Key (Win × Nat)}
    {le : Option Win} (hlt : st.size < maxKeys) :
    ensureCapacity maxKeys w st le = .inl (st, le) := by
  simp [ensureCapacity, hlt]

/-- `ensureCapacity` either preserves an entry verbatim or drops it during eviction. -/
theorem ensureCapacity_getElem?_eq_or_none [EquivBEq Key] [LawfulHashable Key]
    (maxKeys : Nat) (w : Win) (st : Std.HashMap Key (Win × Nat)) (le : Option Win) (x : Key) :
    ((ensureCapacity maxKeys w st le).elim Prod.fst Prod.fst)[x]? = st[x]? ∨
      ((ensureCapacity maxKeys w st le).elim Prod.fst Prod.fst)[x]? = none := by
  unfold ensureCapacity
  by_cases hlt : st.size < maxKeys
  · left; simp [hlt]
  · by_cases hskip : shouldSkipEvict maxKeys w le = true
    · left; simp [hlt, hskip]
    · by_cases hlt1 : (evictExpired w st).size < maxKeys
      · simp only [hlt, hskip, hlt1, ↓reduceIte]
        exact evictExpired_getElem?_eq_or_none w st x
      · simp only [hlt, hskip, hlt1, ↓reduceIte]
        exact evictExpired_getElem?_eq_or_none w st x

/-- `ensureCapacity` preserves `usedIn` for the active window `w`. -/
theorem ensureCapacity_usedIn_eq [LawfulBEq Key] [LawfulHashable Key]
    (maxKeys : Nat) (w : Win) (st : Std.HashMap Key (Win × Nat)) (le : Option Win) (x : Key) :
    usedIn (fun k ↦ ((ensureCapacity maxKeys w st le).elim Prod.fst Prod.fst)[k]?) x w =
      usedIn (fun k ↦ st[k]?) x w := by
  unfold ensureCapacity
  by_cases hlt : st.size < maxKeys
  · simp [hlt]
  · by_cases hskip : shouldSkipEvict maxKeys w le = true
    · simp [hlt, hskip]
    · by_cases hlt1 : (evictExpired w st).size < maxKeys <;>
        simp [hlt, hskip, hlt1, evictExpired_usedIn_eq]

/-- `ensureCapacity` preserves `WithinLimit` across both branches. -/
theorem ensureCapacity_preserves_withinLimit [LawfulBEq Key] [LawfulHashable Key]
    {cfg : FixedWindowConfig Win Time} (maxKeys : Nat) (w : Win)
    (st : Std.HashMap Key (Win × Nat)) (le : Option Win)
    (hwl : WithinLimit cfg (fun x : Key ↦ st[x]?)) :
    WithinLimit cfg
      (fun x : Key ↦ ((ensureCapacity maxKeys w st le).elim Prod.fst Prod.fst)[x]?) := by
  intro x w' u hx
  rcases ensureCapacity_getElem?_eq_or_none maxKeys w st le x with heq | hnone
  · exact hwl x w' u (by simpa [heq] using hx)
  · simp [hnone] at hx

end CapacityProofs

section StepBoundedProofs

variable {Key Win Time : Type} [BEq Key] [Hashable Key]

private theorem withinLimit_insert [LawfulBEq Key] [LawfulHashable Key]
    {cfg : FixedWindowConfig Win Time} {st : Std.HashMap Key (Win × Nat)} {k : Key} {w : Win}
    {u : Nat} (hst : WithinLimit cfg (fun x : Key ↦ st[x]?)) (hu : u ≤ cfg.limit) :
    WithinLimit cfg (fun x : Key ↦ (st.insert k (w, u))[x]?) := by
  intro k' w' u' hk'
  dsimp only at hk'
  rw [Std.HashMap.getElem?_insert] at hk'
  by_cases heq : (k == k') = true
  · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk'; omega
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hk'
    exact hst k' w' u' hk'

variable [DecidableEq Win]

/-- Kernel-verified OOM bound: `stepBounded` preserves `entries.size ≤ maxKeys`. -/
theorem stepBounded_size_le [EquivBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win) (hsize : bstate.entries.size ≤ maxKeys) :
    (stepBounded cfg maxKeys now k cost bstate).2.entries.size ≤ maxKeys := by
  rcases bstate with ⟨st, le⟩
  dsimp only at hsize
  unfold stepBounded
  cases hget : st[k]? with
  | some entry =>
    simp only [hget]
    by_cases hlim : (if entry.1 = cfg.windowOf now then entry.2 else 0) + cost ≤ cfg.limit
    · simp only [hlim, ↓reduceIte]
      have hmem : k ∈ st := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hget])
      rw [Std.HashMap.size_insert, ite_eq_left hmem]; exact hsize
    · simp only [hlim, ↓reduceIte]; exact hsize
  | none =>
    simp only [hget]
    by_cases hc : cost ≤ cfg.limit
    · simp only [hc, ↓reduceIte]
      cases hcap : ensureCapacity maxKeys (cfg.windowOf now) st le with
      | inl p => exact Nat.le_trans Std.HashMap.size_insert_le (ensureCapacity_inl_size_lt hcap)
      | inr p => exact ensureCapacity_inr_size_le hsize hcap
    · simp only [hc, ↓reduceIte]; exact hsize

/-- `runTraceBounded` preserves `entries.size ≤ maxKeys` across any request sequence. -/
theorem runTraceBounded_size_le [EquivBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (reqs : List (Time × Key × Nat))
    (bs : BoundedWindowState Key Win) (hsize : bs.entries.size ≤ maxKeys) :
    (runTraceBounded cfg maxKeys bs reqs).2.entries.size ≤ maxKeys := by
  induction reqs generalizing bs with
  | nil => exact hsize
  | cons r rest ih => exact ih _ (stepBounded_size_le cfg maxKeys r.1 r.2.1 r.2.2 bs hsize)

/-- `stepBounded` preserves `WithinLimit` across all branches including eviction. -/
theorem stepBounded_preserves_withinLimit [LawfulBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win)
    (hwl : WithinLimit cfg (fun x : Key ↦ bstate.entries[x]?)) :
    WithinLimit cfg (fun x : Key ↦ (stepBounded cfg maxKeys now k cost bstate).2.entries[x]?) := by
  rcases bstate with ⟨st, le⟩
  dsimp only at hwl
  unfold stepBounded
  cases hget : st[k]? with
  | some entry =>
    simp only [hget]
    by_cases hlim : (if entry.1 = cfg.windowOf now then entry.2 else 0) + cost ≤ cfg.limit
    · simp only [hlim, ↓reduceIte]; exact withinLimit_insert hwl hlim
    · simp only [hlim, ↓reduceIte]; exact hwl
  | none =>
    simp only [hget]
    by_cases hc : cost ≤ cfg.limit
    · simp only [hc, ↓reduceIte]
      cases hcap : ensureCapacity maxKeys (cfg.windowOf now) st le with
      | inl p =>
        have hwl1 : WithinLimit cfg (fun x : Key ↦ p.1[x]?) := by
          simpa [hcap] using
            ensureCapacity_preserves_withinLimit maxKeys (cfg.windowOf now) st le hwl
        exact withinLimit_insert hwl1 hc
      | inr p =>
        simpa [hcap] using
          ensureCapacity_preserves_withinLimit maxKeys (cfg.windowOf now) st le hwl
    · simp only [hc, ↓reduceIte]; exact hwl

/-- On any key already tracked in `bstate.entries`, `stepBounded` produces the exact same decision
as the pure reference `step` function. -/
theorem stepBounded_existing_fst_eq [DecidableEq Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win) {entry : Win × Nat}
    (hget : bstate.entries[k]? = some entry) :
    (stepBounded cfg maxKeys now k cost bstate).1 =
      (step cfg (fun x ↦ bstate.entries[x]?) now k cost).1 := by
  rcases bstate with ⟨st, le⟩
  simp only [stepBounded, step, usedIn, hget]
  split <;> split <;> rfl

/-- When `k ∈ bstate.entries` or `bstate.entries.size < maxKeys`, `stepBounded` agrees with `step`
on both decision and projected map contents. -/
theorem stepBounded_eq_of_mem_or_lt [LawfulBEq Key] [LawfulHashable Key] [DecidableEq Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win)
    (h : k ∈ bstate.entries ∨ bstate.entries.size < maxKeys) :
    let (d, bs') := stepBounded cfg maxKeys now k cost bstate
    (d, fun x : Key ↦ bs'.entries[x]?) = step cfg (fun x ↦ bstate.entries[x]?) now k cost := by
  have hFun (st : Std.HashMap Key (Win × Nat)) (v : Win × Nat) :
      (fun x : Key ↦ (st.insert k v)[x]?) = fun x ↦ if x = k then some v else st[x]? := by
    funext x
    rw [Std.HashMap.getElem?_insert]
    by_cases hkx : k = x <;> simp [hkx, Ne.symm]
  rcases bstate with ⟨st, le⟩
  dsimp only at h
  unfold stepBounded step usedIn
  cases hget : st[k]? with
  | some entry =>
    simp only [hget]
    by_cases hlim : (if entry.1 = cfg.windowOf now then entry.2 else 0) + cost ≤ cfg.limit
    · simp only [hlim, ↓reduceIte, hFun]
    · simp only [hlim, ↓reduceIte]
  | none =>
    have hlt : st.size < maxKeys := by
      rcases h with hmem | hlt
      · simp [Std.HashMap.mem_iff_isSome_getElem?, hget] at hmem
      · exact hlt
    simp only [hget, ensureCapacity_of_lt hlt, Nat.zero_add]
    by_cases hc : cost ≤ cfg.limit
    · simp only [hc, ↓reduceIte, hFun]
    · simp only [hc, ↓reduceIte]

/-- When `bstate.entries.size < maxKeys`, `stepBounded` agrees with `step` on both decision and
projected map contents. -/
theorem stepBounded_eq_of_lt [LawfulBEq Key] [LawfulHashable Key] [DecidableEq Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win) (hlt : bstate.entries.size < maxKeys) :
    let (d, bs') := stepBounded cfg maxKeys now k cost bstate
    (d, fun x : Key ↦ bs'.entries[x]?) = step cfg (fun x ↦ bstate.entries[x]?) now k cost :=
  stepBounded_eq_of_mem_or_lt cfg maxKeys now k cost bstate (.inr hlt)

private theorem stepBounded_getElem?_mem [LawfulBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bs : BoundedWindowState Key Win) {x : Key} {w' : Win} {u' : Nat}
    (hs : (stepBounded cfg maxKeys now k cost bs).2.entries[x]? = some (w', u')) :
    bs.entries[x]? = some (w', u') ∨ w' = cfg.windowOf now := by
  rcases bs with ⟨st, le⟩
  unfold stepBounded at hs
  cases hget : st[k]? with
  | some entry =>
    simp only [hget] at hs
    by_cases hlim : (if entry.1 = cfg.windowOf now then entry.2 else 0) + cost ≤ cfg.limit
    · simp only [hlim, ↓reduceIte] at hs
      rw [Std.HashMap.getElem?_insert] at hs
      by_cases hkx : (k == x) = true <;> simp_all
    · simp only [hlim, ↓reduceIte] at hs; exact .inl hs
  | none =>
    simp only [hget] at hs
    by_cases hc : cost ≤ cfg.limit
    · simp only [hc, ↓reduceIte] at hs
      cases hcap : ensureCapacity maxKeys (cfg.windowOf now) st le with
      | inl p =>
        simp only [hcap] at hs
        rw [Std.HashMap.getElem?_insert] at hs
        by_cases hkx : (k == x) = true
        · simp only [hkx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
          exact .inr hs.1.symm
        · simp only [hkx, Bool.false_eq_true, ↓reduceIte] at hs
          have h := ensureCapacity_getElem?_eq_or_none maxKeys (cfg.windowOf now) st le x
          simp only [hcap, Sum.elim_inl] at h
          rcases h with heq | hnone <;> [exact .inl (heq ▸ hs); simp [hnone] at hs]
      | inr p =>
        simp only [hcap] at hs
        have h := ensureCapacity_getElem?_eq_or_none maxKeys (cfg.windowOf now) st le x
        simp only [hcap, Sum.elim_inr] at h
        rcases h with heq | hnone <;> [exact .inl (heq ▸ hs); simp [hnone] at hs]
    · simp only [hc, ↓reduceIte] at hs; exact .inl hs

private theorem stepBounded_usedIn_same [LawfulBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) {w : Win}
    (cost : Nat) (bs : BoundedWindowState Key Win) (hw : cfg.windowOf now = w) :
    usedIn (fun x : Key ↦ (stepBounded cfg maxKeys now k cost bs).2.entries[x]?) k w =
      usedIn (fun x : Key ↦ bs.entries[x]?) k w +
        admittedCost (stepBounded cfg maxKeys now k cost bs).1 cost := by
  rcases bs with ⟨st, le⟩
  unfold stepBounded
  cases hget : st[k]? with
  | some entry =>
    simp only [hget, hw]
    by_cases hlim : (if entry.1 = w then entry.2 else 0) + cost ≤ cfg.limit
    · simp [hlim, usedIn, admittedCost, hget]
    · simp [hlim, usedIn, admittedCost]
  | none =>
    simp only [hget, hw]
    by_cases hc : cost ≤ cfg.limit
    · simp only [hc, ↓reduceIte]
      cases hcap : ensureCapacity maxKeys w st le with
      | inl p => simp [usedIn, admittedCost, hget]
      | inr p =>
        have h := ensureCapacity_usedIn_eq maxKeys w st le k
        simpa [hcap, admittedCost] using h
    · simp [hc, usedIn, admittedCost, hget]

private theorem admittedCostInWindow_bounded_eq_zero
    [DecidableEq Key] (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (bs : BoundedWindowState Key Win) (k : Key) (w : Win) (reqs : List (Time × Key × Nat))
    (hne : ∀ r ∈ reqs, r.2.1 = k → cfg.windowOf r.1 ≠ w) :
    admittedCostInWindow cfg k w (runTraceBounded cfg maxKeys bs reqs).1 = 0 := by
  induction reqs generalizing bs with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨now, k', cost⟩ := r
    have hhead : ¬(k' = k ∧ cfg.windowOf now = w) :=
      fun ⟨hk, hw⟩ ↦ hne (now, k', cost) List.mem_cons_self hk hw
    simp [runTraceBounded, admittedCostInWindow, hhead,
      ih _ fun r' hr' ↦ hne r' (List.mem_cons_of_mem _ hr')]

private theorem stepBounded_usedIn_ne_eq_of_window [LawfulBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) {k' k : Key} {w : Win}
    (cost : Nat) (bs : BoundedWindowState Key Win) (hne : k' ≠ k) (hw : cfg.windowOf now = w) :
    usedIn (fun x : Key ↦ (stepBounded cfg maxKeys now k' cost bs).2.entries[x]?) k w =
      usedIn (fun x : Key ↦ bs.entries[x]?) k w := by
  rcases bs with ⟨st, le⟩
  unfold stepBounded
  have hkbeq : (k' == k) = false := beq_eq_false_iff_ne.mpr hne
  cases hget : st[k']? with
  | some entry =>
    simp only [hget]
    by_cases hlim : (if entry.1 = cfg.windowOf now then entry.2 else 0) + cost ≤ cfg.limit
    · simp [hlim, usedIn, Std.HashMap.getElem?_insert, hkbeq]
    · simp [hlim]
  | none =>
    simp only [hget]
    by_cases hc : cost ≤ cfg.limit
    · simp only [hc, ↓reduceIte]
      cases hcap : ensureCapacity maxKeys (cfg.windowOf now) st le with
      | inl q =>
        have hu := ensureCapacity_usedIn_eq maxKeys w st le k
        rw [hw] at hcap
        simpa [hw, hcap, usedIn, Std.HashMap.getElem?_insert, hkbeq] using hu
      | inr q =>
        have hu := ensureCapacity_usedIn_eq maxKeys w st le k
        rw [hw] at hcap
        simpa [hw, hcap] using hu
    · simp only [hc, ↓reduceIte]

private theorem runTraceBounded_monotone_aux [LawfulBEq Key] [LawfulHashable Key]
    [DecidableEq Key] [PartialOrder Win] (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (bs : BoundedWindowState Key Win) (k : Key) (w : Win) (reqs : List (Time × Key × Nat))
    (hlim : WithinLimit cfg (fun x : Key ↦ bs.entries[x]?))
    (hsorted : (reqs.map fun r ↦ cfg.windowOf r.1).Pairwise (· ≤ ·))
    (hmono : ∀ r ∈ reqs, ∀ (x : Key) w' u',
      bs.entries[x]? = some (w', u') → w' ≤ cfg.windowOf r.1) :
    usedIn (fun x : Key ↦ bs.entries[x]?) k w +
      admittedCostInWindow cfg k w (runTraceBounded cfg maxKeys bs reqs).1 ≤ cfg.limit := by
  induction reqs generalizing bs with
  | nil => simpa [runTraceBounded, admittedCostInWindow] using usedIn_le_limit hlim k w
  | cons r rest ih =>
    obtain ⟨now, k', cost⟩ := r
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hsorted
    have hle_now : ∀ r' ∈ rest, cfg.windowOf now ≤ cfg.windowOf r'.1 :=
      fun r' hr' ↦ hsorted.1 _ ⟨r', hr', rfl⟩
    have hlim' := stepBounded_preserves_withinLimit cfg maxKeys now k' cost bs hlim
    have hmono' : ∀ r' ∈ rest, ∀ (x : Key) w' u',
        (stepBounded cfg maxKeys now k' cost bs).2.entries[x]? = some (w', u') →
          w' ≤ cfg.windowOf r'.1 := by
      intro r' hr' x w' u' hs
      rcases stepBounded_getElem?_mem cfg maxKeys now k' cost bs hs with hold | rfl
      · exact hmono r' (List.mem_cons_of_mem _ hr') x w' u' hold
      · exact hle_now r' hr'
    have hih := ih _ hlim' hsorted.2 hmono'
    dsimp only [runTraceBounded, admittedCostInWindow]
    by_cases hw : cfg.windowOf now = w
    · by_cases hk : k' = k
      · subst hk
        rw [stepBounded_usedIn_same cfg maxKeys now k' cost bs hw] at hih
        simp only [hw, and_self, ↓reduceIte]; omega
      · simp only [hk, false_and, ↓reduceIte, Nat.zero_add]
        rw [← stepBounded_usedIn_ne_eq_of_window cfg maxKeys now cost bs hk hw]; exact hih
    · simp only [hw, and_false, ↓reduceIte, Nat.zero_add]
      cases hs : bs.entries[k]? with
      | none => simp [usedIn, hs] at hih ⊢; omega
      | some p =>
        by_cases hw0 : p.1 = w
        · have hz := admittedCostInWindow_bounded_eq_zero cfg maxKeys
            (stepBounded cfg maxKeys now k' cost bs).2 k w rest fun r' hr' _ heq ↦
            hw <| le_antisymm (heq ▸ hle_now r' hr')
              (hw0 ▸ hmono (now, k', cost) List.mem_cons_self k p.1 p.2 hs)
          rw [hz, Nat.add_zero]; exact usedIn_le_limit hlim k w
        · have h0 : usedIn (fun x : Key ↦ bs.entries[x]?) k w = 0 := by simp [usedIn, hs, hw0]
          omega

/-- **Global bounded window bound.** For any trace with globally nondecreasing window identifiers
starting from an empty `BoundedWindowState`, the total admitted cost for every key `k` in every
window `w` is at most `cfg.limit`, even under eviction. -/
theorem runTraceBounded_monotone_admittedCost_le [LawfulBEq Key] [LawfulHashable Key]
    [DecidableEq Key] [PartialOrder Win] (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (reqs : List (Time × Key × Nat))
    (hsorted : (reqs.map fun r ↦ cfg.windowOf r.1).Pairwise (· ≤ ·))
    (k : Key) (w : Win) :
    admittedCostInWindow cfg k w (runTraceBounded cfg maxKeys {} reqs).1 ≤ cfg.limit := by
  have h := runTraceBounded_monotone_aux cfg maxKeys {} k w reqs
    (fun _ _ _ hs ↦ by simp at hs) hsorted (fun _ _ _ _ _ hs ↦ by simp at hs)
  have hempty : usedIn (fun x : Key ↦ ({} : BoundedWindowState Key Win).entries[x]?) k w = 0 := by
    simp [usedIn]
  omega

/-- Pure stateful `RateLimitE` handler backed by `stepBounded`. -/
@[simps]
def boundedFixedWindow {m : Type → Type v} [Functor m]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (clock : m Time) :
    Handler.Stateful m (BoundedWindowState Key Win) (RateLimitE Key Time) where
  toFun q := StateT.mk fun bs ↦
    (fun now ↦ stepBounded cfg maxKeys now q.1 q.2 bs) <$> clock

/-- When capacity suffices for every absent key (for example, any key domain with cardinality at
most `maxKeys`), `boundedFixedWindow` projects directly onto `fixedWindow` via `entries[·]?`. -/
theorem boundedFixedWindow_isProjection [LawfulBEq Key] [LawfulHashable Key] [DecidableEq Key]
    {m : Type → Type v} [Monad m] [LawfulMonad m] [MonadAttach m]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (clock : m Time)
    (hCap : ∀ (st : Std.HashMap Key (Win × Nat)) (k : Key), k ∉ st → st.size < maxKeys) :
    Handler.Stateful.IsProjection (boundedFixedWindow cfg maxKeys clock)
      (fixedWindow cfg clock) (fun _ ↦ True)
      (fun (bs : BoundedWindowState Key Win) (x : Key) ↦ bs.entries[x]?) := by
  refine Handler.Stateful.IsProjection.of_map_run fun q bs ↦ ?_
  simp only [boundedFixedWindow_apply, fixedWindow_apply, StateT.run, StateT.mk, Functor.map_map]
  refine congrArg (· <$> clock) (funext fun now ↦ ?_)
  have hmem : q.1 ∈ bs.entries ∨ bs.entries.size < maxKeys :=
    if hm : q.1 ∈ bs.entries then .inl hm else .inr (hCap bs.entries q.1 hm)
  exact stepBounded_eq_of_mem_or_lt cfg maxKeys now q.1 q.2 bs hmem

private theorem stepBounded_preserves_allMem [LawfulBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bs : BoundedWindowState Key Win) (hall : ∀ x, x ∈ bs.entries) :
    ∀ x, x ∈ (stepBounded cfg maxKeys now k cost bs).2.entries := by
  rcases bs with ⟨st, le⟩
  dsimp only at hall
  have hsome : ∃ e, st[k]? = some e :=
    Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp (hall k))
  rcases hsome with ⟨e, hget⟩
  unfold stepBounded
  simp only [hget]
  by_cases hlim : (if e.1 = cfg.windowOf now then e.2 else 0) + cost ≤ cfg.limit
  · simp only [hlim, ↓reduceIte]
    intro x; exact Std.HashMap.mem_insert.mpr (.inr (hall x))
  · simp only [hlim, ↓reduceIte]
    exact hall

/-- On pre-populated states containing every key in `Key`, `boundedFixedWindow` projects onto
`fixedWindow` without any capacity assumption because existing-key updates never evict. -/
theorem boundedFixedWindow_isProjection_of_allMem [LawfulBEq Key] [LawfulHashable Key]
    [DecidableEq Key] {m : Type → Type v} [Monad m] [LawfulMonad m]
    [MonadAttach m] [ExactMonadAttach m]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (clock : m Time) :
    Handler.Stateful.IsProjection (boundedFixedWindow cfg maxKeys clock)
      (fixedWindow cfg clock) (fun bs ↦ ∀ k, k ∈ bs.entries)
      (fun (bs : BoundedWindowState Key Win) (x : Key) ↦ bs.entries[x]?) where
  preserves_inv q bs hall r hr := by
    simp only [boundedFixedWindow_apply, StateT.run, StateT.mk] at hr
    rw [MonadAttach.support_map] at hr
    rcases hr with ⟨now, _, rfl⟩
    exact stepBounded_preserves_allMem cfg maxKeys now q.1 q.2 bs hall
  map_run q bs hall := by
    simp only [boundedFixedWindow_apply, fixedWindow_apply, StateT.run, StateT.mk, Functor.map_map]
    refine congrArg (· <$> clock) (funext fun now ↦ ?_)
    exact stepBounded_eq_of_mem_or_lt cfg maxKeys now q.1 q.2 bs (.inl (hall q.1))

end StepBoundedProofs

/-- Default upper bound on distinct tracked keys in `concurrentFixedWindow`. -/
def defaultMaxLimiterKeys : Nat := 16384

/-- Thread-safe, bounded, evicting `IO` handler for `RateLimitE Key Retry` backed by a `Std.Mutex`
protecting a `BoundedWindowState Key Win`. Reads `clock` inside the mutex critical section so
global window timestamps remain nondecreasing under concurrency, delegates state updates to
`stepBounded` via `modifyGet`, and transforms `(now, windowEnd)` through `toRetry`. -/
@[simps]
def concurrentFixedWindow {Key Win Time Retry : Type}
    [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (clock : IO Time)
    (toRetry : Time → Time → Retry)
    (state : Std.Mutex (BoundedWindowState Key Win))
    (maxKeys : Nat := defaultMaxLimiterKeys) :
    Handler IO (RateLimitE Key Retry) where
  toFun q := state.atomically do
    let now ← liftM clock
    let dec ← modifyGet (stepBounded cfg maxKeys now q.1 q.2)
    pure (match dec with
      | .allow => .allow
      | .deny retryAt => .deny (toRetry now retryAt))

/-- Allocate a fresh bounded, evicting mutex-protected fixed-window limiter handler in `IO`,
initialized empty so `entries.size ≤ maxKeys` holds unconditionally across all requests. -/
def mkConcurrentFixedWindow {Key Win Time Retry : Type}
    [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (clock : IO Time)
    (toRetry : Time → Time → Retry)
    (maxKeys : Nat := defaultMaxLimiterKeys) :
    IO (Handler IO (RateLimitE Key Retry)) := do
  let state ← Std.Mutex.new ({} : BoundedWindowState Key Win)
  pure (concurrentFixedWindow cfg clock toRetry state maxKeys)

end PolyFunServer.Throttle
