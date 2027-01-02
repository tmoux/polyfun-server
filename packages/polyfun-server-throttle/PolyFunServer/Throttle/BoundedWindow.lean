module

public import Std.Data.HashMap
public import Std.Sync.Mutex
public import PolyFun.PFunctor.Handler.Stateful.Projection
public import PolyFunServer.Throttle.FixedWindow

/-!
# Bounded, evicting fixed-window rate limiter

Provides a memory-bounded `Std.HashMap`-backed fixed-window state machine (`BoundedWindow.State`,
`BoundedWindow.ensureCapacity`, `BoundedWindow.step`, `BoundedWindow.runTrace`), its pure stateful
adapter (`boundedFixedWindow`), and a thread-safe `Std.Mutex` `IO` handler
(`concurrentBoundedWindow` / `mkConcurrentBoundedWindow`).

`BoundedWindow.step` destructures `BoundedWindow.State` before updating `entries` so the underlying
`Std.HashMap` retains unique ownership (`RC = 1`) for in-place mutation.

## Main statements

* `BoundedWindow.evictExpired_size_le`, `BoundedWindow.step_size_le`,
  `BoundedWindow.runTrace_size_le`: OOM bound preserving `entries.size ≤ maxKeys`.
* `BoundedWindow.withinLimit_step`: every stored counter stays at most `cfg.limit`.
* `BoundedWindow.step_existing_fst_eq`, `BoundedWindow.step_eq_of_mem_or_lt`,
  `BoundedWindow.step_eq_of_lt`: agreement with `FixedWindow.step` when capacity is available or
  the key is present.
* `BoundedWindow.admittedCostInWindow_runTrace_le_of_monotone`: global nondecreasing-window bound
  under eviction.
* `boundedFixedWindow_isProjection`, `boundedFixedWindow_isProjection_of_allMem`:
  `PFunctor.Handler.Stateful.IsProjection` refinements onto `fixedWindow`.
-/

@[expose] public section

namespace PolyFunServer.Throttle

open PFunctor PolyFunServer.Core

universe v

namespace BoundedWindow

/-- State held by a bounded, evicting fixed-window limiter. Tracks `lastEvictWindow` so a
saturated active window scans the table for expired entries at most once per window. -/
structure State (Key Win : Type) [BEq Key] [Hashable Key] where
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

/-- Bounded, evicting fixed-window transition over `BoundedWindow.State`. Destructures `bstate`
immediately so `entries` retains unique ownership for in-place `Std.HashMap` mutation. -/
def step {Key Win Time : Type} [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (now : Time) (k : Key) (cost : Nat)
    (bstate : State Key Win) : RateDecision Time × State Key Win :=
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

/-- Run a sequence of `(time, key, cost)` requests through `step`, recording decisions. -/
def runTrace {Key Win Time : Type} [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (bs : State Key Win) :
    List (Time × Key × Nat) → List ((Time × Key × Nat) × RateDecision Time) × State Key Win
  | [] => ([], bs)
  | (now, k, cost) :: rest =>
    let (d, bs') := step cfg maxKeys now k cost bs
    let (out, bsFinal) := runTrace cfg maxKeys bs' rest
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
    FixedWindow.usedIn (fun k ↦ (evictExpired w st)[k]?) x w =
      FixedWindow.usedIn (fun k ↦ st[k]?) x w := by
  dsimp only [FixedWindow.usedIn, evictExpired]
  rw [Std.HashMap.getElem?_filter]
  cases hb : st[x]? with
  | none => rfl
  | some e =>
    by_cases hw : e.1 = w <;> simp [Option.pfilter, hw]

/-- Any map returned in `.inl` by `ensureCapacity` has size strictly below `maxKeys`. -/
theorem ensureCapacity_inl_size_lt {maxKeys : Nat} {w : Win}
    {st st1 : Std.HashMap Key (Win × Nat)} {le le1 : Option Win}
    (h : ensureCapacity maxKeys w st le = .inl (st1, le1)) : st1.size < maxKeys := by
  dsimp only [ensureCapacity] at h
  split at h
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1 ▸ ‹_›
  · split at h
    · cases h
    · split at h
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1 ▸ ‹_›
      · cases h

/-- Any map returned in `.inr` by `ensureCapacity` never exceeds `maxKeys` when `st` does. -/
theorem ensureCapacity_inr_size_le [EquivBEq Key] [LawfulHashable Key] {maxKeys : Nat} {w : Win}
    {st st1 : Std.HashMap Key (Win × Nat)} {le le1 : Option Win}
    (hsize : st.size ≤ maxKeys)
    (h : ensureCapacity maxKeys w st le = .inr (st1, le1)) : st1.size ≤ maxKeys := by
  dsimp only [ensureCapacity] at h
  split at h
  · cases h
  · split at h
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hsize
    · split at h
      · cases h
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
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
  dsimp only [ensureCapacity]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split <;> exact evictExpired_getElem?_eq_or_none w st x

/-- `ensureCapacity` preserves `FixedWindow.usedIn` for the active window `w`. -/
theorem ensureCapacity_usedIn_eq [LawfulBEq Key] [LawfulHashable Key]
    (maxKeys : Nat) (w : Win) (st : Std.HashMap Key (Win × Nat)) (le : Option Win) (x : Key) :
    FixedWindow.usedIn
      (fun k ↦ ((ensureCapacity maxKeys w st le).elim Prod.fst Prod.fst)[k]?) x w =
      FixedWindow.usedIn (fun k ↦ st[k]?) x w := by
  dsimp only [ensureCapacity]
  split
  · rfl
  · split
    · rfl
    · split <;> exact evictExpired_usedIn_eq w st x

/-- `ensureCapacity` preserves `FixedWindow.WithinLimit` across both branches. -/
theorem ensureCapacity_preserves_withinLimit [LawfulBEq Key] [LawfulHashable Key]
    {cfg : FixedWindowConfig Win Time} (maxKeys : Nat) (w : Win)
    (st : Std.HashMap Key (Win × Nat)) (le : Option Win)
    (hwl : FixedWindow.WithinLimit cfg (fun x : Key ↦ st[x]?)) :
    FixedWindow.WithinLimit cfg
      (fun x : Key ↦ ((ensureCapacity maxKeys w st le).elim Prod.fst Prod.fst)[x]?) := by
  intro x w' u hx
  rcases ensureCapacity_getElem?_eq_or_none maxKeys w st le x with heq | hnone
  · exact hwl x w' u (by simpa [heq] using hx)
  · simp [hnone] at hx

end CapacityProofs

section StepProofs

variable {Key Win Time : Type} [BEq Key] [Hashable Key]

private theorem withinLimit_insert [LawfulBEq Key] [LawfulHashable Key]
    {cfg : FixedWindowConfig Win Time} {st : Std.HashMap Key (Win × Nat)} {k : Key} {w : Win}
    {u : Nat} (hst : FixedWindow.WithinLimit cfg (fun x : Key ↦ st[x]?)) (hu : u ≤ cfg.limit) :
    FixedWindow.WithinLimit cfg (fun x : Key ↦ (st.insert k (w, u))[x]?) := by
  intro k' w' u' hk'
  dsimp only at hk'
  rw [Std.HashMap.getElem?_insert] at hk'
  by_cases heq : (k == k') = true
  · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk'; omega
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hk'
    exact hst k' w' u' hk'

variable [DecidableEq Win]

private theorem step_cases (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (now : Time) (k : Key) (cost : Nat) (st : Std.HashMap Key (Win × Nat)) (le : Option Win)
    {P : RateDecision Time × State Key Win → Prop}
    (hHitAllow : ∀ w' u, st[k]? = some (w', u) →
      (if w' = cfg.windowOf now then u else 0) + cost ≤ cfg.limit →
      P (.allow, ⟨st.insert k (cfg.windowOf now,
        (if w' = cfg.windowOf now then u else 0) + cost), le⟩))
    (hHitDeny : ∀ w' u, st[k]? = some (w', u) →
      ¬((if w' = cfg.windowOf now then u else 0) + cost ≤ cfg.limit) →
      P (.deny (cfg.windowEnd (cfg.windowOf now)), ⟨st, le⟩))
    (hMissAllow : st[k]? = none → cost ≤ cfg.limit → ∀ st1 le1,
      ensureCapacity maxKeys (cfg.windowOf now) st le = .inl (st1, le1) →
      P (.allow, ⟨st1.insert k (cfg.windowOf now, cost), le1⟩))
    (hMissFull : st[k]? = none → cost ≤ cfg.limit → ∀ st1 le1,
      ensureCapacity maxKeys (cfg.windowOf now) st le = .inr (st1, le1) →
      P (.deny (cfg.windowEnd (cfg.windowOf now)), ⟨st1, le1⟩))
    (hMissOver : st[k]? = none → ¬(cost ≤ cfg.limit) →
      P (.deny (cfg.windowEnd (cfg.windowOf now)), ⟨st, le⟩)) :
    P (step cfg maxKeys now k cost ⟨st, le⟩) := by
  unfold step
  cases hget : st[k]? with
  | some e =>
    simp only [hget]
    by_cases hlim : (if e.1 = cfg.windowOf now then e.2 else 0) + cost ≤ cfg.limit
    · simp only [hlim, ↓reduceIte]; exact hHitAllow e.1 e.2 hget hlim
    · simp only [hlim, ↓reduceIte]; exact hHitDeny e.1 e.2 hget hlim
  | none =>
    simp only [hget]
    by_cases hc : cost ≤ cfg.limit
    · simp only [hc, ↓reduceIte]
      cases hcap : ensureCapacity maxKeys (cfg.windowOf now) st le with
      | inl p => exact hMissAllow hget hc p.1 p.2 hcap
      | inr p => exact hMissFull hget hc p.1 p.2 hcap
    · simp only [hc, ↓reduceIte]; exact hMissOver hget hc

/-- Kernel-verified OOM bound: `step` preserves `entries.size ≤ maxKeys`. -/
theorem step_size_le [EquivBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bstate : State Key Win) (hsize : bstate.entries.size ≤ maxKeys) :
    (step cfg maxKeys now k cost bstate).2.entries.size ≤ maxKeys := by
  rcases bstate with ⟨st, le⟩
  refine step_cases (P := fun r ↦ r.2.entries.size ≤ maxKeys)
    cfg maxKeys now k cost st le
    (fun _ _ hget _ ↦ by
      have hm : k ∈ st := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hget])
      rw [Std.HashMap.size_insert, ite_eq_left hm]; exact hsize)
    (fun _ _ _ _ ↦ hsize)
    (fun _ _ _ _ hcap ↦ Nat.le_trans Std.HashMap.size_insert_le (ensureCapacity_inl_size_lt hcap))
    (fun _ _ _ _ hcap ↦ ensureCapacity_inr_size_le hsize hcap)
    (fun _ _ ↦ hsize)

/-- `runTrace` preserves `entries.size ≤ maxKeys` across any request sequence. -/
theorem runTrace_size_le [EquivBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (reqs : List (Time × Key × Nat))
    (bs : State Key Win) (hsize : bs.entries.size ≤ maxKeys) :
    (runTrace cfg maxKeys bs reqs).2.entries.size ≤ maxKeys := by
  induction reqs generalizing bs with
  | nil => exact hsize
  | cons r rest ih => exact ih _ (step_size_le cfg maxKeys r.1 r.2.1 r.2.2 bs hsize)

/-- `step` preserves `FixedWindow.WithinLimit` across all branches including eviction. -/
theorem withinLimit_step [LawfulBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bstate : State Key Win)
    (hwl : FixedWindow.WithinLimit cfg (fun x : Key ↦ bstate.entries[x]?)) :
    FixedWindow.WithinLimit cfg (fun x : Key ↦ (step cfg maxKeys now k cost bstate).2.entries[x]?)
      := by
  rcases bstate with ⟨st, le⟩
  have hcapWL := ensureCapacity_preserves_withinLimit maxKeys (cfg.windowOf now) st le hwl
  refine step_cases
    (P := fun r ↦ FixedWindow.WithinLimit cfg (fun x : Key ↦ r.2.entries[x]?))
    cfg maxKeys now k cost st le
    (fun _ _ _ hlim ↦ withinLimit_insert hwl hlim)
    (fun _ _ _ _ ↦ hwl)
    (fun _ hc _ _ hcap ↦ withinLimit_insert (by simpa [hcap] using hcapWL) hc)
    (fun _ _ _ _ hcap ↦ by simpa [hcap] using hcapWL)
    (fun _ _ ↦ hwl)

/-- On any key already tracked in `bstate.entries`, `step` produces the exact same decision
as `FixedWindow.step`. -/
theorem step_existing_fst_eq [DecidableEq Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bstate : State Key Win) {entry : Win × Nat}
    (hget : bstate.entries[k]? = some entry) :
    (step cfg maxKeys now k cost bstate).1 =
      (FixedWindow.step cfg (fun x ↦ bstate.entries[x]?) now k cost).1 := by
  rcases bstate with ⟨st, le⟩
  simp only [step, FixedWindow.step, FixedWindow.usedIn, hget]; split <;> split <;> rfl

/-- When `k ∈ bstate.entries` or `bstate.entries.size < maxKeys`, `step` agrees with
`FixedWindow.step` on both decision and projected map contents. -/
theorem step_eq_of_mem_or_lt [LawfulBEq Key] [LawfulHashable Key] [DecidableEq Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bstate : State Key Win)
    (h : k ∈ bstate.entries ∨ bstate.entries.size < maxKeys) :
    let (d, bs') := step cfg maxKeys now k cost bstate
    (d, fun x : Key ↦ bs'.entries[x]?) =
      FixedWindow.step cfg (fun x ↦ bstate.entries[x]?) now k cost := by
  have hFun (st : Std.HashMap Key (Win × Nat)) (v : Win × Nat) :
      (fun x : Key ↦ (st.insert k v)[x]?) = fun x ↦ if x = k then some v else st[x]? := by
    funext x; rw [Std.HashMap.getElem?_insert]
    by_cases hkx : k = x <;> simp [hkx, Ne.symm]
  rcases bstate with ⟨st, le⟩
  have hlt_of : st[k]? = none → st.size < maxKeys := fun hg ↦
    h.elim (fun hm ↦ by simp [Std.HashMap.mem_iff_isSome_getElem?, hg] at hm) id
  refine step_cases
    (P := fun r ↦ (r.1, fun x : Key ↦ r.2.entries[x]?) =
      FixedWindow.step cfg (fun x ↦ st[x]?) now k cost)
    cfg maxKeys now k cost st le
    (fun _ _ hget hlim ↦ by simp [FixedWindow.step, FixedWindow.usedIn, hget, hlim, hFun])
    (fun _ _ hget hlim ↦ by simp [FixedWindow.step, FixedWindow.usedIn, hget, hlim])
    (fun hget hc _ _ hcap ↦ by
      have := ensureCapacity_of_lt (w := cfg.windowOf now) (le := le) (hlt_of hget)
      cases this.symm.trans hcap
      simp [FixedWindow.step, FixedWindow.usedIn, hget, hc, hFun])
    (fun hget _ _ _ hcap ↦ by
      have := ensureCapacity_of_lt (w := cfg.windowOf now) (le := le) (hlt_of hget)
      cases this.symm.trans hcap)
    (fun hget hc ↦ by simp [FixedWindow.step, FixedWindow.usedIn, hget, hc])

/-- When `bstate.entries.size < maxKeys`, `step` agrees with `FixedWindow.step` on both decision
and projected map contents. -/
theorem step_eq_of_lt [LawfulBEq Key] [LawfulHashable Key] [DecidableEq Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bstate : State Key Win) (hlt : bstate.entries.size < maxKeys) :
    let (d, bs') := step cfg maxKeys now k cost bstate
    (d, fun x : Key ↦ bs'.entries[x]?) =
      FixedWindow.step cfg (fun x ↦ bstate.entries[x]?) now k cost :=
  step_eq_of_mem_or_lt cfg maxKeys now k cost bstate (.inr hlt)

private theorem step_getElem?_mem [LawfulBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bs : State Key Win) {x : Key} {w' : Win} {u' : Nat}
    (hs : (step cfg maxKeys now k cost bs).2.entries[x]? = some (w', u')) :
    bs.entries[x]? = some (w', u') ∨ w' = cfg.windowOf now := by
  rcases bs with ⟨st, le⟩
  have hcapE := ensureCapacity_getElem?_eq_or_none maxKeys (cfg.windowOf now) st le x
  refine step_cases cfg maxKeys now k cost st le
    (P := fun r ↦ r.2.entries[x]? = some (w', u') →
      st[x]? = some (w', u') ∨ w' = cfg.windowOf now)
    (fun _ _ _ _ hr ↦ by
      rw [Std.HashMap.getElem?_insert] at hr; by_cases hkx : (k == x) = true <;> simp_all)
    (fun _ _ _ _ hr ↦ .inl hr)
    (fun _ _ _ _ hcap hr ↦ by
      rw [Std.HashMap.getElem?_insert] at hr
      by_cases hkx : (k == x) = true
      · simp only [hkx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr; exact .inr hr.1.symm
      · simp only [hkx, Bool.false_eq_true, ↓reduceIte] at hr
        simp only [hcap, Sum.elim_inl] at hcapE
        rcases hcapE with heq | hn <;> [exact .inl (heq ▸ hr); simp [hn] at hr])
    (fun _ _ _ _ hcap hr ↦ by
      simp only [hcap, Sum.elim_inr] at hcapE
      rcases hcapE with heq | hn <;> [exact .inl (heq ▸ hr); simp [hn] at hr])
    (fun _ _ hr ↦ .inl hr) hs

private theorem step_usedIn_same [LawfulBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) {w : Win}
    (cost : Nat) (bs : State Key Win) (hw : cfg.windowOf now = w) :
    FixedWindow.usedIn (fun x : Key ↦ (step cfg maxKeys now k cost bs).2.entries[x]?) k w =
      FixedWindow.usedIn (fun x : Key ↦ bs.entries[x]?) k w +
        FixedWindow.admittedCost (step cfg maxKeys now k cost bs).1 cost := by
  rcases bs with ⟨st, le⟩
  refine step_cases
    (P := fun r ↦ FixedWindow.usedIn (fun x : Key ↦ r.2.entries[x]?) k w =
      FixedWindow.usedIn (fun x : Key ↦ st[x]?) k w + FixedWindow.admittedCost r.1 cost)
    cfg maxKeys now k cost st le
    (fun _ _ hget _ ↦ by simp [hw, FixedWindow.usedIn, FixedWindow.admittedCost, hget])
    (fun _ _ _ _ ↦ by simp [FixedWindow.admittedCost])
    (fun hget _ _ _ _ ↦ by simp [hw, FixedWindow.usedIn, FixedWindow.admittedCost, hget])
    (fun _ _ _ _ hcap ↦ by
      have hu := ensureCapacity_usedIn_eq maxKeys w st le k
      rw [hw] at hcap; simpa [hcap, FixedWindow.admittedCost] using hu)
    (fun _ _ ↦ by simp [FixedWindow.admittedCost])

private theorem runTrace_fst_mem (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (bs : State Key Win) (reqs : List (Time × Key × Nat))
    {e : (Time × Key × Nat) × RateDecision Time} (he : e ∈ (runTrace cfg maxKeys bs reqs).1) :
    e.1 ∈ reqs := by
  induction reqs generalizing bs with
  | nil => simp [runTrace] at he
  | cons r rest ih =>
    simp only [runTrace, List.mem_cons] at he ⊢
    exact he.elim (fun h ↦ .inl (h ▸ rfl)) (fun h ↦ .inr (ih _ h))

private theorem step_usedIn_ne_eq_of_window [LawfulBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) {k' k : Key} {w : Win}
    (cost : Nat) (bs : State Key Win) (hne : k' ≠ k) (hw : cfg.windowOf now = w) :
    FixedWindow.usedIn (fun x : Key ↦ (step cfg maxKeys now k' cost bs).2.entries[x]?) k w =
      FixedWindow.usedIn (fun x : Key ↦ bs.entries[x]?) k w := by
  rcases bs with ⟨st, le⟩
  have hkbeq : (k' == k) = false := beq_eq_false_iff_ne.mpr hne
  have hu := ensureCapacity_usedIn_eq maxKeys w st le k
  refine step_cases
    (P := fun r ↦ FixedWindow.usedIn (fun x : Key ↦ r.2.entries[x]?) k w =
      FixedWindow.usedIn (fun x : Key ↦ st[x]?) k w)
    cfg maxKeys now k' cost st le
    (fun _ _ _ _ ↦ by simp [FixedWindow.usedIn, Std.HashMap.getElem?_insert, hkbeq])
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ hcap ↦ by
      rw [hw] at hcap
      simpa [hw, hcap, FixedWindow.usedIn, Std.HashMap.getElem?_insert, hkbeq] using hu)
    (fun _ _ _ _ hcap ↦ by rw [hw] at hcap; simpa [hw, hcap] using hu)
    (fun _ _ ↦ rfl)

private theorem runTrace_monotone_aux [LawfulBEq Key] [LawfulHashable Key]
    [DecidableEq Key] [PartialOrder Win] (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (bs : State Key Win) (k : Key) (w : Win) (reqs : List (Time × Key × Nat))
    (hlim : FixedWindow.WithinLimit cfg (fun x : Key ↦ bs.entries[x]?))
    (hsorted : (reqs.map fun r ↦ cfg.windowOf r.1).Pairwise (· ≤ ·))
    (hmono : ∀ r ∈ reqs, ∀ (x : Key) w' u',
      bs.entries[x]? = some (w', u') → w' ≤ cfg.windowOf r.1) :
    FixedWindow.usedIn (fun x : Key ↦ bs.entries[x]?) k w +
      FixedWindow.admittedCostInWindow cfg k w (runTrace cfg maxKeys bs reqs).1 ≤ cfg.limit := by
  induction reqs generalizing bs with
  | nil =>
    simpa [runTrace, FixedWindow.admittedCostInWindow] using FixedWindow.usedIn_le_limit hlim k w
  | cons r rest ih =>
    obtain ⟨now, k', cost⟩ := r
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hsorted
    have hle_now : ∀ r' ∈ rest, cfg.windowOf now ≤ cfg.windowOf r'.1 :=
      fun r' hr' ↦ hsorted.1 _ ⟨r', hr', rfl⟩
    have hlim' := withinLimit_step cfg maxKeys now k' cost bs hlim
    have hmono' : ∀ r' ∈ rest, ∀ (x : Key) w' u',
        (step cfg maxKeys now k' cost bs).2.entries[x]? = some (w', u') →
          w' ≤ cfg.windowOf r'.1 := fun r' hr' x w' u' hs ↦
      (step_getElem?_mem cfg maxKeys now k' cost bs hs).elim
        (hmono r' (List.mem_cons_of_mem _ hr') x w' u') (· ▸ hle_now r' hr')
    have hih := ih _ hlim' hsorted.2 hmono'
    dsimp only [runTrace, FixedWindow.admittedCostInWindow]
    by_cases hw : cfg.windowOf now = w
    · by_cases hk : k' = k
      · subst hk; rw [step_usedIn_same cfg maxKeys now k' cost bs hw] at hih
        simp only [hw, and_self, ↓reduceIte]; omega
      · simp only [hk, false_and, ↓reduceIte, Nat.zero_add]
        rw [← step_usedIn_ne_eq_of_window cfg maxKeys now cost bs hk hw]; exact hih
    · simp only [hw, and_false, ↓reduceIte, Nat.zero_add]
      cases hs : bs.entries[k]? with
      | none => simp [FixedWindow.usedIn, hs] at hih ⊢; omega
      | some p =>
        by_cases hw0 : p.1 = w
        · have hz := FixedWindow.admittedCostInWindow_eq_zero_of_all cfg k w
            (runTrace cfg maxKeys (step cfg maxKeys now k' cost bs).2 rest).1
            fun e he _ heq ↦ hw <| le_antisymm
              (heq ▸ hle_now e.1 (runTrace_fst_mem _ _ _ _ he))
              (hw0 ▸ hmono (now, k', cost) List.mem_cons_self k p.1 p.2 hs)
          rw [hz, Nat.add_zero]; exact FixedWindow.usedIn_le_limit hlim k w
        · have h0 : FixedWindow.usedIn (fun x : Key ↦ bs.entries[x]?) k w = 0 := by
            simp [FixedWindow.usedIn, hs, hw0]
          omega

/-- **Global bounded window bound.** For any trace with globally nondecreasing window identifiers
starting from an empty `BoundedWindow.State`, the total admitted cost for every key `k` in every
window `w` is at most `cfg.limit`, even under eviction. -/
theorem admittedCostInWindow_runTrace_le_of_monotone [LawfulBEq Key] [LawfulHashable Key]
    [DecidableEq Key] [PartialOrder Win] (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (reqs : List (Time × Key × Nat))
    (hsorted : (reqs.map fun r ↦ cfg.windowOf r.1).Pairwise (· ≤ ·))
    (k : Key) (w : Win) :
    FixedWindow.admittedCostInWindow cfg k w (runTrace cfg maxKeys {} reqs).1 ≤ cfg.limit := by
  have h := runTrace_monotone_aux cfg maxKeys {} k w reqs
    (fun _ _ _ hs ↦ by simp at hs) hsorted (fun _ _ _ _ _ hs ↦ by simp at hs)
  have hempty : FixedWindow.usedIn (fun x : Key ↦ ({} : State Key Win).entries[x]?) k w = 0 := by
    simp [FixedWindow.usedIn]
  omega

private theorem step_preserves_allMem [LawfulBEq Key] [LawfulHashable Key]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (now : Time) (k : Key) (cost : Nat)
    (bs : State Key Win) (hall : ∀ x, x ∈ bs.entries) :
    ∀ x, x ∈ (step cfg maxKeys now k cost bs).2.entries := by
  rcases bs with ⟨st, le⟩
  have hnone : st[k]? ≠ none := by simp [hall k]
  refine step_cases (P := fun r ↦ ∀ x, x ∈ r.2.entries)
    cfg maxKeys now k cost st le
    (fun _ _ _ _ x ↦ Std.HashMap.mem_insert.mpr (.inr (hall x)))
    (fun _ _ _ _ ↦ hall)
    (fun hg ↦ absurd hg hnone) (fun hg ↦ absurd hg hnone) (fun hg ↦ absurd hg hnone)

end StepProofs

end BoundedWindow

/-- Pure stateful `RateLimitE` handler backed by `BoundedWindow.step`. -/
@[simps]
def boundedFixedWindow {Key Win Time : Type} [BEq Key] [Hashable Key] [DecidableEq Win]
    {m : Type → Type v} [Functor m]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (clock : m Time) :
    Handler.Stateful m (BoundedWindow.State Key Win) (RateLimitE Key Time) where
  toFun q := StateT.mk fun bs ↦
    (fun now ↦ BoundedWindow.step cfg maxKeys now q.1 q.2 bs) <$> clock

/-- When capacity suffices for every absent key (for example, any key domain with cardinality at
most `maxKeys`), `boundedFixedWindow` projects directly onto `fixedWindow` via `entries[·]?`. -/
theorem boundedFixedWindow_isProjection {Key Win Time : Type} [BEq Key] [Hashable Key]
    [LawfulBEq Key] [LawfulHashable Key] [DecidableEq Key] [DecidableEq Win]
    {m : Type → Type v} [Monad m] [LawfulMonad m] [MonadAttach m]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (clock : m Time)
    (hCap : ∀ (st : Std.HashMap Key (Win × Nat)) (k : Key), k ∉ st → st.size < maxKeys) :
    Handler.Stateful.IsProjection (boundedFixedWindow cfg maxKeys clock)
      (fixedWindow cfg clock) (fun _ ↦ True)
      (fun (bs : BoundedWindow.State Key Win) (x : Key) ↦ bs.entries[x]?) := by
  refine Handler.Stateful.IsProjection.of_map_run fun q bs ↦ ?_
  simp only [boundedFixedWindow_apply, fixedWindow_apply, StateT.run, StateT.mk, Functor.map_map]
  refine congrArg (· <$> clock) (funext fun now ↦ ?_)
  exact BoundedWindow.step_eq_of_mem_or_lt cfg maxKeys now q.1 q.2 bs
    (if hm : q.1 ∈ bs.entries then .inl hm else .inr (hCap bs.entries q.1 hm))

/-- On pre-populated states containing every key in `Key`, `boundedFixedWindow` projects onto
`fixedWindow` without any capacity assumption because existing-key updates never evict. -/
theorem boundedFixedWindow_isProjection_of_allMem {Key Win Time : Type} [BEq Key] [Hashable Key]
    [LawfulBEq Key] [LawfulHashable Key] [DecidableEq Key] [DecidableEq Win]
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    [MonadAttach m] [ExactMonadAttach m]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat) (clock : m Time) :
    Handler.Stateful.IsProjection (boundedFixedWindow cfg maxKeys clock)
      (fixedWindow cfg clock) (fun bs ↦ ∀ k, k ∈ bs.entries)
      (fun (bs : BoundedWindow.State Key Win) (x : Key) ↦ bs.entries[x]?) where
  preserves_inv q bs hall r hr := by
    simp only [boundedFixedWindow_apply, StateT.run, StateT.mk] at hr
    rw [MonadAttach.support_map] at hr
    rcases hr with ⟨now, _, rfl⟩
    exact BoundedWindow.step_preserves_allMem cfg maxKeys now q.1 q.2 bs hall
  map_run q bs hall := by
    simp only [boundedFixedWindow_apply, fixedWindow_apply, StateT.run, StateT.mk, Functor.map_map]
    exact congrArg (· <$> clock) (funext fun now ↦
      BoundedWindow.step_eq_of_mem_or_lt cfg maxKeys now q.1 q.2 bs (.inl (hall q.1)))

/-- Default upper bound on distinct tracked keys in `concurrentBoundedWindow`. -/
def defaultMaxLimiterKeys : Nat := 16384

/-- Thread-safe, bounded, evicting `IO` handler for `RateLimitE Key Retry` backed by a `Std.Mutex`
protecting a `BoundedWindow.State Key Win`. Reads `clock` inside the mutex critical section so
global window timestamps remain nondecreasing under concurrency, delegates state updates to
`BoundedWindow.step` via `modifyGet`, and transforms `(now, windowEnd)` through `toRetry`. -/
@[simps]
def concurrentBoundedWindow {Key Win Time Retry : Type}
    [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (clock : IO Time)
    (toRetry : Time → Time → Retry)
    (state : Std.Mutex (BoundedWindow.State Key Win))
    (maxKeys : Nat := defaultMaxLimiterKeys) :
    Handler IO (RateLimitE Key Retry) where
  toFun q := state.atomically do
    let now ← liftM clock
    let dec ← modifyGet (BoundedWindow.step cfg maxKeys now q.1 q.2)
    pure (match dec with
      | .allow => .allow
      | .deny retryAt => .deny (toRetry now retryAt))

/-- Allocate a fresh bounded, evicting mutex-protected fixed-window limiter handler in `IO`,
initialized empty so `entries.size ≤ maxKeys` holds unconditionally across all requests. -/
def mkConcurrentBoundedWindow {Key Win Time Retry : Type}
    [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (clock : IO Time)
    (toRetry : Time → Time → Retry)
    (maxKeys : Nat := defaultMaxLimiterKeys) :
    IO (Handler IO (RateLimitE Key Retry)) := do
  let state ← Std.Mutex.new ({} : BoundedWindow.State Key Win)
  pure (concurrentBoundedWindow cfg clock toRetry state maxKeys)

end PolyFunServer.Throttle
