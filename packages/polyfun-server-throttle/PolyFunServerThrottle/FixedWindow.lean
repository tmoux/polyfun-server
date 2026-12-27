module

public import PolyFunServerThrottle.Middleware

/-!
# Fixed-window reference rate limiter

A pure, in-memory fixed-window rate limiter implementing `RateLimitE Key Time`. Each key
tracks the active window `w` and the cost `used` already admitted during `w`. A request in
window `w` is allowed iff `used + cost ≤ limit`; otherwise it is denied with
`retryAt := cfg.windowEnd w` and the state is unchanged.

## Main definitions

* `FixedWindowConfig`, `WindowState`, `usedIn`, `step`.
* `WithinLimit`, `admittedCost`, `runTrace`, `admittedCostInWindow`.
* `fixedWindow`: stateful handler for `RateLimitE Key Time` given any `ClockE Time` handler.

## Main statements

* `step_allow_iff`, `step_deny_iff`: exact admission characterization (no false positives).
* `withinLimit_empty`, `step_preserves_withinLimit`, `runTrace_withinLimit`.
* `runTrace_usedIn_eq`, `runTrace_admittedCost_le`: admitted cost in a single window never
  exceeds `limit`.
* `runTrace_monotone_admittedCost_le`: for any trace with monotone window timestamps, the
  total admitted cost for every key in every window never exceeds `limit`.
* `fixedWindow_apply_const`: running `fixedWindow` with a constant clock agrees with `step`.
-/

@[expose] public section

universe v

namespace PolyFunServer.Throttle

open PFunctor PolyFunServer.Core

/-- Configuration for a fixed-window rate limiter. -/
structure FixedWindowConfig (Win Time : Type) where
  /-- Maximum total cost admitted per key per window. -/
  limit : Nat
  /-- Maps a timestamp to the window containing it. -/
  windowOf : Time → Win
  /-- Maps a window to the retry timestamp returned on denial. -/
  windowEnd : Win → Time

/-- Per-key fixed-window counters: the last active window and the cost admitted in it. -/
abbrev WindowState (Key Win : Type) := Key → Option (Win × Nat)

/-- Empty fixed-window state with no recorded usage. -/
def WindowState.empty {Key Win : Type} : WindowState Key Win := fun _ ↦ none

/-- Usage recorded for key `k` in window `w` (`0` if `k` has no entry or a different window). -/
def usedIn {Key Win : Type} [DecidableEq Win] (st : WindowState Key Win) (k : Key) (w : Win) :
    Nat :=
  match st k with
  | some (w', u) => if w' = w then u else 0
  | none => 0

/-- Pure fixed-window transition for a single request at time `now`. -/
def step {Key Win Time : Type} [DecidableEq Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (st : WindowState Key Win)
    (now : Time) (k : Key) (cost : Nat) : Decision Time × WindowState Key Win :=
  let w := cfg.windowOf now
  let used := usedIn st k w
  if used + cost ≤ cfg.limit then
    (.allow, fun k' ↦ if k' = k then some (w, used + cost) else st k')
  else
    (.deny (cfg.windowEnd w), st)

/-- Every counter stored in `st` is at most `cfg.limit`. -/
def WithinLimit {Key Win Time : Type} (cfg : FixedWindowConfig Win Time)
    (st : WindowState Key Win) : Prop :=
  ∀ k w u, st k = some (w, u) → u ≤ cfg.limit

/-- Cost admitted by a decision (`cost` if allowed, `0` if denied). -/
def admittedCost {Time : Type} : Decision Time → Nat → Nat
  | .allow, cost => cost
  | .deny _, _ => 0

/-- Run a sequence of `(time, key, cost)` requests through `step`, recording each decision. -/
def runTrace {Key Win Time : Type} [DecidableEq Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (st : WindowState Key Win) :
    List (Time × Key × Nat) → List ((Time × Key × Nat) × Decision Time) × WindowState Key Win
  | [] => ([], st)
  | (now, k, cost) :: rest =>
    let (d, st') := step cfg st now k cost
    let (out, stFinal) := runTrace cfg st' rest
    (((now, k, cost), d) :: out, stFinal)

/-- Total admitted cost for key `k` in window `w` across a recorded trace. -/
def admittedCostInWindow {Key Win Time : Type} [DecidableEq Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (k : Key) (w : Win) :
    List ((Time × Key × Nat) × Decision Time) → Nat
  | [] => 0
  | ((now, k', cost), d) :: rest =>
    (if k' = k ∧ cfg.windowOf now = w then admittedCost d cost else 0) +
      admittedCostInWindow cfg k w rest

/-- Stateful `RateLimitE` handler backed by the fixed-window state machine and a `ClockE`
handler. Pass `Handler.id (ClockE Time)` to leave the clock as an effect in
`FreeM (ClockE Time)`. -/
@[simps]
def fixedWindow {Key Win Time : Type} [DecidableEq Key] [DecidableEq Win]
    {m : Type → Type v} [Functor m]
    (cfg : FixedWindowConfig Win Time) (clock : Handler m (ClockE Time)) :
    Handler.Stateful m (WindowState Key Win) (RateLimitE Key Time) where
  toFun q := StateT.mk fun st ↦
    (fun now ↦ step cfg st now q.1 q.2) <$> clock PUnit.unit

section Proofs

variable {Key Win Time : Type} [DecidableEq Key] [DecidableEq Win]

/-- Exact admission characterization (no false positives): `step` allows iff adding `cost`
to the key's usage in the current window stays within `cfg.limit`. -/
theorem step_allow_iff (cfg : FixedWindowConfig Win Time) (st : WindowState Key Win)
    (now : Time) (k : Key) (cost : Nat) :
    (step cfg st now k cost).1 = .allow ↔ usedIn st k (cfg.windowOf now) + cost ≤ cfg.limit := by
  unfold step
  dsimp only
  split <;> simp_all

/-- Exact denial characterization: `step` denies with `windowEnd` iff adding `cost` would
exceed `cfg.limit`. -/
theorem step_deny_iff (cfg : FixedWindowConfig Win Time) (st : WindowState Key Win)
    (now : Time) (k : Key) (cost : Nat) :
    (step cfg st now k cost).1 = .deny (cfg.windowEnd (cfg.windowOf now)) ↔
      cfg.limit < usedIn st k (cfg.windowOf now) + cost := by
  unfold step
  dsimp only
  split <;> simp_all

omit [DecidableEq Key] [DecidableEq Win] in
/-- The empty state satisfies `WithinLimit`. -/
theorem withinLimit_empty (cfg : FixedWindowConfig Win Time) :
    WithinLimit cfg (WindowState.empty (Key := Key) (Win := Win)) := by
  intro _ _ _ h
  cases h

omit [DecidableEq Key] in
/-- If `st` satisfies `WithinLimit`, then `usedIn st k w ≤ cfg.limit` for every key and
window. -/
theorem usedIn_le_limit {cfg : FixedWindowConfig Win Time} {st : WindowState Key Win}
    (hlim : WithinLimit cfg st) (k : Key) (w : Win) :
    usedIn st k w ≤ cfg.limit := by
  unfold usedIn
  cases h : st k with
  | none => exact Nat.zero_le _
  | some p =>
    obtain ⟨w', u⟩ := p
    dsimp only
    split
    · exact hlim k w' u h
    · exact Nat.zero_le _

/-- `step` preserves `WithinLimit`. -/
theorem step_preserves_withinLimit (cfg : FixedWindowConfig Win Time) (st : WindowState Key Win)
    (now : Time) (k : Key) (cost : Nat) (hlim : WithinLimit cfg st) :
    WithinLimit cfg (step cfg st now k cost).2 := by
  unfold step
  dsimp only
  split
  · rename_i hle
    intro k' w' u' h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hle
    · exact hlim k' w' u' h
  · exact hlim

/-- Running any trace preserves `WithinLimit`. -/
theorem runTrace_withinLimit (cfg : FixedWindowConfig Win Time) (st : WindowState Key Win)
    (reqs : List (Time × Key × Nat)) (hlim : WithinLimit cfg st) :
    WithinLimit cfg (runTrace cfg st reqs).2 := by
  induction reqs generalizing st with
  | nil => exact hlim
  | cons r rest ih =>
    obtain ⟨now, k, cost⟩ := r
    exact ih _ (step_preserves_withinLimit cfg st now k cost hlim)

/-- When every request for `k` falls in window `w`, `usedIn` after the trace equals the
initial usage plus the total admitted cost for `k` in `w`. -/
theorem runTrace_usedIn_eq (cfg : FixedWindowConfig Win Time) (st : WindowState Key Win)
    (k : Key) (w : Win) (reqs : List (Time × Key × Nat))
    (hsame : ∀ r ∈ reqs, r.2.1 = k → cfg.windowOf r.1 = w) :
    usedIn (runTrace cfg st reqs).2 k w =
      usedIn st k w + admittedCostInWindow cfg k w (runTrace cfg st reqs).1 := by
  induction reqs generalizing st with
  | nil => simp [runTrace, admittedCostInWindow]
  | cons r rest ih =>
    obtain ⟨now, k', cost⟩ := r
    have hrest : ∀ r' ∈ rest, r'.2.1 = k → cfg.windowOf r'.1 = w :=
      fun r' hr' hk' ↦ hsame r' (List.mem_cons_of_mem _ hr') hk'
    dsimp only [runTrace, admittedCostInWindow]
    by_cases hk : k' = k
    · subst hk
      have hw : cfg.windowOf now = w := hsame (now, k', cost) List.mem_cons_self rfl
      unfold step
      dsimp only
      by_cases hle : usedIn st k' w + cost ≤ cfg.limit
      · simp only [hw, hle, ↓reduceIte, true_and, admittedCost]
        have hused : usedIn (fun x ↦ if x = k' then some (w, usedIn st k' w + cost) else st x)
            k' w = usedIn st k' w + cost := by simp [usedIn]
        rw [ih _ hrest, hused]
        omega
      · simp only [hw, hle, ↓reduceIte, true_and, admittedCost, Nat.zero_add]
        exact ih _ hrest
    · have hst : usedIn (step cfg st now k' cost).2 k w = usedIn st k w := by
        unfold step
        dsimp only
        split
        · simp [usedIn, Ne.symm hk]
        · rfl
      rw [ih _ hrest, hst]
      simp [hk]

/-- For any trace starting from `WindowState.empty` in which all requests for `k` fall in
window `w`, the total admitted cost for `k` in `w` is at most `cfg.limit`. -/
theorem runTrace_admittedCost_le (cfg : FixedWindowConfig Win Time)
    (k : Key) (w : Win) (reqs : List (Time × Key × Nat))
    (hsame : ∀ r ∈ reqs, r.2.1 = k → cfg.windowOf r.1 = w) :
    admittedCostInWindow cfg k w (runTrace cfg WindowState.empty reqs).1 ≤ cfg.limit := by
  have heq := runTrace_usedIn_eq cfg WindowState.empty k w reqs hsame
  have hlim := usedIn_le_limit (runTrace_withinLimit cfg WindowState.empty reqs
    (withinLimit_empty cfg)) k w
  have hempty : usedIn (WindowState.empty (Key := Key) (Win := Win)) k w = 0 := rfl
  omega

private theorem admittedCostInWindow_eq_zero (cfg : FixedWindowConfig Win Time)
    (st : WindowState Key Win) (k : Key) (w : Win) (reqs : List (Time × Key × Nat))
    (hne : ∀ r ∈ reqs, cfg.windowOf r.1 ≠ w) :
    admittedCostInWindow cfg k w (runTrace cfg st reqs).1 = 0 := by
  induction reqs generalizing st with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨now, k', cost⟩ := r
    have hhead : cfg.windowOf now ≠ w := hne (now, k', cost) List.mem_cons_self
    have hrest : ∀ r' ∈ rest, cfg.windowOf r'.1 ≠ w :=
      fun r' hr' ↦ hne r' (List.mem_cons_of_mem _ hr')
    simp only [runTrace, admittedCostInWindow, hhead, and_false, ↓reduceIte, Nat.zero_add]
    exact ih _ hrest

private theorem runTrace_monotone_aux [PartialOrder Win] (cfg : FixedWindowConfig Win Time)
    (st : WindowState Key Win) (k : Key) (w : Win) (reqs : List (Time × Key × Nat))
    (hlim : WithinLimit cfg st)
    (hsorted : (reqs.map fun r ↦ cfg.windowOf r.1).Pairwise (· ≤ ·))
    (hmono : ∀ r ∈ reqs, ∀ w' u', st k = some (w', u') → w' ≤ cfg.windowOf r.1) :
    usedIn st k w + admittedCostInWindow cfg k w (runTrace cfg st reqs).1 ≤ cfg.limit := by
  induction reqs generalizing st with
  | nil =>
    simp only [runTrace, admittedCostInWindow, Nat.add_zero]
    exact usedIn_le_limit hlim k w
  | cons r rest ih =>
    obtain ⟨now, k', cost⟩ := r
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hsorted
    obtain ⟨hle_rest, hsorted_rest⟩ := hsorted
    have hle_now : ∀ r' ∈ rest, cfg.windowOf now ≤ cfg.windowOf r'.1 :=
      fun r' hr' ↦ hle_rest _ ⟨r', hr', rfl⟩
    have hlim' : WithinLimit cfg (step cfg st now k' cost).2 :=
      step_preserves_withinLimit cfg st now k' cost hlim
    dsimp only [runTrace, admittedCostInWindow]
    by_cases hk : k' = k
    · subst hk
      by_cases hw : cfg.windowOf now = w
      · unfold step
        dsimp only
        rw [hw]
        by_cases hle : usedIn st k' w + cost ≤ cfg.limit
        · simp only [hle, ↓reduceIte, true_and, admittedCost]
          have hused' : usedIn
              (fun x ↦ if x = k' then some (w, usedIn st k' w + cost) else st x) k' w =
              usedIn st k' w + cost := by simp [usedIn]
          have hmono' : ∀ r' ∈ rest, ∀ w' u',
              (if k' = k' then some (w, usedIn st k' w + cost) else st k') = some (w', u') →
                w' ≤ cfg.windowOf r'.1 := by
            intro r' hr' w' u' hs
            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, _⟩
            exact hw ▸ hle_now r' hr'
          have hlim_step : WithinLimit cfg
              (fun x ↦ if x = k' then some (w, usedIn st k' w + cost) else st x) := by
            simpa [step, hle, hw] using hlim'
          have hih := ih _ hlim_step hsorted_rest hmono'
          rw [hused'] at hih
          omega
        · simp only [hle, ↓reduceIte, true_and, admittedCost, Nat.zero_add]
          have hmono' : ∀ r' ∈ rest, ∀ w' u', st k' = some (w', u') → w' ≤ cfg.windowOf r'.1 :=
            fun r' hr' ↦ hmono r' (List.mem_cons_of_mem _ hr')
          exact ih st hlim hsorted_rest hmono'
      · unfold step
        dsimp only
        by_cases hle : usedIn st k' (cfg.windowOf now) + cost ≤ cfg.limit
        · simp only [hle, ↓reduceIte, hw, and_false, Nat.zero_add]
          have hmono' : ∀ r' ∈ rest, ∀ w' u',
              (if k' = k' then some (cfg.windowOf now, usedIn st k' (cfg.windowOf now) + cost)
                else st k') = some (w', u') → w' ≤ cfg.windowOf r'.1 := by
            intro r' hr' w' u' hs
            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, _⟩
            exact hle_now r' hr'
          have hlim_step : WithinLimit cfg
              (fun x ↦ if x = k' then some (cfg.windowOf now,
                usedIn st k' (cfg.windowOf now) + cost) else st x) := by
            simpa [step, hle] using hlim'
          cases hs : st k' with
          | none =>
            have hih := ih _ hlim_step hsorted_rest hmono'
            have hzero1 : usedIn st k' w = 0 := by simp [usedIn, hs]
            have hzero2 : usedIn (fun x ↦ if x = k' then some (cfg.windowOf now,
                usedIn st k' (cfg.windowOf now) + cost) else st x) k' w = 0 := by
              simp [usedIn, hw]
            rw [hzero2, Nat.zero_add] at hih
            rw [hzero1, Nat.zero_add]
            exact hih
          | some p =>
            obtain ⟨w0, u0⟩ := p
            by_cases hw0 : w0 = w
            · subst hw0
              have hne_rest : ∀ r' ∈ rest, cfg.windowOf r'.1 ≠ w0 := by
                intro r' hr' heq
                have h1 : w0 ≤ cfg.windowOf now :=
                  hmono (now, k', cost) List.mem_cons_self w0 u0 hs
                have h2 : cfg.windowOf now ≤ w0 := heq ▸ hle_now r' hr'
                exact hw (le_antisymm h2 h1)
              have hzero_rest := admittedCostInWindow_eq_zero cfg
                (fun x ↦ if x = k' then some (cfg.windowOf now,
                  usedIn st k' (cfg.windowOf now) + cost) else st x) k' w0 rest hne_rest
              rw [hzero_rest, Nat.add_zero]
              exact usedIn_le_limit hlim k' w0
            · have hih := ih _ hlim_step hsorted_rest hmono'
              have hzero1 : usedIn st k' w = 0 := by simp [usedIn, hs, hw0]
              have hzero2 : usedIn (fun x ↦ if x = k' then some (cfg.windowOf now,
                  usedIn st k' (cfg.windowOf now) + cost) else st x) k' w = 0 := by
                simp [usedIn, hw]
              rw [hzero2, Nat.zero_add] at hih
              rw [hzero1, Nat.zero_add]
              exact hih
        · simp only [hle, ↓reduceIte, hw, and_false, Nat.zero_add]
          have hmono' : ∀ r' ∈ rest, ∀ w' u', st k' = some (w', u') → w' ≤ cfg.windowOf r'.1 :=
            fun r' hr' ↦ hmono r' (List.mem_cons_of_mem _ hr')
          exact ih st hlim hsorted_rest hmono'
    · have hst_k : (step cfg st now k' cost).2 k = st k := by
        unfold step
        dsimp only
        split
        · simp [Ne.symm hk]
        · rfl
      have hused' : usedIn (step cfg st now k' cost).2 k w = usedIn st k w := by
        simp [usedIn, hst_k]
      have hmono' : ∀ r' ∈ rest, ∀ w' u',
          (step cfg st now k' cost).2 k = some (w', u') → w' ≤ cfg.windowOf r'.1 := by
        rw [hst_k]
        exact fun r' hr' ↦ hmono r' (List.mem_cons_of_mem _ hr')
      have hih := ih _ hlim' hsorted_rest hmono'
      rw [hused'] at hih
      simp only [hk, false_and, ↓reduceIte, Nat.zero_add]
      exact hih

/-- **Window bound.** For any trace whose window identifiers are nondecreasing, starting from
`WindowState.empty`, the total cost admitted for any key `k` in any window `w` is at most
`cfg.limit`. -/
theorem runTrace_monotone_admittedCost_le [PartialOrder Win]
    (cfg : FixedWindowConfig Win Time) (reqs : List (Time × Key × Nat))
    (hsorted : (reqs.map fun r ↦ cfg.windowOf r.1).Pairwise (· ≤ ·))
    (k : Key) (w : Win) :
    admittedCostInWindow cfg k w (runTrace cfg WindowState.empty reqs).1 ≤ cfg.limit := by
  have h := runTrace_monotone_aux cfg WindowState.empty k w reqs
    (withinLimit_empty cfg) hsorted (fun _ _ _ _ hs ↦ by cases hs)
  have hempty : usedIn (WindowState.empty (Key := Key) (Win := Win)) k w = 0 := rfl
  rwa [hempty, Nat.zero_add] at h

/-- Running `fixedWindow` with a constant clock agrees with `step`. -/
theorem fixedWindow_apply_const {m : Type → Type v} [Monad m] [LawfulMonad m]
    (cfg : FixedWindowConfig Win Time) (now : Time) (k : Key) (cost : Nat)
    (st : WindowState Key Win) :
    (fixedWindow cfg (ClockE.const (m := m) now) (k, cost)).run st =
      pure (step cfg st now k cost) := by
  simp [fixedWindow, StateT.run, StateT.mk]

end Proofs

end PolyFunServer.Throttle
