module

public import PolyFunServer.Throttle.Middleware

/-!
# Fixed-window reference rate limiter

A pure, in-memory fixed-window rate limiter implementing `RateLimitE Key Time`. Each key
tracks the active window `w` and the cost `used` already admitted during `w`. A request in
window `w` is allowed iff `used + cost ≤ limit`; otherwise it is denied with
`retryAt := cfg.windowEnd w` and the state is unchanged.

## Main definitions

* `FixedWindowConfig`, `FixedWindowConfig.ofDuration`, `FixedWindowConfig.perMillis`,
  `FixedWindowConfig.perSeconds`, `delaySeconds`, `delaySecondsFromMillis`.
* `FixedWindow.State`, `FixedWindow.empty`, `FixedWindow.usedIn`, `FixedWindow.step`,
  `FixedWindow.WithinLimit`, `FixedWindow.admittedCost`, `FixedWindow.runTrace`,
  `FixedWindow.admittedCostInWindow`.
* `fixedWindow`: stateful handler for `RateLimitE Key Time` given any time-reading action
  `clock : m Time`.

## Main statements

* `FixedWindow.step_allow_iff`, `FixedWindow.step_deny_iff`: exact admission characterization.
* `FixedWindow.withinLimit_empty`, `FixedWindow.withinLimit_step`,
  `FixedWindow.withinLimit_runTrace`.
* `FixedWindow.usedIn_runTrace_eq`, `FixedWindow.admittedCostInWindow_runTrace_le`: admitted cost
  in a single window never exceeds `limit`.
* `FixedWindow.admittedCostInWindow_runTrace_le_of_keyMonotone`,
  `FixedWindow.admittedCostInWindow_runTrace_le_of_monotone`: for any trace with per-key (or
  globally) nondecreasing window timestamps, the total admitted cost for every key in every window
  never exceeds `limit`.
* `fixedWindow_apply_const`: running `fixedWindow` with a constant clock agrees with
  `FixedWindow.step`.
-/

@[expose] public section

universe u v

namespace PolyFunServer.Throttle

open PFunctor PolyFunServer.Core

/-- Configuration for a fixed-window rate limiter. -/
structure FixedWindowConfig (Win Time : Type u) where
  /-- Maximum total cost admitted per key per window. -/
  limit : Nat
  /-- Maps a timestamp to the window containing it. -/
  windowOf : Time → Win
  /-- Maps a window to the retry timestamp returned on denial. -/
  windowEnd : Win → Time

namespace FixedWindowConfig

/-- Fixed-window configuration allowing `limit` units per window of `duration` ticks (clamped to
at least `1`). -/
def ofDuration (limit duration : Nat) : FixedWindowConfig Nat Nat :=
  let w := max 1 duration
  { limit := limit
    windowOf := fun t ↦ t / w
    windowEnd := fun win ↦ (win + 1) * w }

/-- Fixed-window configuration allowing `limit` units per `windowMs`-millisecond window (clamped
to at least `1` ms). -/
abbrev perMillis (limit windowMs : Nat) : FixedWindowConfig Nat Nat :=
  ofDuration limit windowMs

/-- Fixed-window configuration allowing `limit` units per `windowSec`-second window (clamped to
at least `1` s). -/
abbrev perSeconds (limit windowSec : Nat) : FixedWindowConfig Nat Nat :=
  ofDuration limit windowSec

end FixedWindowConfig

/-- Relative `delay-seconds` from two second-resolution timestamps `(now, retryAt)`. -/
def delaySeconds (now retryAt : Nat) : Nat :=
  retryAt - now

/-- Ceiling relative `delay-seconds` from two millisecond-resolution timestamps `(now, retryAt)`,
suitable for pairing a millisecond monotonic clock with RFC 9110 `Retry-After`. -/
def delaySecondsFromMillis (now retryAt : Nat) : Nat :=
  (retryAt - now + 999) / 1000

namespace FixedWindow

/-- Per-key fixed-window counters: the last active window and the cost admitted in it. -/
abbrev State (Key Win : Type u) := Key → Option (Win × Nat)

/-- Empty fixed-window state with no recorded usage. -/
def empty {Key Win : Type u} : State Key Win := fun _ ↦ none

/-- Usage recorded for key `k` in window `w` (`0` if `k` has no entry or a different window). -/
def usedIn {Key Win : Type u} [DecidableEq Win] (st : State Key Win) (k : Key) (w : Win) :
    Nat :=
  match st k with
  | some (w', u) => if w' = w then u else 0
  | none => 0

/-- Pure fixed-window transition for a single request at time `now`. -/
def step {Key Win Time : Type u} [DecidableEq Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (now : Time) (k : Key) (cost : Nat) : RateDecision Time × State Key Win :=
  let w := cfg.windowOf now
  let used := usedIn st k w
  if used + cost ≤ cfg.limit then
    (.allow, fun k' ↦ if k' = k then some (w, used + cost) else st k')
  else
    (.deny (cfg.windowEnd w), st)

/-- Every counter stored in `st` is at most `cfg.limit`. -/
def WithinLimit {Key Win Time : Type u} (cfg : FixedWindowConfig Win Time)
    (st : State Key Win) : Prop :=
  ∀ k w u, st k = some (w, u) → u ≤ cfg.limit

/-- Cost admitted by a decision (`cost` if allowed, `0` if denied). -/
def admittedCost {Time : Type u} : RateDecision Time → Nat → Nat
  | .allow, cost => cost
  | .deny _, _ => 0

/-- Run a sequence of `(time, key, cost)` requests through `step`, recording each decision. -/
def runTrace {Key Win Time : Type u} [DecidableEq Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (st : State Key Win) :
    List (Time × Key × Nat) → List ((Time × Key × Nat) × RateDecision Time) × State Key Win
  | [] => ([], st)
  | (now, k, cost) :: rest =>
    let (d, st') := step cfg st now k cost
    let (out, stFinal) := runTrace cfg st' rest
    (((now, k, cost), d) :: out, stFinal)

/-- Total admitted cost for key `k` in window `w` across a recorded trace. -/
def admittedCostInWindow {Key Win Time : Type u} [DecidableEq Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (k : Key) (w : Win) :
    List ((Time × Key × Nat) × RateDecision Time) → Nat
  | [] => 0
  | ((now, k', cost), d) :: rest =>
    (if k' = k ∧ cfg.windowOf now = w then admittedCost d cost else 0) +
      admittedCostInWindow cfg k w rest

section StateProofs

variable {Key Win Time : Type u}

/-- The empty state satisfies `WithinLimit`. -/
theorem withinLimit_empty (cfg : FixedWindowConfig Win Time) :
    WithinLimit cfg (empty (Key := Key) (Win := Win)) :=
  fun _ _ _ h ↦ nomatch h

/-- If `st` satisfies `WithinLimit`, then `usedIn st k w ≤ cfg.limit` for every key and
window. -/
theorem usedIn_le_limit [DecidableEq Win] {cfg : FixedWindowConfig Win Time}
    {st : State Key Win} (hlim : WithinLimit cfg st) (k : Key) (w : Win) :
    usedIn st k w ≤ cfg.limit := by
  unfold usedIn
  cases h : st k with
  | none => exact Nat.zero_le _
  | some p =>
    dsimp only
    split
    · exact hlim k p.1 p.2 h
    · exact Nat.zero_le _

end StateProofs

section StepProofs

variable {Key Win Time : Type u} [DecidableEq Key] [DecidableEq Win]

/-- Exact admission characterization: `step` allows iff adding `cost` to the key's usage in
the current window stays within `cfg.limit`. -/
theorem step_allow_iff (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (now : Time) (k : Key) (cost : Nat) :
    (step cfg st now k cost).1 = .allow ↔ usedIn st k (cfg.windowOf now) + cost ≤ cfg.limit := by
  unfold step; dsimp only; split <;> simp_all

/-- Exact denial characterization: `step` denies with `windowEnd` iff adding `cost` would
exceed `cfg.limit`. -/
theorem step_deny_iff (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (now : Time) (k : Key) (cost : Nat) :
    (step cfg st now k cost).1 = .deny (cfg.windowEnd (cfg.windowOf now)) ↔
      cfg.limit < usedIn st k (cfg.windowOf now) + cost := by
  unfold step; dsimp only; split <;> simp_all

private theorem step_apply_ne (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (now : Time) {k' k : Key} (cost : Nat) (hne : k' ≠ k) :
    (step cfg st now k' cost).2 k = st k := by
  unfold step; dsimp only; split <;> simp [Ne.symm hne]

private theorem usedIn_step_ne (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (now : Time) {k' k : Key} (w : Win) (cost : Nat) (hne : k' ≠ k) :
    usedIn (step cfg st now k' cost).2 k w = usedIn st k w := by
  simp [usedIn, step_apply_ne cfg st now cost hne]

private theorem usedIn_step_same (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (now : Time) (k : Key) {w : Win} (cost : Nat) (hw : cfg.windowOf now = w) :
    usedIn (step cfg st now k cost).2 k w =
      usedIn st k w + admittedCost (step cfg st now k cost).1 cost := by
  unfold step; dsimp only; rw [hw]
  split <;> simp [usedIn, admittedCost]

private theorem step_window_mem (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (now : Time) (k : Key) (cost : Nat) {w' : Win} {u' : Nat}
    (hs : (step cfg st now k cost).2 k = some (w', u')) :
    st k = some (w', u') ∨ w' = cfg.windowOf now := by
  unfold step at hs; dsimp only at hs
  split at hs
  · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
    exact .inr hs.1.symm
  · exact .inl hs

/-- `step` preserves `WithinLimit`. -/
theorem withinLimit_step (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (now : Time) (k : Key) (cost : Nat) (hlim : WithinLimit cfg st) :
    WithinLimit cfg (step cfg st now k cost).2 := by
  unfold step; dsimp only
  split
  · rename_i hle
    intro k' w' u' h
    dsimp only at h
    split at h
    · rcases Option.some.inj h with ⟨_, _⟩; exact hle
    · exact hlim k' w' u' h
  · exact hlim

/-- Running any trace preserves `WithinLimit`. -/
theorem withinLimit_runTrace (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (reqs : List (Time × Key × Nat)) (hlim : WithinLimit cfg st) :
    WithinLimit cfg (runTrace cfg st reqs).2 := by
  induction reqs generalizing st with
  | nil => exact hlim
  | cons r rest ih => exact ih _ (withinLimit_step cfg st r.1 r.2.1 r.2.2 hlim)

/-- When every request for `k` falls in window `w`, `usedIn` after the trace equals the
initial usage plus the total admitted cost for `k` in `w`. -/
theorem usedIn_runTrace_eq (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (k : Key) (w : Win) (reqs : List (Time × Key × Nat))
    (hsame : ∀ r ∈ reqs, r.2.1 = k → cfg.windowOf r.1 = w) :
    usedIn (runTrace cfg st reqs).2 k w =
      usedIn st k w + admittedCostInWindow cfg k w (runTrace cfg st reqs).1 := by
  induction reqs generalizing st with
  | nil => simp [runTrace, admittedCostInWindow]
  | cons r rest ih =>
    obtain ⟨now, k', cost⟩ := r
    have hrest := fun r' hr' ↦ hsame r' (List.mem_cons_of_mem _ hr')
    dsimp only [runTrace, admittedCostInWindow]
    by_cases hk : k' = k
    · subst hk
      have hw := hsame (now, k', cost) List.mem_cons_self rfl
      rw [ih _ hrest, usedIn_step_same cfg st now k' cost hw]
      simp [hw, Nat.add_assoc]
    · rw [ih _ hrest, usedIn_step_ne cfg st now w cost hk]
      simp [hk]

/-- For any trace starting from `empty` in which all requests for `k` fall in window `w`, the
total admitted cost for `k` in `w` is at most `cfg.limit`. -/
theorem admittedCostInWindow_runTrace_le (cfg : FixedWindowConfig Win Time)
    (k : Key) (w : Win) (reqs : List (Time × Key × Nat))
    (hsame : ∀ r ∈ reqs, r.2.1 = k → cfg.windowOf r.1 = w) :
    admittedCostInWindow cfg k w (runTrace cfg empty reqs).1 ≤ cfg.limit := by
  have heq := usedIn_runTrace_eq cfg empty k w reqs hsame
  have hlim := usedIn_le_limit (withinLimit_runTrace cfg empty reqs (withinLimit_empty cfg)) k w
  have hempty : usedIn (empty (Key := Key) (Win := Win)) k w = 0 := rfl
  omega

/-- Generic zero-cost lemma over any recorded decision trace whose requests avoid `(k, w)`. -/
theorem admittedCostInWindow_eq_zero_of_all (cfg : FixedWindowConfig Win Time)
    (k : Key) (w : Win) (trace : List ((Time × Key × Nat) × RateDecision Time))
    (hne : ∀ e ∈ trace, e.1.2.1 = k → cfg.windowOf e.1.1 ≠ w) :
    admittedCostInWindow cfg k w trace = 0 := by
  induction trace with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨⟨now, k', cost⟩, d⟩ := e
    have hhead : ¬(k' = k ∧ cfg.windowOf now = w) :=
      fun ⟨hk, hw⟩ ↦ hne ((now, k', cost), d) List.mem_cons_self hk hw
    simp [admittedCostInWindow, hhead, ih fun e' he' ↦ hne e' (List.mem_cons_of_mem _ he')]

/-- Every entry recorded by `runTrace` comes from the input request list. -/
theorem runTrace_fst_mem (cfg : FixedWindowConfig Win Time) (st : State Key Win)
    (reqs : List (Time × Key × Nat)) {e : (Time × Key × Nat) × RateDecision Time}
    (he : e ∈ (runTrace cfg st reqs).1) : e.1 ∈ reqs := by
  induction reqs generalizing st with
  | nil => simp [runTrace] at he
  | cons r rest ih =>
    simp only [runTrace, List.mem_cons] at he ⊢
    exact he.elim (fun h ↦ .inl (h ▸ rfl)) (fun h ↦ .inr (ih _ h))

private theorem step_preserves_keyMono [Preorder Win] (cfg : FixedWindowConfig Win Time)
    (st : State Key Win) (now : Time) (k' k : Key) (cost : Nat)
    (rest : List (Time × Key × Nat))
    (hle : k' = k → ∀ r' ∈ rest, r'.2.1 = k → cfg.windowOf now ≤ cfg.windowOf r'.1)
    (hmono : ∀ r' ∈ rest, r'.2.1 = k → ∀ w' u', st k = some (w', u') → w' ≤ cfg.windowOf r'.1) :
    ∀ r' ∈ rest, r'.2.1 = k → ∀ w' u',
      (step cfg st now k' cost).2 k = some (w', u') → w' ≤ cfg.windowOf r'.1 := by
  intro r' hr' hk' w' u' hs
  by_cases hk : k' = k
  · subst hk
    rcases step_window_mem cfg st now k' cost hs with hold | rfl
    · exact hmono r' hr' hk' w' u' hold
    · exact hle rfl r' hr' hk'
  · rw [step_apply_ne cfg st now cost hk] at hs
    exact hmono r' hr' hk' w' u' hs

private theorem runTrace_keyMonotone_aux [PartialOrder Win] (cfg : FixedWindowConfig Win Time)
    (st : State Key Win) (k : Key) (w : Win) (reqs : List (Time × Key × Nat))
    (hlim : WithinLimit cfg st)
    (hsorted : ((reqs.filter fun r ↦ decide (r.2.1 = k)).map fun r ↦ cfg.windowOf r.1).Pairwise
      (· ≤ ·))
    (hmono : ∀ r ∈ reqs, r.2.1 = k → ∀ w' u', st k = some (w', u') → w' ≤ cfg.windowOf r.1) :
    usedIn st k w + admittedCostInWindow cfg k w (runTrace cfg st reqs).1 ≤ cfg.limit := by
  induction reqs generalizing st with
  | nil => simpa [runTrace, admittedCostInWindow] using usedIn_le_limit hlim k w
  | cons r rest ih =>
    obtain ⟨now, k', cost⟩ := r
    have hlim' := withinLimit_step cfg st now k' cost hlim
    dsimp only [runTrace, admittedCostInWindow]
    by_cases hk : k' = k
    · subst hk
      simp only [List.filter_cons, decide_true, ↓reduceIte, List.map_cons, List.pairwise_cons,
        List.mem_map, List.mem_filter, decide_eq_true_eq] at hsorted
      have hle_now : ∀ r' ∈ rest, r'.2.1 = k' → cfg.windowOf now ≤ cfg.windowOf r'.1 :=
        fun r' hr' hk' ↦ hsorted.1 _ ⟨r', ⟨hr', hk'⟩, rfl⟩
      have hmono' := step_preserves_keyMono cfg st now k' k' cost rest (fun _ ↦ hle_now)
        (fun r' hr' ↦ hmono r' (List.mem_cons_of_mem _ hr'))
      have hih := ih _ hlim' hsorted.2 hmono'
      by_cases hw : cfg.windowOf now = w
      · rw [usedIn_step_same cfg st now k' cost hw] at hih
        simp only [hw, and_self, ↓reduceIte]; omega
      · simp only [hw, and_false, ↓reduceIte, Nat.zero_add]
        cases hs : st k' with
        | none =>
          simp only [usedIn, hs, Nat.zero_add]; exact le_trans (Nat.le_add_left _ _) hih
        | some p =>
          by_cases hw0 : p.1 = w
          · have hz := admittedCostInWindow_eq_zero_of_all cfg k' w
              (runTrace cfg (step cfg st now k' cost).2 rest).1 fun e he hk' heq ↦
                hw <| le_antisymm (heq ▸ hle_now e.1 (runTrace_fst_mem _ _ _ he) hk')
                  (hw0 ▸ hmono (now, k', cost) List.mem_cons_self rfl p.1 p.2 hs)
            rw [hz, Nat.add_zero]; exact usedIn_le_limit hlim k' w
          · simp only [usedIn, hs, hw0, ↓reduceIte, Nat.zero_add]
            exact le_trans (Nat.le_add_left _ _) hih
    · simp only [List.filter_cons, hk, decide_false, Bool.false_eq_true, ↓reduceIte] at hsorted
      have hmono' := step_preserves_keyMono cfg st now k' k cost rest (fun h ↦ absurd h hk)
        (fun r' hr' ↦ hmono r' (List.mem_cons_of_mem _ hr'))
      have hih := ih _ hlim' hsorted hmono'
      rw [usedIn_step_ne cfg st now w cost hk] at hih
      simpa [hk] using hih

/-- **Per-key window bound.** For any trace whose window identifiers are nondecreasing for key
`k`, starting from `empty`, the total cost admitted for `k` in any window `w` is at most
`cfg.limit`. -/
theorem admittedCostInWindow_runTrace_le_of_keyMonotone [PartialOrder Win]
    (cfg : FixedWindowConfig Win Time) (reqs : List (Time × Key × Nat)) (k : Key)
    (hsorted : ((reqs.filter fun r ↦ decide (r.2.1 = k)).map fun r ↦ cfg.windowOf r.1).Pairwise
      (· ≤ ·))
    (w : Win) :
    admittedCostInWindow cfg k w (runTrace cfg empty reqs).1 ≤ cfg.limit := by
  have h := runTrace_keyMonotone_aux cfg empty k w reqs
    (withinLimit_empty cfg) hsorted (fun _ _ _ _ _ hs ↦ nomatch hs)
  have hempty : usedIn (empty (Key := Key) (Win := Win)) k w = 0 := rfl
  rwa [hempty, Nat.zero_add] at h

/-- **Global window bound.** For any trace whose window identifiers are nondecreasing, starting
from `empty`, the total cost admitted for any key `k` in any window `w` is at most `cfg.limit`. -/
theorem admittedCostInWindow_runTrace_le_of_monotone [PartialOrder Win]
    (cfg : FixedWindowConfig Win Time) (reqs : List (Time × Key × Nat))
    (hsorted : (reqs.map fun r ↦ cfg.windowOf r.1).Pairwise (· ≤ ·))
    (k : Key) (w : Win) :
    admittedCostInWindow cfg k w (runTrace cfg empty reqs).1 ≤ cfg.limit :=
  admittedCostInWindow_runTrace_le_of_keyMonotone cfg reqs k
    (hsorted.sublist (List.filter_sublist.map _)) w

end StepProofs

end FixedWindow

/-- Stateful `RateLimitE` handler backed by the fixed-window state machine and a clock action
`clock : m Time`. -/
@[simps]
def fixedWindow {Key Win Time : Type u} [DecidableEq Key] [DecidableEq Win]
    {m : Type u → Type v} [Functor m]
    (cfg : FixedWindowConfig Win Time) (clock : m Time) :
    Handler.Stateful m (FixedWindow.State Key Win) (RateLimitE Key Time) where
  toFun q := StateT.mk fun st ↦
    (fun now ↦ FixedWindow.step cfg st now q.1 q.2) <$> clock

/-- Running `fixedWindow` with a constant clock agrees with `FixedWindow.step`. -/
theorem fixedWindow_apply_const {Key Win Time : Type u} [DecidableEq Key] [DecidableEq Win]
    {m : Type u → Type v} [Applicative m] [LawfulApplicative m]
    (cfg : FixedWindowConfig Win Time) (now : Time) (k : Key) (cost : Nat)
    (st : FixedWindow.State Key Win) :
    (fixedWindow (m := m) cfg (pure now) (k, cost)).run st =
      pure (FixedWindow.step cfg st now k cost) := by
  simp [fixedWindow, StateT.run, StateT.mk]

end PolyFunServer.Throttle
