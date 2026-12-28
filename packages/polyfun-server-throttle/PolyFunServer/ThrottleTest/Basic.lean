import LSpec
import PolyFunServer.Throttle

/-!
# Tests for `polyfun-server-throttle`

Covers per-key fixed-window limiting with variable costs, denial without invoking the
application handler, independent buckets across keys, window resets, unkeyed bypass,
`Middleware.onLeft` scoping, `WithCtx` keying with `Middleware.andThen`, and proof
instantiations of `throttle_withinCharge`, `step_allow_iff`, and
`runTrace_monotone_admittedCost_le`.
-/

namespace PolyFunServer.ThrottleTest.Basic

open LSpec PFunctor PolyFunServer.Core PolyFunServer.Throttle

/-- Sample API: an endpoint taking a client key and a cost, returning a label. -/
abbrev WorkApi : PFunctor.{0, 0} := ⟨Option String × Nat, fun _ ↦ String⟩

/-- Health check endpoint left unthrottled via `Middleware.onLeft`. -/
abbrev HealthApi : PFunctor.{0, 0} := ⟨Unit, fun _ ↦ String⟩

/-- Counting application server that increments its call counter for each request handled. -/
def workServer : Handler (StateM Nat) WorkApi :=
  ⟨fun (k, _) ↦ modifyGet fun n ↦ (s!"ok:{k.getD "anon"}", n + 1)⟩

/-- Throttle configuration extracting the optional key and explicit request cost. -/
def workCfg : ThrottleConfig WorkApi String where
  key := Prod.fst
  cost := Prod.snd

/-- Fixed-window configuration: limit 3 per window of 10 time units. -/
def fwCfg : FixedWindowConfig Nat Nat where
  limit := 3
  windowOf t := t / 10
  windowEnd w := (w + 1) * 10

/-- Run one request against `workServer` wrapped with `throttle workCfg` and `fixedWindow`. -/
def runWork (now : Nat) (req : WorkApi.A) (st : WindowState String Nat) (calls : Nat) :
    Except (RateLimited Nat) String × WindowState String Nat × Nat :=
  let app : Handler (StateT (WindowState String Nat) (StateM Nat)) WorkApi :=
    Handler.Stateful.lift workServer
  let lim : Handler (StateT (WindowState String Nat) (StateM Nat)) (RateLimitE String Nat) :=
    fixedWindow (m := StateM Nat) fwCfg (pure now)
  let ((res, s'), calls') :=
    (((throttle workCfg).apply (Handler.sum app lim) req).run st).run calls
  (res, s', calls')

private def throttleCoreSpec : Spec :=
  describe "Core throttle middleware" do
    it "enforces per-key fixed window, variable costs, isolation, reset, and unkeyed bypass" do
      let (r1, s1, c1) := runWork 0 (some "alice", 2) WindowState.empty 0
      let (r2, s2, c2) := runWork 3 (some "alice", 2) s1 c1
      let (r3, s3, c3) := runWork 4 (some "alice", 1) s2 c2
      let (r4, s4, c4) := runWork 5 (some "bob", 3) s3 c3
      let (r5, _, c5) := runWork 10 (some "alice", 3) s4 c4
      expect ((r1 == .ok "ok:alice") && (c1 == 1) && (r2 == .error ⟨10⟩) && (c2 == 1) &&
        (r3 == .ok "ok:alice") && (c3 == 2) && (r4 == .ok "ok:bob") && (c4 == 3) &&
        (r5 == .ok "ok:alice") && (c5 == 4))
      let (_, su1, cu1) := runWork 0 (some "alice", 3) WindowState.empty 0
      let (ru2, _, cu2) := runWork 1 (none, 99) su1 cu1
      expect ((ru2 == .ok "ok:anon") && (cu2 == 2))
    it "scopes throttling with onLeft and composes with WithCtx via andThen" do
      let healthServer : Handler (StateT (WindowState String Nat) (StateM Nat)) HealthApi :=
        ⟨fun () ↦ pure "alive"⟩
      let app : Handler (StateT (WindowState String Nat) (StateM Nat)) WorkApi :=
        Handler.Stateful.lift workServer
      let lim : Handler (StateT (WindowState String Nat) (StateM Nat)) (RateLimitE String Nat) :=
        fixedWindow (m := StateM Nat) fwCfg (pure 0)
      let server := (Middleware.onLeft (R := HealthApi) (throttle workCfg)).apply
        (Handler.sum (Handler.sum app lim) healthServer)
      let ((r1, s1), c1) := ((server (.inl (some "alice", 3))).run WindowState.empty).run 0
      let ((r2, s2), c2) := ((server (.inl (some "alice", 1))).run s1).run c1
      let ((rh, _), ch) := ((server (.inr ())).run s2).run c2
      let ok1 : Bool := match (r1 : Except (RateLimited Nat) String) with
        | .ok "ok:alice" => true
        | _ => false
      let ok2 : Bool := match (r2 : Except (RateLimited Nat) String) with
        | .error ⟨10⟩ => true
        | _ => false
      let rhs : String := rh
      expect (ok1 && ok2 && rhs == "alive" && c2 == 1 && ch == 1)
      let ctxCfg : ThrottleConfig (WithCtx String HealthApi) String :=
        { key := fun (user, _) ↦ some user, cost := fun _ ↦ 2 }
      let innerMw : Middleware (WithCtx String HealthApi + RateLimitE String Nat)
          (WithCtx String HealthApi + RateLimitE String Nat) :=
        Middleware.onLeft ⟨fun (u, ()) ↦ (· ++ s!":{u}") <$> FreeM.lift (u, ())⟩
      let appCtx : Handler (StateT (WindowState String Nat) Id) (WithCtx String HealthApi) :=
        Handler.Stateful.lift ⟨fun _ ↦ pure "pong"⟩
      let limCtx : Handler (StateT (WindowState String Nat) Id) (RateLimitE String Nat) :=
        fixedWindow fwCfg (pure 0)
      let srv := ((throttle (Time := Nat) ctxCfg).andThen innerMw).apply
        (Handler.sum appCtx limCtx)
      let (rc1, sc1) := (srv ("alice", ())).run WindowState.empty
      let (rc2, _) := (srv ("alice", ())).run sc1
      expect ((rc1 == .ok "pong:alice") && (rc2 == .error ⟨10⟩))

-- Proof instantiation: `throttle_withinCharge`.
example :
    (throttle (Time := Nat) workCfg).WithinCharge
      (Sum.elim (fun _ : WorkApi.A ↦ 1) (fun _ ↦ 0)) (fun _ ↦ 1) :=
  throttle_withinCharge workCfg (fun _ ↦ 1)

-- Proof instantiation: `step_allow_iff`.
example (st : WindowState String Nat) (now : Nat) (k : String) (cost : Nat) :
    (step fwCfg st now k cost).1 = .allow ↔ usedIn st k (now / 10) + cost ≤ 3 :=
  step_allow_iff fwCfg st now k cost

-- Proof instantiation: `runTrace_keyMonotone_admittedCost_le`.
example (reqs : List (Nat × String × Nat)) (k : String)
    (hsorted : ((reqs.filter fun r ↦ decide (r.2.1 = k)).map fun r ↦ r.1 / 10).Pairwise (· ≤ ·))
    (w : Nat) :
    admittedCostInWindow fwCfg k w (runTrace fwCfg WindowState.empty reqs).1 ≤ 3 :=
  runTrace_keyMonotone_admittedCost_le fwCfg reqs k hsorted w

-- Proof instantiation: `runTrace_monotone_admittedCost_le`.
example (reqs : List (Nat × String × Nat))
    (hsorted : (reqs.map fun r ↦ r.1 / 10).Pairwise (· ≤ ·)) (k : String) (w : Nat) :
    admittedCostInWindow fwCfg k w (runTrace fwCfg WindowState.empty reqs).1 ≤ 3 :=
  runTrace_monotone_admittedCost_le fwCfg reqs hsorted k w

private def boundedSpec : Spec :=
  describe "Duration constructors and bounded eviction" do
    it "computes perMillis, perSeconds, and delaySeconds" do
      let pm := FixedWindowConfig.perMillis 5 1000
      let pm0 := FixedWindowConfig.perMillis 5 0
      let ps := FixedWindowConfig.perSeconds 3 60
      expect (pm.limit == 5 && pm.windowOf 1999 == 1 && pm.windowEnd 1 == 2000 &&
        pm0.windowOf 3 == 3 && pm0.windowEnd 3 == 4 &&
        ps.limit == 3 && ps.windowOf 125 == 2 && ps.windowEnd 2 == 180 &&
        delaySeconds 10 15 == 5 && delaySeconds 20 15 == 0)
    it "evicts expired entries and enforces maxKeys on saturation" do
      let cfg := FixedWindowConfig.perMillis 2 10
      let (d1, m1) := stepBounded cfg 2 1 "a" 1 ({} : BoundedWindowState String Nat)
      let (d2, m2) := stepBounded cfg 2 1 "b" 1 m1
      let (d3, m3) := stepBounded cfg 2 1 "c" 1 m2
      let (d3b, m3b) := stepBounded cfg 2 1 "d" 1 m3
      let (d4, m4) := stepBounded cfg 2 1 "a" 1 m3b
      let (d5, m5) := stepBounded cfg 2 10 "a" 1 m4
      let (d6, m6) := stepBounded cfg 2 10 "c" 1 m5
      let (d7, m7) := stepBounded cfg 2 10 "z" 99 m6
      let (d8, m8) := stepBounded cfg 0 10 "x" 0 {}
      let (df, mf) := stepBounded cfg 2 10 "new" 1 m3b
      expect ((d1 matches .allow) && (d2 matches .allow) &&
        (d3 matches .deny 10) && m3.entries.size == 2 && m3.lastEvictWindow == some 0 &&
        (d3b matches .deny 10) && m3b.entries.size == 2 && m3b.lastEvictWindow == some 0 &&
        (d4 matches .allow) && m4.entries.size == 2 &&
        (d5 matches .allow) && m5.entries.size == 2 && m5.entries["a"]? == some (1, 1) &&
        (d6 matches .allow) && m6.entries.size == 2 && m6.lastEvictWindow.isNone &&
        m6.entries["a"]? == some (1, 1) && m6.entries["b"]?.isNone &&
        m6.entries["c"]? == some (1, 1) &&
        (d7 matches .deny 20) && m7.entries.size == 2 &&
        (d8 matches .deny 20) && m8.entries.isEmpty &&
        (df matches .allow) && mf.entries.size == 1 && mf.lastEvictWindow.isNone &&
        mf.entries["new"]? == some (1, 1))

/-- `LSpec` suite for `PolyFunServer.ThrottleTest.Basic`. -/
def spec : Spec :=
  describe "Basic" do
    throttleCoreSpec
    boundedSpec

-- Proof instantiations for bounded window theorems and `Stateful.IsProjection`.
example (maxKeys now cost : Nat) (k : String) (bs : BoundedWindowState String Nat)
    (hsize : bs.entries.size ≤ maxKeys) :
    (stepBounded fwCfg maxKeys now k cost bs).2.entries.size ≤ maxKeys :=
  stepBounded_size_le fwCfg maxKeys now k cost bs hsize

example (maxKeys now cost : Nat) (k : String) (bs : BoundedWindowState String Nat)
    (hwl : WithinLimit fwCfg (fun x : String ↦ bs.entries[x]?)) :
    WithinLimit fwCfg (fun x : String ↦ (stepBounded fwCfg maxKeys now k cost bs).2.entries[x]?) :=
  stepBounded_preserves_withinLimit fwCfg maxKeys now k cost bs hwl

example (maxKeys now cost : Nat) (k : String) (bs : BoundedWindowState String Nat)
    (hlt : bs.entries.size < maxKeys) :
    let (d, bs') := stepBounded fwCfg maxKeys now k cost bs
    (d, fun x : String ↦ bs'.entries[x]?) = step fwCfg (fun x ↦ bs.entries[x]?) now k cost :=
  stepBounded_eq_of_lt fwCfg maxKeys now k cost bs hlt

example (maxKeys now cost : Nat) (k : String) (bs : BoundedWindowState String Nat)
    {entry : Nat × Nat} (hget : bs.entries[k]? = some entry) :
    (stepBounded fwCfg maxKeys now k cost bs).1 =
      (step fwCfg (fun x ↦ bs.entries[x]?) now k cost).1 :=
  stepBounded_existing_fst_eq fwCfg maxKeys now k cost bs hget

example (maxKeys now cost : Nat) (k : String) (bs : BoundedWindowState String Nat)
    (h : k ∈ bs.entries ∨ bs.entries.size < maxKeys) :
    let (d, bs') := stepBounded fwCfg maxKeys now k cost bs
    (d, fun x : String ↦ bs'.entries[x]?) = step fwCfg (fun x ↦ bs.entries[x]?) now k cost :=
  stepBounded_eq_of_mem_or_lt fwCfg maxKeys now k cost bs h

example (maxKeys : Nat) (reqs : List (Nat × String × Nat))
    (hsize : ({} : BoundedWindowState String Nat).entries.size ≤ maxKeys) :
    (runTraceBounded fwCfg maxKeys {} reqs).2.entries.size ≤ maxKeys :=
  runTraceBounded_size_le fwCfg maxKeys reqs {} hsize

example (maxKeys : Nat) (reqs : List (Nat × String × Nat))
    (hsorted : (reqs.map fun r ↦ fwCfg.windowOf r.1).Pairwise (· ≤ ·))
    (k : String) (w : Nat) :
    admittedCostInWindow fwCfg k w (runTraceBounded fwCfg maxKeys {} reqs).1 ≤ fwCfg.limit :=
  runTraceBounded_monotone_admittedCost_le fwCfg maxKeys reqs hsorted k w

example (maxKeys : Nat) (clock : Id Nat)
    (hCap : ∀ (st : Std.HashMap String (Nat × Nat)) (k : String), k ∉ st → st.size < maxKeys) :
    Handler.Stateful.IsProjection (boundedFixedWindow fwCfg maxKeys clock)
      (fixedWindow fwCfg clock) (fun _ ↦ True)
      (fun (bs : BoundedWindowState String Nat) (x : String) ↦ bs.entries[x]?) :=
  boundedFixedWindow_isProjection fwCfg maxKeys clock hCap

example (maxKeys : Nat) (clock : Id Nat) :
    Handler.Stateful.IsProjection (boundedFixedWindow fwCfg maxKeys clock)
      (fixedWindow fwCfg clock) (fun bs ↦ ∀ k, k ∈ bs.entries)
      (fun (bs : BoundedWindowState String Nat) (x : String) ↦ bs.entries[x]?) :=
  boundedFixedWindow_isProjection_of_allMem fwCfg maxKeys clock

/-- Typecheck `mkConcurrentFixedWindow` instantiation in `IO` with millisecond clock. -/
def makeConcurrentLimiter (clockMs : IO Nat) : IO (Handler IO (RateLimitE String Nat)) :=
  mkConcurrentFixedWindow (FixedWindowConfig.perMillis 2 10) clockMs
    delaySecondsFromMillis (maxKeys := 4096)

end PolyFunServer.ThrottleTest.Basic
