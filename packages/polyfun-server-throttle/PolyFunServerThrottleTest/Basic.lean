import PolyFunServerThrottle

/-!
# Tests for `polyfun-server-throttle`

Covers per-key fixed-window limiting with variable costs, denial without invoking the
application handler, independent buckets across keys, window resets, unkeyed bypass,
`Middleware.onLeft` scoping, `WithCtx` keying with `Middleware.andThen`, and proof
instantiations of `throttle_withinCharge`, `step_allow_iff`, and
`runTrace_monotone_admittedCost_le`.
-/

namespace PolyFunServerThrottleTest.Basic

open PFunctor PolyFunServer.Core PolyFunServer.Throttle

set_option linter.hashCommand false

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
    fixedWindow (m := StateM Nat) fwCfg (ClockE.const now)
  let ((res, s'), calls') :=
    (((throttle workCfg).apply (Handler.sum app lim) req).run st).run calls
  (res, s', calls')

-- Per-key fixed window, variable costs, denial without calling app, independent keys, reset.
#guard
  let (r1, s1, c1) := runWork 0 (some "alice", 2) WindowState.empty 0
  let (r2, s2, c2) := runWork 3 (some "alice", 2) s1 c1
  let (r3, s3, c3) := runWork 4 (some "alice", 1) s2 c2
  let (r4, s4, c4) := runWork 5 (some "bob", 3) s3 c3
  let (r5, _, c5) := runWork 10 (some "alice", 3) s4 c4
  (r1 == .ok "ok:alice") && (c1 == 1) &&
  (r2 == .error ⟨10⟩) && (c2 == 1) &&
  (r3 == .ok "ok:alice") && (c3 == 2) &&
  (r4 == .ok "ok:bob") && (c4 == 3) &&
  (r5 == .ok "ok:alice") && (c5 == 4)

-- Unkeyed requests bypass the limiter even when all keyed buckets are full.
#guard
  let (_, s1, c1) := runWork 0 (some "alice", 3) WindowState.empty 0
  let (r2, _, c2) := runWork 1 (none, 99) s1 c1
  (r2 == .ok "ok:anon") && (c2 == 2)

-- `Middleware.onLeft` applies throttling only to `WorkApi`, leaving `HealthApi` untouched.
#guard
  let healthServer : Handler (StateT (WindowState String Nat) (StateM Nat)) HealthApi :=
    ⟨fun () ↦ pure "alive"⟩
  let app : Handler (StateT (WindowState String Nat) (StateM Nat)) WorkApi :=
    Handler.Stateful.lift workServer
  let lim : Handler (StateT (WindowState String Nat) (StateM Nat)) (RateLimitE String Nat) :=
    fixedWindow (m := StateM Nat) fwCfg (ClockE.const 0)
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
  let okh : Bool := rhs == "alive"
  ok1 && ok2 && okh && (c2 == 1) && (ch == 1)

-- Global throttling outside an inner middleware via `Middleware.andThen` and `WithCtx`.
#guard
  let ctxCfg : ThrottleConfig (WithCtx String HealthApi) String := {
    key := fun (user, _) ↦ some user
    cost := fun _ ↦ 2
  }
  let innerMw : Middleware (WithCtx String HealthApi + RateLimitE String Nat)
      (WithCtx String HealthApi + RateLimitE String Nat) :=
    Middleware.onLeft ⟨fun (u, ()) ↦ (· ++ s!":{u}") <$> FreeM.lift (u, ())⟩
  let combined := (throttle (Time := Nat) ctxCfg).andThen innerMw
  let app : Handler (StateT (WindowState String Nat) Id) (WithCtx String HealthApi) :=
    Handler.Stateful.lift ⟨fun _ ↦ pure "pong"⟩
  let lim : Handler (StateT (WindowState String Nat) Id) (RateLimitE String Nat) :=
    fixedWindow fwCfg (ClockE.const 0)
  let srv := combined.apply (Handler.sum app lim)
  let (r1, s1) := (srv ("alice", ())).run WindowState.empty
  let (r2, _) := (srv ("alice", ())).run s1
  (r1 == .ok "pong:alice") && (r2 == .error ⟨10⟩)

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

end PolyFunServerThrottleTest.Basic
