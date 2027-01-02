import LSpec
import PolyFunServer.Throttle

/-!
# Concurrency contention tests for `PolyFunServer.Throttle`

Exercises `mkConcurrentBoundedWindow` under concurrent `IO.asTask` calls against a fixed clock.
-/

namespace PolyFunServer.ThrottleTest.Concurrency

open LSpec PFunctor PolyFunServer.Throttle

private def countDecisions (tasks : List (Task (Except IO.Error (RateDecision Nat)))) :
    AssertM (Nat × Nat) := do
  let mut allowed := 0
  let mut denied := 0
  for t in tasks do
    match ← IO.wait t with
    | .ok .allow => allowed := allowed + 1
    | .ok (.deny _) => denied := denied + 1
    | .error e => fail s!"unexpected task failure: {e}"
  pure (allowed, denied)

private def spawnCheck (lim : Handler IO (RateLimitE String Nat)) (k : String) :
    IO (Task (Except IO.Error (RateDecision Nat))) :=
  IO.asTask (lim (k, 1))

private def singleKeyRaceSpec : Spec :=
  describe "Single-key contention" do
    it "allows exactly limit=5 of 20 concurrent cost-1 requests" do
      let cfg := FixedWindowConfig.perMillis 5 1000
      let lim ← mkConcurrentBoundedWindow cfg (pure 100) delaySecondsFromMillis (maxKeys := 16)
      let tasks ← liftM (m := IO) <| (List.range 20).mapM fun _ ↦ spawnCheck lim "same-key"
      let (allowed, denied) ← countDecisions tasks
      shouldBe allowed 5
      shouldBe denied 15

private def multiKeyCapSpec : Spec :=
  describe "Multi-key contention under maxKeys" do
    it "caps admitted distinct keys at maxKeys=4 across 16 concurrent keys" do
      let cfg := FixedWindowConfig.perMillis 2 1000
      let st ← Std.Mutex.new ({} : BoundedWindow.State String Nat)
      let lim := concurrentBoundedWindow cfg (pure 100) delaySecondsFromMillis st (maxKeys := 4)
      let tasks ← liftM (m := IO) <| (List.range 16).mapM fun i ↦ spawnCheck lim s!"k{i}"
      let (allowed, denied) ← countDecisions tasks
      let finalSize ← st.atomically do
        let bs ← get
        pure bs.entries.size
      shouldBe allowed 4
      shouldBe denied 12
      shouldBe finalSize 4

/-- `LSpec` concurrency suite for `PolyFunServer.Throttle`. -/
def spec : Spec :=
  describe "Throttle Concurrency" do
    singleKeyRaceSpec
    multiKeyCapSpec

end PolyFunServer.ThrottleTest.Concurrency
