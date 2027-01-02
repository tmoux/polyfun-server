import LSpec
import Plausible
import PolyFunServer.Throttle

/-!
# Property-based tests for `PolyFunServer.Throttle`

Exercises `Plausible.Testable.checkIO` with fixed CI seeds over `BoundedWindow.step`,
`BoundedWindow.runTrace`, and their correspondence with `FixedWindow.step`.
-/

namespace PolyFunServer.ThrottleTest.Property

open LSpec PolyFunServer.Throttle

open Plausible.Decorations in
private def checkPlausible (p : Prop) (seed : Nat) (numInst : Nat := 200) (maxSize : Nat := 24)
    (p' : DecorationsOf p := by mk_decorations) [Plausible.Testable p'] : AssertM Unit := do
  let cfg : Plausible.Configuration :=
    { numInst, maxSize, randomSeed := some seed, quiet := true }
  match ← Plausible.Testable.checkIO p' cfg with
  | .success _ => pure ()
  | .gaveUp n => fail s!"Plausible gave up after {n} discarded samples (seed={seed})"
  | .failure _ xs n =>
    fail (Plausible.Testable.formatFailure s!"Plausible failed (seed={seed})" xs n)

private def keyOf (n : Nat) : String :=
  match n % 6 with
  | 0 => "k0"
  | 1 => "k1"
  | 2 => "k2"
  | 3 => "k3"
  | 4 => "k4"
  | _ => "k5"

private def sortByWindow (reqs : List (Nat × Nat × Nat)) : List (Nat × String × Nat) :=
  let raw := reqs.map fun (dt, k, c) ↦ (dt % 40, keyOf k, c % 6)
  raw.mergeSort (fun a b ↦ a.1 ≤ b.1)

private def checkBoundedVsUnbounded (cfg : FixedWindowConfig Nat Nat) (maxKeys : Nat)
    (reqs : List (Nat × String × Nat)) : Bool :=
  let go := reqs.foldl
    (fun (acc : Bool × BoundedWindow.State String Nat × FixedWindow.State String Nat)
         (now, k, cost) ↦
      let (ok, bs, ws) := acc
      let (db, bs') := BoundedWindow.step cfg maxKeys now k cost bs
      let (du, ws') := FixedWindow.step cfg ws now k cost
      let eq := db == du
      (ok && eq && bs'.entries.size ≤ maxKeys, bs', ws'))
    (true, {}, FixedWindow.empty)
  go.1

private def checkAdmittedBound (cfg : FixedWindowConfig Nat Nat) (maxKeys : Nat)
    (reqs : List (Nat × String × Nat)) : Bool :=
  let (out, bs') := BoundedWindow.runTrace cfg maxKeys {} reqs
  let keys := reqs.map (fun r ↦ r.2.1) |>.eraseDups
  let wins := reqs.map (fun r ↦ cfg.windowOf r.1) |>.eraseDups
  let allWithin := keys.all fun k ↦
    wins.all fun w ↦ FixedWindow.admittedCostInWindow cfg k w out ≤ cfg.limit
  allWithin && bs'.entries.size ≤ maxKeys

private def boundedPropSpec : Spec :=
  describe "BoundedWindow properties" do
    it "matches unbounded step when distinct keys <= maxKeys" do
      checkPlausible
        (∀ (lim : Nat) (winLen : Nat) (reqs : List (Nat × Nat × Nat)),
          let cfg := FixedWindowConfig.perMillis (lim % 10 + 1) (winLen % 10 + 1)
          checkBoundedVsUnbounded cfg 6 (sortByWindow reqs) = true)
        (seed := 4001) (numInst := 150) (maxSize := 24)
    it "bounds entries.size <= maxKeys under eviction" do
      checkPlausible
        (∀ (lim : Nat) (maxK : Nat) (reqs : List (Nat × Nat × Nat)),
          let cfg := FixedWindowConfig.perMillis (lim % 8 + 1) 10
          let mk := maxK % 4
          let (_, bs') := BoundedWindow.runTrace cfg mk {} (sortByWindow reqs)
          bs'.entries.size ≤ mk)
        (seed := 4002) (numInst := 200) (maxSize := 28)
    it "keeps admitted cost <= limit for every key and window on monotone traces" do
      checkPlausible
        (∀ (lim : Nat) (maxK : Nat) (reqs : List (Nat × Nat × Nat)),
          let cfg := FixedWindowConfig.perMillis (lim % 8 + 1) 10
          checkAdmittedBound cfg (maxK % 5) (sortByWindow reqs) = true)
        (seed := 4003) (numInst := 200) (maxSize := 28)

/-- `LSpec` property-based test suite for `PolyFunServer.Throttle`. -/
def spec : Spec :=
  describe "Throttle Properties" do
    boundedPropSpec

end PolyFunServer.ThrottleTest.Property
