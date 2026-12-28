import LSpec
import PolyFunServer.ThrottleTest.Basic
import PolyFunServer.ThrottleTest.Http
import PolyFunServer.ThrottleTest.Property
import PolyFunServer.ThrottleTest.Concurrency

/-!
# Test executable for `polyfun-server-throttle`
-/

/-- Run all `PolyFunServer.Throttle` unit, HTTP, property, and concurrency tests. -/
def main (args : List String) : IO UInt32 :=
  LSpec.lspecMain (do
    LSpec.describe "PolyFunServer.Throttle" do
      PolyFunServer.ThrottleTest.Basic.spec
      PolyFunServer.ThrottleTest.Http.spec
      PolyFunServer.ThrottleTest.Property.spec
      PolyFunServer.ThrottleTest.Concurrency.spec) args
