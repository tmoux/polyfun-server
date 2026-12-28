import LSpec
import PolyFunServer.CoreTest.Core.BranchingSession
import PolyFunServer.CoreTest.Core.MiddlewareBasics
import PolyFunServer.CoreTest.Core.StatelessEcho

/-!
# Test executable for `polyfun-server-core`
-/

/-- Run all `PolyFunServer.Core` tests. -/
def main (args : List String) : IO UInt32 :=
  LSpec.lspecMain (do
    LSpec.describe "PolyFunServer.Core" do
      PolyFunServer.CoreTest.Core.BranchingSession.spec
      PolyFunServer.CoreTest.Core.MiddlewareBasics.spec
      PolyFunServer.CoreTest.Core.StatelessEcho.spec) args
