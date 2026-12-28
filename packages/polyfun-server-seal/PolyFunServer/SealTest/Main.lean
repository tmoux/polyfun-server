import LSpec
import PolyFunServer.SealTest.Vectors
import PolyFunServer.SealTest.Property

/-!
# Test executable for `polyfun-server-seal`
-/

/-- Run all `PolyFunServer.Seal` vector and property tests. -/
def main (args : List String) : IO UInt32 :=
  LSpec.lspecMain (do
    LSpec.describe "PolyFunServer.Seal" do
      PolyFunServer.SealTest.Vectors.spec
      PolyFunServer.SealTest.Property.spec) args
