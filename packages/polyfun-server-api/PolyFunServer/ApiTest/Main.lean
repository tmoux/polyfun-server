import LSpec
import PolyFunServer.ApiTest.Basic
import PolyFunServer.ApiTest.Introspect
import PolyFunServer.ApiTest.Primitives
import PolyFunServer.ApiTest.Syntax
import PolyFunServer.ApiTest.TrieRouter
import PolyFunServer.ApiTest.Property

/-!
# Test executable for `polyfun-server-api`
-/

/-- Run all `PolyFunServer.Api` unit, integration, and property tests. -/
def main (args : List String) : IO UInt32 :=
  LSpec.lspecMain (do
    LSpec.describe "PolyFunServer.Api" do
      PolyFunServer.ApiTest.Basic.spec
      PolyFunServer.ApiTest.Introspect.spec
      PolyFunServer.ApiTest.Primitives.spec
      PolyFunServer.ApiTest.Syntax.spec
      PolyFunServer.ApiTest.TrieRouter.spec
      PolyFunServer.ApiTest.Property.spec) args
