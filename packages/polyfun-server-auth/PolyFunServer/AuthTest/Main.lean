import LSpec
import PolyFunServer.AuthTest.Checkout
import PolyFunServer.AuthTest.Http
import PolyFunServer.AuthTest.Concurrency

/-!
# Test executable for `polyfun-server-auth`
-/

/-- Run all `PolyFunServer.Auth` unit, HTTP adapter, and concurrency tests. -/
def main (args : List String) : IO UInt32 :=
  LSpec.lspecMain (do
    LSpec.describe "PolyFunServer.Auth" do
      PolyFunServer.AuthTest.Checkout.spec
      PolyFunServer.AuthTest.Http.spec
      PolyFunServer.AuthTest.Concurrency.spec) args
