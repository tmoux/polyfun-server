import LSpec
import PolyFunServer.SchemaTest.BinaryCodec
import PolyFunServer.SchemaTest.CodecRoundtrip
import PolyFunServer.SchemaTest.Derive
import PolyFunServer.SchemaTest.MapRecursiveWire
import PolyFunServer.SchemaTest.Property

/-!
# Test executable for `polyfun-server-schema`
-/

/-- Run all `PolyFunServer.Schema` unit, vector, and property tests. -/
def main (args : List String) : IO UInt32 :=
  LSpec.lspecMain (do
    LSpec.describe "PolyFunServer.Schema" do
      PolyFunServer.SchemaTest.BinaryCodec.spec
      PolyFunServer.SchemaTest.CodecRoundtrip.spec
      PolyFunServer.SchemaTest.Derive.spec
      PolyFunServer.SchemaTest.MapRecursiveWire.spec
      PolyFunServer.SchemaTest.Property.spec) args
