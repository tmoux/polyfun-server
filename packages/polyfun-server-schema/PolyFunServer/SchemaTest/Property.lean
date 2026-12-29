import LSpec
import Plausible
import PolyFunServer.Schema
import PolyFunServer.SchemaTest.BinaryCodec

/-!
# Property-based tests for `PolyFunServer.Schema`

Exercises `Plausible.Testable.checkIO` with fixed CI seeds over:
* `Lean.Json.parse ∘ Lean.Json.compress` and `HasSchema.decodeJson ∘ encodeJson`.
* `decodeBinaryBounded` round-trips and arbitrary-byte fuzzing (never panics).
* RFC 4648 base64url, RFC 3986 percent-encoding, and path-segment round-trips.
-/

namespace PolyFunServer.SchemaTest.Property

open Lean LSpec PolyFunServer.Schema
open PolyFunServer.SchemaTest.BinaryCodec (SampleRec SampleSum)

open Plausible.Decorations in
private def checkPlausible (p : Prop) (seed : Nat) (numInst : Nat := 200) (maxSize : Nat := 32)
    (p' : DecorationsOf p := by mk_decorations) [Plausible.Testable p'] : AssertM Unit := do
  let cfg : Plausible.Configuration :=
    { numInst, maxSize, randomSeed := some seed, quiet := true }
  match ← Plausible.Testable.checkIO p' cfg with
  | .success _ => pure ()
  | .gaveUp n => fail s!"Plausible gave up after {n} discarded samples (seed={seed})"
  | .failure _ xs n =>
    fail (Plausible.Testable.formatFailure s!"Plausible failed (seed={seed})" xs n)

private def jsonWireOk {α : Type} [HasSchema α] [BEq α] (a : α) : Bool :=
  let wire := (HasSchema.encodeJson a).compress
  match Json.parse wire with
  | .error _ => false
  | .ok j => (HasSchema.decodeJson (α := α) j).toOption == some a

private def binaryLimits : BinaryLimits :=
  { maxDepth := 32, maxCollectionLen := 256, maxBytesLen := 65536, maxTotalNodes := 1024 }

private def buildJsonVal : Nat → List (Nat × String × Int × Bool) → JsonVal
  | 0, [] => JsonVal.null
  | 0, (t, s, i, b) :: _ =>
    match t % 4 with
    | 0 => JsonVal.null
    | 1 => JsonVal.bool b
    | 2 => JsonVal.int i
    | _ => JsonVal.str s
  | _ + 1, [] => buildJsonVal 0 []
  | d + 1, (t, s, i, b) :: rest =>
    match t % 6 with
    | 0 => JsonVal.null
    | 1 => JsonVal.bool b
    | 2 => JsonVal.int i
    | 3 => JsonVal.str s
    | 4 => JsonVal.arr [buildJsonVal d rest, buildJsonVal d (rest.drop 1)]
    | _ => JsonVal.objOfList [(s, buildJsonVal d rest), ("v", buildJsonVal d (rest.drop 1))]

private def buildSampleSum (tag : Nat) (n : Nat) (s : String) (xs : Array Int) : SampleSum :=
  match tag % 3 with
  | 0 => .empty
  | 1 => .num n
  | _ => .pair s xs

private def safeSegOf (xs : List Nat) : String :=
  let pool : List Char := ['a', 'Z', '0', '-', '_', '%', '/']
  String.ofList (xs.map fun i ↦ pool.getD (i % pool.length) 'a')

private def codecJsonSpec : Spec :=
  describe "JSON compress/parse round-trips" do
    it "round-trips SampleRec values through Json.compress/parse" do
      checkPlausible
        (∀ (id : Nat) (delta : Int) (flag : Bool) (label : String)
            (bytes : List UInt8) (note : Option (Option String)) (tags : List String),
          let r : SampleRec := ⟨id, delta, flag, label, ⟨bytes.toArray⟩, note, tags⟩
          jsonWireOk r = true)
        (seed := 1001) (numInst := 150) (maxSize := 20)
    it "round-trips SampleSum values through Json.compress/parse" do
      checkPlausible
        (∀ (tag : Nat) (n : Nat) (s : String) (xs : Array Int),
          jsonWireOk (buildSampleSum tag n s xs) = true)
        (seed := 1002) (numInst := 150) (maxSize := 20)
    it "round-trips JsonVal trees through Json.compress/parse" do
      checkPlausible
        (∀ (nodes : List (Nat × String × Int × Bool)),
          jsonWireOk (buildJsonVal 3 nodes) = true)
        (seed := 1003) (numInst := 150) (maxSize := 16)
    it "round-trips JsonMap Nat values through Json.compress/parse" do
      checkPlausible
        (∀ entries : List (String × Nat),
          let m := entries.foldl (fun acc (k, v) ↦ acc.insert k v) JsonMap.empty
          jsonWireOk m = true)
        (seed := 1004) (numInst := 150) (maxSize := 16)

private def binaryDecodeStable {α : Type} [HasSchema α] [BEq α] (bs : ByteArray) : Bool :=
  match HasSchema.decodeBinaryBounded (α := α) bs binaryLimits with
  | .error _ => true
  | .ok v =>
    (HasSchema.decodeBinaryBounded (α := α) (HasSchema.encodeBinary v) binaryLimits).toOption ==
      some v

private def binaryAndEncodingSpec : Spec :=
  describe "Binary fuzzing and wire encodings" do
    it "round-trips SampleRec and SampleSum via decodeBinaryBounded" do
      checkPlausible
        (∀ (id : Nat) (delta : Int) (flag : Bool) (label : String)
            (bytes : List UInt8) (note : Option (Option String)) (tags : List String),
          let r : SampleRec := ⟨id, delta, flag, label, ⟨bytes.toArray⟩, note, tags⟩
          let okR :=
            (HasSchema.decodeBinaryBounded (α := SampleRec)
              (HasSchema.encodeBinary r) binaryLimits).toOption == some r
          let s := buildSampleSum id id label #[delta]
          let okS :=
            (HasSchema.decodeBinaryBounded (α := SampleSum)
              (HasSchema.encodeBinary s) binaryLimits).toOption == some s
          okR && okS = true)
        (seed := 1005) (numInst := 150) (maxSize := 20)
    it "ensures any accepted binary payload re-encodes and decodes stably" do
      checkPlausible
        (∀ xs : List UInt8,
          let bs : ByteArray := ⟨xs.toArray⟩
          binaryDecodeStable (α := SampleRec) bs && binaryDecodeStable (α := JsonVal) bs = true)
        (seed := 1006) (numInst := 200) (maxSize := 64)
    it "round-trips base64url on arbitrary byte lists" do
      checkPlausible
        (∀ xs : List UInt8,
          let bs : ByteArray := ⟨xs.toArray⟩
          (base64UrlDecode (base64UrlEncode bs)).toOption == some bs)
        (seed := 1007) (numInst := 200) (maxSize := 64)
    it "round-trips RFC 3986 percent-encoding on arbitrary strings" do
      checkPlausible
        (∀ s : String, (percentDecode (percentEncode s)).toOption == some s)
        (seed := 1008) (numInst := 200) (maxSize := 40)
    it "round-trips path segments containing slashes and percent signs" do
      checkPlausible
        (∀ raw : List (List Nat),
          let segs := raw.map safeSegOf
          (parsePathSegments (renderPathSegments segs)).toOption == some segs)
        (seed := 1009) (numInst := 200) (maxSize := 12)

private def edgeValuesSpec : Spec :=
  describe "Boundary and Unicode edge cases" do
    it "round-trips ±2^53 Int, Int64 bounds, control chars, non-BMP UTF-8, and nesting" do
      let safeMax : Int := 9007199254740991
      let ints : List Int :=
        [ 0, -1, 1, safeMax, safeMax + 1, -safeMax, -(safeMax + 1)
        , Int64.minValue.toInt, Int64.maxValue.toInt
        , Int64.minValue.toInt - 1, Int64.maxValue.toInt + 1 ]
      for i in ints do
        expect (jsonWireOk i)
        expect ((HasSchema.decodeBinaryBounded (α := Int)
          (HasSchema.encodeBinary i) binaryLimits).toOption == some i)
      let ctrlStr := String.ofList ((List.range 0x20).map Char.ofNat ++ [Char.ofNat 0x7F])
      let specialBmp := String.ofList
        [Char.ofNat 0x2028, Char.ofNat 0x2029, Char.ofNat 0xD7FF,
         Char.ofNat 0xE000, Char.ofNat 0xFFFD]
      let nonBmp := "hello-" ++
        String.ofList [Char.ofNat 0x1F511, '-', Char.ofNat 0x1D11E, '-', Char.ofNat 0x10FFFF] ++
        "-end"
      for s in [ctrlStr, specialBmp, nonBmp, "\"\\\x08\x0c\n\r\t"] do
        expect (jsonWireOk s)
        expect ((HasSchema.decodeBinaryBounded (α := String)
          (HasSchema.encodeBinary s) binaryLimits).toOption == some s)
      let nested : JsonVal :=
        JsonVal.objOfList
          [ ("ints", JsonVal.arr (ints.map JsonVal.int))
          , ("unicode", JsonVal.arr [JsonVal.str ctrlStr, JsonVal.str nonBmp])
          , ("deep", JsonVal.objOfList [("inner", JsonVal.arr [JsonVal.null, JsonVal.bool true])]) ]
      expect (jsonWireOk nested)
      expect ((HasSchema.decodeBinaryBounded (α := JsonVal)
        (HasSchema.encodeBinary nested) binaryLimits).toOption == some nested)

/-- `LSpec` property-based test suite for `PolyFunServer.Schema`. -/
def spec : Spec :=
  describe "Schema Properties" do
    codecJsonSpec
    binaryAndEncodingSpec
    edgeValuesSpec

end PolyFunServer.SchemaTest.Property
