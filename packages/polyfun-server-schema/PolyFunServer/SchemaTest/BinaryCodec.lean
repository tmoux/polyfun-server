import LSpec
import PolyFunServer.Schema

/-!
# Round-trip and error-case tests for `PolyFunServer.Schema.BinaryCodec`
-/

namespace PolyFunServer.SchemaTest.BinaryCodec

open LSpec PolyFunServer.Schema

/-- Sample structure covering scalars, UTF-8, `ByteArray`, nested `Option`, and `List`. -/
structure SampleRec where
  /-- Numeric identifier. -/
  id : Nat
  /-- Signed offset. -/
  delta : Int
  /-- Boolean flag. -/
  flag : Bool
  /-- UTF-8 text label. -/
  label : String
  /-- Raw binary payload. -/
  payload : ByteArray
  /-- Nested optional note. -/
  note : Option (Option String)
  /-- List of string tags. -/
  tags : List String
  deriving DecidableEq, Wire

/-- Sample tagged sum covering nullary, unary, and array-bearing variants. -/
inductive SampleSum where
  /-- Empty variant. -/
  | empty
  /-- Numeric variant. -/
  | num (n : Nat)
  /-- Named coordinate array variant. -/
  | pair (name : String) (values : Array Int)
  deriving DecidableEq, Repr, Wire

private def roundTrips {α : Type} [WireCodec α] [BEq α] (a : α) : Bool :=
  (WireCodec.decodeBinary (WireCodec.encodeBinary a)).toOption == some a

private def sample1 : SampleRec :=
  { id := 42
    delta := -1337
    flag := true
    label := "héllo 🌍"
    payload := ByteArray.mk #[0, 1, 127, 128, 255]
    note := some (some "nested")
    tags := ["a", "b", ""] }

private def varintAndZigZagSpec : Spec :=
  describe "Varint and ZigZag" do
    it "round-trips varint boundaries" do
      for n in [0, 127, 128, 16384, 999999999999] do
        expect ((decodeVarNat (encodeVarNat n)).toOption == some (n, []))
    it "rejects non-canonical trailing zeros and truncation" do
      expect (decodeVarNat [0x80, 0x00] matches .error _)
      expect (decodeVarNat [0x81, 0x80, 0x00] matches .error _)
      expect (decodeVarNat [0x80] matches .error _)
      expect (decodeVarNatBounded 2 [0x80, 0x80, 0x01] matches .error _)
      expect (decodeVarNatBounded 2 (encodeVarNat 16383) matches .ok (16383, []))
    it "encodes and round-trips ZigZag integers" do
      shouldBe (encodeZigZag 0) 0
      shouldBe (encodeZigZag (-1)) 1
      shouldBe (encodeZigZag 1) 2
      shouldBe (encodeZigZag (-123456)) 246911
      shouldBe (decodeZigZag (encodeZigZag (-987654321))) (-987654321)

private def roundTripSpec : Spec :=
  describe "Derived binary round-trips" do
    it "round-trips SampleRec variants" do
      expect (roundTrips sample1)
      expect (roundTrips { sample1 with note := some none, flag := false, delta := 0 })
      expect (roundTrips { sample1 with note := none, tags := [] })
    it "round-trips SampleSum variants" do
      expect (roundTrips SampleSum.empty)
      expect (roundTrips (SampleSum.num 0))
      expect (roundTrips (SampleSum.num 300))
      expect (roundTrips (SampleSum.pair "coords" #[-10, 0, 10, 200]))

private def malformedSpec : Spec :=
  describe "Malformed binary payloads and limits" do
    it "rejects trailing bytes, invalid tags, invalid UTF-8, and short bytes" do
      let bs := WireCodec.encodeBinary sample1 ++ ByteArray.mk #[0x00]
      expect (WireCodec.decodeBinary (α := SampleRec) bs matches .error _)
      expect ((Schema.scalar .bool).decodeBinary (ByteArray.mk #[0x02]) matches .error _)
      expect ((Schema.option (.scalar .nat)).decodeBinary (ByteArray.mk #[0x02]) matches .error _)
      let surr := ByteArray.mk (encodeVarNat 3 ++ [0xED, 0xA0, 0x80]).toArray
      expect ((Schema.scalar .string).decodeBinary surr matches .error _)
      let over := ByteArray.mk (encodeVarNat 4 ++ [0xF4, 0x90, 0x80, 0x80]).toArray
      expect ((Schema.scalar .string).decodeBinary over matches .error _)
      let short := ByteArray.mk (encodeVarNat 5 ++ [1, 2]).toArray
      expect ((Schema.scalar .bytes).decodeBinary short matches .error _)
      expect (WireCodec.decodeBinary (α := SampleSum) (ByteArray.mk #[0x09]) matches .error _)
    it "blocks zero-byte element arrays and node amplification" do
      let huge := ByteArray.mk (encodeVarNat 100_000_000).toArray
      expect ((Schema.array (.scalar .unit)).decodeBinaryBounded huge matches .error _)
      let unitArr :=
        Schema.encodeBinary (s := .array (.array (.scalar .unit))) #[#[(), ()], #[(), ()]]
      let lim : BinaryLimits := { maxCollectionSize := 10, maxTotalNodes := 5 }
      expect ((Schema.array (.array (.scalar .unit))).decodeBinaryBounded unitArr lim
        matches .error _)
      let recArr :=
        Schema.encodeBinary (s := .array (.array (.record .nil))) #[#[(), ()], #[(), ()]]
      expect ((Schema.array (.array (.record .nil))).decodeBinaryBounded recArr lim
        matches .error _)

/-- `LSpec` suite for `PolyFunServer.Schema.BinaryCodec`. -/
def spec : Spec :=
  describe "BinaryCodec" do
    varintAndZigZagSpec
    roundTripSpec
    malformedSpec

-- Kernel-verified lawfulness & injectivity hold directly
example (r : SampleRec) : WireCodec.decodeBinary (WireCodec.encodeBinary r) = .ok r :=
  LawfulWireCodec.decodeBinary_encodeBinary r

example (s : SampleSum) : WireCodec.decodeBinary (WireCodec.encodeBinary s) = .ok s :=
  LawfulWireCodec.decodeBinary_encodeBinary s

example (s : Schema) {v₁ v₂ : s.Denote} (h : s.encodeBinary v₁ = s.encodeBinary v₂) : v₁ = v₂ :=
  s.encodeBinary_injective h

example (s : Schema) (hwf : s.WF) {v₁ v₂ : s.Denote}
    (h : s.encodeJson v₁ = s.encodeJson v₂) : v₁ = v₂ :=
  s.encodeJson_injective hwf h

end PolyFunServer.SchemaTest.BinaryCodec
