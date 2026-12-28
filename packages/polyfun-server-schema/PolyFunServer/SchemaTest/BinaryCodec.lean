import PolyFunServer.Schema

/-!
# Round-trip and error-case tests for `PolyFunServer.Schema.BinaryCodec`
-/

namespace PolyFunServer.SchemaTest.BinaryCodec

open PolyFunServer.Schema

private structure SampleRec where
  id : Nat
  delta : Int
  flag : Bool
  label : String
  payload : ByteArray
  note : Option (Option String)
  tags : List String
  deriving DecidableEq, HasSchema, LawfulHasSchema

private inductive SampleSum where
  | empty
  | num (n : Nat)
  | pair (name : String) (values : Array Int)
  deriving DecidableEq, HasSchema, LawfulHasSchema

private def roundTrips {α : Type} [HasSchema α] [BEq α] (a : α) : Bool :=
  (HasSchema.decodeBinary (HasSchema.encodeBinary a)).toOption == some a

-- Varint boundaries
#guard decodeVarNat (encodeVarNat 0) matches .ok (0, [])
#guard decodeVarNat (encodeVarNat 127) matches .ok (127, [])
#guard decodeVarNat (encodeVarNat 128) matches .ok (128, [])
#guard decodeVarNat (encodeVarNat 16384) matches .ok (16384, [])
#guard decodeVarNat (encodeVarNat 999999999999) matches .ok (999999999999, [])
-- Non-canonical trailing zero bytes rejected (single- and multi-byte)
#guard decodeVarNat [0x80, 0x00] matches .error _
#guard decodeVarNat [0x81, 0x80, 0x00] matches .error _
-- Truncated and bounded varints rejected
#guard decodeVarNat [0x80] matches .error _
#guard decodeVarNatBounded 2 [0x80, 0x80, 0x01] matches .error _
#guard decodeVarNatBounded 2 (encodeVarNat 16383) matches .ok (16383, [])

-- ZigZag signed integers
#guard encodeZigZag 0 == 0
#guard encodeZigZag (-1) == 1
#guard encodeZigZag 1 == 2
#guard encodeZigZag (-123456) == 246911
#guard decodeZigZag (encodeZigZag (-987654321)) == -987654321

-- Full derived structure & inductive round-trips
private def sample1 : SampleRec :=
  { id := 42
    delta := -1337
    flag := true
    label := "héllo 🌍"
    payload := ByteArray.mk #[0, 1, 127, 128, 255]
    note := some (some "nested")
    tags := ["a", "b", ""] }

#guard roundTrips sample1
#guard roundTrips { sample1 with note := some none, flag := false, delta := 0 }
#guard roundTrips { sample1 with note := none, tags := [] }
#guard roundTrips SampleSum.empty
#guard roundTrips (SampleSum.num 0)
#guard roundTrips (SampleSum.num 300)
#guard roundTrips (SampleSum.pair "coords" #[-10, 0, 10, 200])

-- Malformed payloads rejected
#guard
  let bs := HasSchema.encodeBinary sample1 ++ ByteArray.mk #[0x00]
  HasSchema.decodeBinary (α := SampleRec) bs matches .error _
#guard (Schema.scalar .bool).decodeBinary (ByteArray.mk #[0x02]) matches .error _
#guard (Schema.option (Schema.scalar .nat)).decodeBinary (ByteArray.mk #[0x02]) matches .error _
#guard (Schema.scalar .string).decodeBinary
  (ByteArray.mk (encodeVarNat 3 ++ [0xED, 0xA0, 0x80]).toArray) matches .error _
#guard (Schema.scalar .string).decodeBinary
  (ByteArray.mk (encodeVarNat 4 ++ [0xF4, 0x90, 0x80, 0x80]).toArray) matches .error _
#guard (Schema.scalar .bytes).decodeBinary
  (ByteArray.mk (encodeVarNat 5 ++ [1, 2]).toArray) matches .error _
#guard HasSchema.decodeBinary (α := SampleSum) (ByteArray.mk #[0x09]) matches .error _
-- Zero-byte element array DoS and cumulative node amplification blocked by `decodeBinaryBounded`
#guard (Schema.array (Schema.scalar .unit)).decodeBinaryBounded
  (ByteArray.mk (encodeVarNat 100_000_000).toArray) matches .error _
#guard (Schema.array (Schema.array (Schema.scalar .unit))).decodeBinaryBounded
  (Schema.encodeBinary (s := .array (.array (.scalar .unit))) #[#[(), ()], #[(), ()]])
  { maxCollectionLen := 10, maxTotalNodes := 5 } matches .error _
#guard (Schema.array (Schema.array (Schema.record .nil))).decodeBinaryBounded
  (Schema.encodeBinary (s := .array (.array (.record .nil))) #[#[(), ()], #[(), ()]])
  { maxCollectionLen := 10, maxTotalNodes := 5 } matches .error _

-- Kernel-verified lawfulness & injectivity hold directly
example (r : SampleRec) : HasSchema.decodeBinary (HasSchema.encodeBinary r) = .ok r :=
  LawfulHasSchema.decodeBinary_encodeBinary r

example (s : SampleSum) : HasSchema.decodeBinary (HasSchema.encodeBinary s) = .ok s :=
  LawfulHasSchema.decodeBinary_encodeBinary s

example (s : Schema) {v₁ v₂ : s.Denote} (h : s.encodeBinary v₁ = s.encodeBinary v₂) : v₁ = v₂ :=
  s.encodeBinary_injective h

end PolyFunServer.SchemaTest.BinaryCodec
