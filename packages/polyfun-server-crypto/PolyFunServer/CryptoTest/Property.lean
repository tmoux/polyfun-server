import LSpec
import Plausible
import PolyFunServer.Crypto

/-!
# Property-based tests for `PolyFunServer.Crypto`

Differentially verifies `libsodium` SHA-256, HMAC-SHA256, `constantTimeEq`, single-key `Sealer`,
and rotating `HmacKeyRing` sealers against the pure-Lean `PolyFunServer.Seal` implementations using
`Plausible.Testable.checkIO` with fixed CI seeds.
-/

namespace PolyFunServer.CryptoTest.Property

open LSpec PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Crypto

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

private def checkHmacDiff (k msg : List UInt8) : Bool :=
  let kb : ByteArray := ⟨k.toArray⟩
  let mb : ByteArray := ⟨msg.toArray⟩
  let exact := Sodium.hmacSha256 kb mb == PureHmac.hmacSha256 kb mb
  let b0 := if h : 0 < kb.size then kb[0] else 0x55
  let b1 := if h : 0 < kb.size then kb[0] else 0xaa
  let k64 : ByteArray := ⟨Array.replicate 64 b0⟩
  let k65 : ByteArray := ⟨Array.replicate 65 b0⟩
  let k131 : ByteArray := ⟨Array.replicate 131 b1⟩
  exact &&
    Sodium.hmacSha256 ByteArray.empty mb == PureHmac.hmacSha256 ByteArray.empty mb &&
    Sodium.hmacSha256 k64 mb == PureHmac.hmacSha256 k64 mb &&
    Sodium.hmacSha256 k65 mb == PureHmac.hmacSha256 k65 mb &&
    Sodium.hmacSha256 k131 mb == PureHmac.hmacSha256 k131 mb

private def checkSealerDiff (secretBytes : List UInt8) (n : Nat) (s : String) : Bool :=
  let secret : ByteArray := ⟨secretBytes.toArray⟩
  let codec := ByteCodec.binary (Nat × String)
  let pureS := Sealer.hmac secret codec
  let sodS := Sealer.sodiumHmac secret codec
  let val := (n, s)
  (sodS.verify (pureS.mint val ())).toOption == some val &&
    (pureS.verify (sodS.mint val ())).toOption == some val

private def checkKeyRingDiff (k1 k2 : String) (b1 b2 : List UInt8) (n : Nat) (s : String) : Bool :=
  let codec := ByteCodec.binary (Nat × String)
  let kr1 := HmacKeyRing.single k1 ⟨b1.toArray⟩
  match kr1.rotate? k2 ⟨b2.toArray⟩ with
  | none => k1 == k2
  | some kr2 =>
    let pKr1 := Sealer.hmacKeyRing kr1 codec
    let pKr2 := Sealer.hmacKeyRing kr2 codec
    let sKr2 := Sealer.sodiumHmacKeyRing kr2 codec
    let pruned := Sealer.sodiumHmacKeyRing (kr2.prune k1) codec
    let t1 := pKr1.mint (n, s) ()
    let t2 := sKr2.mint (n + 1, s) ()
    (sKr2.verify t1).toOption == some (n, s) &&
      (pKr2.verify t2).toOption == some (n + 1, s) &&
      match pruned.verify t1 with | .error .badTag => true | _ => false

/-- `LSpec` differential property-based test suite for `PolyFunServer.Crypto`. -/
def spec : Spec :=
  describe "Crypto Differential Properties" do
    it "Sodium.sha256 matches pure-Lean SHA256.hash" do
      checkPlausible
        (∀ msg : List UInt8, Sodium.sha256 ⟨msg.toArray⟩ == SHA256.hash ⟨msg.toArray⟩)
        (seed := 6001) (numInst := 200) (maxSize := 96)
    it "Sodium.hmacSha256 matches PureHmac.hmacSha256 across key lengths" do
      checkPlausible
        (∀ (k msg : List UInt8), checkHmacDiff k msg = true)
        (seed := 6002) (numInst := 200) (maxSize := 80)
    it "Sodium.constantTimeEq matches PureHmac.constantTimeEq and ByteArray BEq" do
      checkPlausible
        (∀ (a b : List UInt8),
          let ba : ByteArray := ⟨a.toArray⟩
          let bb : ByteArray := ⟨b.toArray⟩
          Sodium.constantTimeEq ba ba &&
            Sodium.constantTimeEq ba bb == PureHmac.constantTimeEq ba bb &&
            Sodium.constantTimeEq ba bb == (ba == bb))
        (seed := 6003) (numInst := 200) (maxSize := 48)
    it "Sealer.hmac and Sealer.sodiumHmac verify each other bidirectionally" do
      checkPlausible
        (∀ (secret : List UInt8) (n : Nat) (s : String), checkSealerDiff secret n s = true)
        (seed := 6004) (numInst := 200) (maxSize := 48)
    it "rotating HmacKeyRing sealers verify bidirectionally and reject pruned keys" do
      checkPlausible
        (∀ (k1 k2 : String) (b1 b2 : List UInt8) (n : Nat) (s : String),
          checkKeyRingDiff k1 k2 b1 b2 n s = true)
        (seed := 6005) (numInst := 200) (maxSize := 32)

end PolyFunServer.CryptoTest.Property
