import LSpec
import Plausible
import PolyFunServer.Seal

/-!
# Property-based tests for `PolyFunServer.Seal`

Exercises `Plausible.Testable.checkIO` with fixed CI seeds over `SealedToken` / `KeyedToken`
text codecs (round-trips and arbitrary-string fuzzing) and `HmacKeyRing` operations.
-/

namespace PolyFunServer.SealTest.Property

open LSpec PolyFunServer.Seal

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

private def checkTokenFuzz (s : String) : Bool :=
  let sealedOk :=
    match SealedToken.ofText s with
    | .error _ => true
    | .ok tok => (SealedToken.ofText tok.toText).toOption == some tok
  let keyedOk :=
    match KeyedToken.ofText s with
    | .error _ => true
    | .ok tok =>
      !s.contains '=' &&
      s.utf8ByteSize ≤ KeyedToken.defaultMaxTokenBytes &&
      tok.kid.utf8ByteSize ≤ KeyedToken.defaultMaxKidBytes &&
      (KeyedToken.ofText tok.toText).toOption == some tok
  sealedOk && keyedOk

private def tokenRoundTripSpec : Spec :=
  describe "Token text round-trips and fuzzing" do
    it "round-trips arbitrary SealedToken values" do
      checkPlausible
        (∀ (p t : List UInt8),
          let tok : SealedToken := ⟨⟨p.toArray⟩, ⟨t.toArray⟩⟩
          (SealedToken.ofText tok.toText).toOption == some tok)
        (seed := 2001) (numInst := 200) (maxSize := 48)
    it "round-trips arbitrary KeyedToken values through ofTextUnbounded and bounded ofText" do
      checkPlausible
        (∀ (kid : String) (p t : List UInt8),
          let tok : KeyedToken := ⟨kid, ⟨p.toArray⟩, ⟨t.toArray⟩⟩
          let txt := tok.toText
          let okUnbounded := (KeyedToken.ofTextUnbounded txt).toOption == some tok
          let okBounded :=
            if txt.utf8ByteSize ≤ KeyedToken.defaultMaxTokenBytes &&
                kid.utf8ByteSize ≤ KeyedToken.defaultMaxKidBytes then
              (KeyedToken.ofText txt).toOption == some tok
            else (KeyedToken.ofText txt).toOption.isNone
          okUnbounded && okBounded = true)
        (seed := 2002) (numInst := 200) (maxSize := 40)
    it "ensures accepted arbitrary token strings obey bounds and round-trip" do
      checkPlausible
        (∀ s : String, checkTokenFuzz s = true)
        (seed := 2003) (numInst := 200) (maxSize := 64)

private def checkKeyRingRotate (k1 k2 : String) (b1 b2 : List UInt8) : Bool :=
  let kr := HmacKeyRing.single k1 ⟨b1.toArray⟩
  match kr.rotate? k2 ⟨b2.toArray⟩ with
  | none => k1 == k2
  | some kr' =>
    k1 != k2 &&
    kr'.activeKid == k2 &&
    kr'.lookup k1 == some ⟨b1.toArray⟩ &&
    kr'.lookup k2 == some ⟨b2.toArray⟩ &&
    (kr'.prune k1).lookup k1 == none

private def keyRingPropSpec : Spec :=
  describe "HmacKeyRing properties" do
    it "preserves active and distinct retired keys across rotate? and prune" do
      checkPlausible
        (∀ (k1 k2 : String) (b1 b2 : List UInt8), checkKeyRingRotate k1 k2 b1 b2 = true)
        (seed := 2004) (numInst := 200) (maxSize := 24)
    it "PureHmac.constantTimeEq agrees with ByteArray BEq" do
      checkPlausible
        (∀ (a b : List UInt8),
          let ba : ByteArray := ⟨a.toArray⟩
          let bb : ByteArray := ⟨b.toArray⟩
          PureHmac.constantTimeEq ba bb == (ba == bb))
        (seed := 2005) (numInst := 200) (maxSize := 32)

/-- `LSpec` property-based test suite for `PolyFunServer.Seal`. -/
def spec : Spec :=
  describe "Seal Properties" do
    tokenRoundTripSpec
    keyRingPropSpec

end PolyFunServer.SealTest.Property
