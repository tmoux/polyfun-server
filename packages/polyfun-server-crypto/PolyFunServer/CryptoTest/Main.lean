import LSpec
import PolyFunServer.Crypto
import PolyFunServer.CryptoTest.Property

/-!
# Tests for `PolyFunServer.Crypto`

Verifies FIPS 180-4 SHA-256 vectors, RFC 4231 HMAC-SHA256 vectors (including empty keys and keys
longer than one 64-byte block), `Sodium.constantTimeEq`, bidirectional wire compatibility
with pure-Lean `PolyFunServer.Seal` sealers (single-key and rotating `HmacKeyRing`), Argon2id
password hashing, and differential `Plausible` properties.
-/

namespace PolyFunServer.CryptoTest

open LSpec PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Crypto

private def hex (bytes : ByteArray) : String :=
  String.join (bytes.toList.map fun b ↦
    let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)])

private def utf8 (s : String) : ByteArray := s.toUTF8
private def rep (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

private def flipByte (bytes : ByteArray) (i : Nat) (mask : UInt8) : ByteArray :=
  if h : i < bytes.size then bytes.set i (bytes[i] ^^^ mask) h else bytes

private def throwsIO {α : Type} (act : IO α) : IO Bool :=
  try let _ ← act; pure false catch _ => pure true

private def hashAndHmacSpec : Spec :=
  describe "SHA-256, HMAC-SHA256, and constantTimeEq" do
    it "matches FIPS 180-4 SHA-256 vectors and pure-Lean SHA256" do
      shouldBe (hex (Sodium.sha256 (utf8 "")))
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      shouldBe (hex (Sodium.sha256 (utf8 "abc")))
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
      shouldBe
        (hex (Sodium.sha256 (utf8 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")))
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
      shouldBe (Sodium.sha256 (utf8 "polyfun-server")).data
        (SHA256.hash (utf8 "polyfun-server")).data
    it "matches RFC 4231 HMAC-SHA256 vectors and boundary lengths" do
      shouldBe (hex (Sodium.hmacSha256 (rep 20 0x0b) (utf8 "Hi There")))
        "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
      shouldBe (hex (Sodium.hmacSha256 (utf8 "Jefe") (utf8 "what do ya want for nothing?")))
        "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
      shouldBe (hex (Sodium.hmacSha256 (rep 131 0xaa)
          (utf8 "Test Using Larger Than Block-Size Key - Hash Key First")))
        "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
      shouldBe (hex (Sodium.hmacSha256 (rep 131 0xaa)
          (utf8 ("This is a test using a larger than block-size key and a larger " ++
                 "than block-size data. The key needs to be hashed before being used " ++
                 "by the HMAC algorithm."))))
        "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"
      shouldBe (Sodium.hmacSha256 ByteArray.empty (utf8 "msg")).data
        (PureHmac.hmacSha256 ByteArray.empty (utf8 "msg")).data
      shouldBe (Sodium.hmacSha256 (utf8 "key") ByteArray.empty).data
        (PureHmac.hmacSha256 (utf8 "key") ByteArray.empty).data
      shouldBe (Sodium.hmacSha256 (rep 64 0x55) (utf8 "boundary")).data
        (PureHmac.hmacSha256 (rep 64 0x55) (utf8 "boundary")).data
      shouldBe (Sodium.hmacSha256 (rep 65 0x55) (utf8 "boundary")).data
        (PureHmac.hmacSha256 (rep 65 0x55) (utf8 "boundary")).data
    it "verifies constantTimeEq equality and mismatch behavior" do
      shouldBe (Sodium.constantTimeEq (utf8 "abcdef") (utf8 "abcdef")) true
      shouldBe (Sodium.constantTimeEq ByteArray.empty ByteArray.empty) true
      shouldBe (Sodium.constantTimeEq (utf8 "abcdef") (utf8 "abcdeg")) false
      shouldBe (Sodium.constantTimeEq (utf8 "abc") (utf8 "abcd")) false

private def sealerCompatSpec : Spec :=
  describe "Sealer and HmacKeyRing cross-compatibility" do
    it "cross-verifies single-key sealers and rejects tampering" do
      let secret := utf8 "shared-signing-secret-32-bytes!!"
      let codec := ByteCodec.binary (Nat × String)
      let pureS := Sealer.hmac secret codec
      let sodS := Sealer.sodiumHmac secret codec
      let val := (42, "alice")
      let tPure := pureS.mint val ()
      let tSod := sodS.mint val ()
      shouldBe (sodS.verify tPure).toOption (some val)
      shouldBe (pureS.verify tSod).toOption (some val)
      shouldBe (match sodS.verify { tPure with payload := codec.encode (43, "alice") } with
        | .error .badTag => true | _ => false) true
      shouldBe (match sodS.verify { tPure with tag := flipByte tPure.tag 0 0x01 } with
        | .error .badTag => true | _ => false) true
      shouldBe (match sodS.verify { tPure with tag := ByteArray.empty } with
        | .error .badTag => true | _ => false) true
    it "cross-verifies rotating HmacKeyRing sealers and rejects swapped/unknown/pruned kids" do
      let codec := ByteCodec.binary (Nat × String)
      let val := (42, "alice")
      let kr1 := HmacKeyRing.single "k1" (utf8 "secret-key-one-0000")
      let kr2 := kr1.rotate "k2" (rep 100 0x42)
      let pKr1 := Sealer.hmacKeyRing kr1 codec
      let sKr1 := Sealer.sodiumHmacKeyRing kr1 codec
      let pKr2 := Sealer.hmacKeyRing kr2 codec
      let sKr2 := Sealer.sodiumHmacKeyRing kr2 codec
      let tk1Pure := pKr1.mint val ()
      let tk2Sod := sKr2.mint (99, "bob") ()
      shouldBe (sKr2.verify tk1Pure).toOption (some val)
      shouldBe (pKr2.verify tk2Sod).toOption (some (99, "bob"))
      shouldBe (match sKr2.verify { tk1Pure with kid := "k2" } with
        | .error .badTag => true | _ => false) true
      shouldBe (match sKr2.verify { tk1Pure with kid := "ghost" } with
        | .error .badTag => true | _ => false) true
      let sKrPruned := Sealer.sodiumHmacKeyRing (kr2.prune "k1") codec
      shouldBe (match sKrPruned.verify (sKr1.mint val ()) with
        | .error .badTag => true | _ => false) true

private def argon2idSpec : Spec :=
  describe "Argon2id password hashing" do
    it "hashes, verifies, rejects bad hashes, and detects rehash needs" do
      let pwHash ← Sodium.hashPassword "correct horse battery staple" .testFast
      shouldBe (pwHash.startsWith "$argon2id$") true
      shouldBe (← Sodium.verifyPassword pwHash "correct horse battery staple") true
      shouldBe (← Sodium.verifyPassword pwHash "wrong password") false
      shouldBe (← Sodium.verifyPassword "not-a-valid-hash" "pw") false
      shouldBe (← Sodium.verifyPassword (String.ofList (List.replicate 200 'x')) "pw") false
      shouldBe (← Sodium.passwordNeedsRehash pwHash .testFast) false
      shouldBe (← Sodium.passwordNeedsRehash pwHash .interactive) true
      shouldBe (← Sodium.passwordNeedsRehash "bad" .testFast) true
      shouldBe
        (← Sodium.verifyPassword (pwHash ++ "\x00extra") "correct horse battery staple") false
      shouldBe (← Sodium.passwordNeedsRehash (pwHash ++ "\x00extra") .testFast) true
    it "validates parameters and handles empty and embedded-NUL passwords" do
      let pwHash ← Sodium.hashPassword "pw" .testFast
      shouldBe (← throwsIO (Sodium.hashPassword "pw" ⟨0, 8192⟩)) true
      shouldBe (← throwsIO (Sodium.hashPassword "pw" ⟨1, 4096⟩)) true
      shouldBe (← throwsIO (Sodium.passwordNeedsRehash pwHash ⟨0, 8192⟩)) true
      let emptyHash ← Sodium.hashPassword "" .testFast
      shouldBe (← Sodium.verifyPassword emptyHash "") true
      let nulHash ← Sodium.hashPassword "ab\x00cd" .testFast
      shouldBe (← Sodium.verifyPassword nulHash "ab\x00cd") true
      shouldBe (← Sodium.verifyPassword nulHash "ab") false

end PolyFunServer.CryptoTest

/-- Run all `PolyFunServer.Crypto` unit and differential property tests. -/
def main (args : List String) : IO UInt32 :=
  LSpec.lspecMain (do
    LSpec.describe "PolyFunServer.Crypto" do
      PolyFunServer.CryptoTest.hashAndHmacSpec
      PolyFunServer.CryptoTest.sealerCompatSpec
      PolyFunServer.CryptoTest.argon2idSpec
      PolyFunServer.CryptoTest.Property.spec) args
