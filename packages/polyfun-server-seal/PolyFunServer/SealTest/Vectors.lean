import PolyFunServer.Seal

/-!
# SHA-256 and HMAC-SHA256 test vectors, and sealer round trips

* SHA-256: the FIPS 180-4 / NIST examples (empty string, `"abc"`, the 448-bit message).
* HMAC-SHA256: RFC 4231 test cases 1, 2, and 6 (key longer than one block).
* `Sealer.hmac`: round trip, tampered payload, tampered tag, and the text form.
-/

namespace PolyFunServer.SealTest.Vectors

open PolyFunServer.Seal PolyFunServer.Schema

/-- Lowercase hexadecimal rendering of bytes. -/
def hex (bytes : ByteArray) : String :=
  String.join (bytes.toList.map fun b ↦
    let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)])

/-- UTF-8 bytes of a string. -/
def utf8 (s : String) : ByteArray := s.toUTF8

/-- `n` copies of the byte `b`. -/
def rep (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

#guard hex (SHA256.hash (utf8 "")) ==
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hex (SHA256.hash (utf8 "abc")) ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hex (SHA256.hash (utf8 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

-- RFC 4231, test case 1.
#guard hex (hmacSha256 (rep 20 0x0b) (utf8 "Hi There")) ==
  "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
-- RFC 4231, test case 2.
#guard hex (hmacSha256 (utf8 "Jefe") (utf8 "what do ya want for nothing?")) ==
  "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
-- RFC 4231, test case 6 (key longer than the block size).
#guard hex (hmacSha256 (rep 131 0xaa)
    (utf8 "Test Using Larger Than Block-Size Key - Hash Key First")) ==
  "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"

/-- A sealer for pairs of naturals through the JSON schema codec. -/
def pairSealer : Sealer (Nat × Nat) SealedToken Unit (SealError DecodeError) :=
  Sealer.hmac (utf8 "server-secret") (ByteCodec.json (Nat × Nat))

/-- The same sealer under a different key. -/
def otherSealer : Sealer (Nat × Nat) SealedToken Unit (SealError DecodeError) :=
  Sealer.hmac (utf8 "another-secret") (ByteCodec.json (Nat × Nat))

/-- Unsigned test-only sealer for pairs of naturals. -/
def unsignedPairSealer : Sealer (Nat × Nat) ByteArray Unit DecodeError :=
  Sealer.unsigned (ByteCodec.json (Nat × Nat))

#guard pairSealer.verify (pairSealer.mint (3, 4) ()) matches .ok (3, 4)
#guard otherSealer.verify (pairSealer.mint (3, 4) ()) matches .error .badTag
#guard
  let t := pairSealer.mint (3, 4) ()
  pairSealer.verify { t with payload := (ByteCodec.json (Nat × Nat)).encode (3, 5) } matches
    .error .badTag
#guard
  let t := pairSealer.mint (3, 4) ()
  (SealedToken.ofText t.toText).toOption == some t
#guard (SealedToken.ofText "no-dot-here").toOption.isNone
#guard unsignedPairSealer.verify (unsignedPairSealer.mint (7, 8) ()) matches .ok (7, 8)

/-- The HMAC sealer is lawful for any lawful codec: a proof, not a test. -/
example (key : ByteArray) (codec : ByteCodec (Nat × Nat) DecodeError) [codec.Lawful]
    (c : Nat × Nat) :
    (Sealer.hmac key codec).verify ((Sealer.hmac key codec).mint c ()) = .ok c :=
  Sealer.Lawful.verify_mint (B := Sealer.hmac key codec) c ()

/-- Text encoding and decoding round-trip on every sealed token. -/
example (t : SealedToken) : SealedToken.ofText t.toText = .ok t :=
  SealedToken.ofText_toText t

/-- Acceptance characterization for the HMAC sealer. -/
example (key : ByteArray) (codec : ByteCodec (Nat × Nat) DecodeError)
    (t : SealedToken) (c : Nat × Nat) :
    (Sealer.hmac key codec).verify t = .ok c ↔
      t.tag = hmacSha256 key t.payload ∧ codec.decode t.payload = .ok c :=
  Sealer.hmac_verify_eq_ok_iff

end PolyFunServer.SealTest.Vectors
