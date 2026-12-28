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
      t.tag = hmacSha256 key (Sealer.macInput t.payload) ∧ codec.decode t.payload = .ok c :=
  Sealer.hmac_verify_eq_ok_iff

/-- Domain separation between `KeyedToken` and `Sealer.hmac`. -/
example (kid : String) (p₁ p₂ : ByteArray) :
    KeyedToken.macInput kid p₁ ≠ Sealer.macInput p₂ :=
  KeyedToken.domain_separation_disjoint kid p₁ p₂

-- Pre-MAC `kid` and token bounds reject outer/inner 0xff floods and oversized inputs.
#guard
  let badOuter := base64UrlEncode (rep 16 0xff)
  let badInner := base64UrlEncode (ByteArray.mk #[0x01] ++ rep 16 0xff)
  let hugeKid := base64UrlEncode (rep 130 0x41)
  let hugeTok := String.ofList (List.replicate (KeyedToken.defaultMaxTokenBytes + 1) 'a')
  let okTok : KeyedToken := { kid := "k1", payload := utf8 "p", tag := utf8 "t" }
  (KeyedToken.ofTextBounded s!"{badOuter}.AA.AA").toOption.isNone &&
  (KeyedToken.ofTextBounded s!"{badInner}.AA.AA").toOption.isNone &&
  (KeyedToken.ofTextBounded s!"{hugeKid}.AA.AA").toOption.isNone &&
  (KeyedToken.ofTextBounded hugeTok).toOption.isNone &&
  (KeyedToken.ofTextBounded okTok.toText).toOption == some okTok

/-! ## Verified binary codec and `KeyRing` rotation tests -/

private def kr1 : KeyRing := KeyRing.single "k1" (utf8 "secret-key-one")
private def kr2 : KeyRing := kr1.rotate "k2" (utf8 "secret-key-two")

private def binSealer1 : Sealer (Nat × Nat) KeyedToken Unit (SealError DecodeError) :=
  Sealer.hmacKeyRing kr1 (ByteCodec.binary (Nat × Nat))

private def binSealer2 : Sealer (Nat × Nat) KeyedToken Unit (SealError DecodeError) :=
  Sealer.hmacKeyRing kr2 (ByteCodec.binary (Nat × Nat))

private def t1 : KeyedToken := binSealer1.mint (10, 20) ()
private def t2 : KeyedToken := binSealer2.mint (30, 40) ()

#guard binSealer1.verify t1 matches .ok (10, 20)
#guard binSealer2.verify t1 matches .ok (10, 20)
#guard binSealer2.verify t2 matches .ok (30, 40)
#guard binSealer1.verify t2 matches .error .badTag
-- Swapping kid across keys fails MAC check
#guard binSealer2.verify { t1 with kid := "k2" } matches .error .badTag
-- Unknown kid returns badTag
#guard binSealer2.verify { t1 with kid := "unknown" } matches .error .badTag
-- KeyedToken text round-trip, empty/Unicode kids, and malformed inputs
#guard (KeyedToken.ofText t1.toText).toOption == some t1
#guard
  let tk : KeyedToken := { kid := "", payload := utf8 "p", tag := utf8 "t" }
  (KeyedToken.ofText tk.toText).toOption == some tk
#guard
  let tk : KeyedToken := { kid := "key-🔑-2026", payload := utf8 "p", tag := utf8 "t" }
  (KeyedToken.ofText tk.toText).toOption == some tk
#guard (KeyedToken.ofText "a.b").toOption.isNone
#guard (KeyedToken.ofText "a.b.c.d").toOption.isNone
#guard (KeyedToken.ofText "..").toOption.isNone
#guard (KeyedToken.ofText "AA==.AA==.AA==").toOption.isNone
-- Duplicate kid rotation rejected by `rotate?`, allowed prune removes retired key
#guard (kr1.rotate? "k1" (utf8 "dup")).isNone
#guard (kr2.rotate? "k1" (utf8 "dup")).isNone
#guard (kr2.rotate? "k3" (utf8 "secret-key-three")).isSome
#guard ((kr2.prune "k1").lookup "k1").isNone
-- End-to-end kernel-verified completeness & injectivity with `ByteCodec.binary`
example (kr : KeyRing) (c : Nat × Nat) :
    (Sealer.hmacKeyRing kr (ByteCodec.binary (Nat × Nat))).verify
      ((Sealer.hmacKeyRing kr (ByteCodec.binary (Nat × Nat))).mint c ()) = .ok c :=
  Sealer.Lawful.verify_mint c ()

example {k1 k2 : String} {p1 p2 : ByteArray}
    (h : KeyedToken.macInput k1 p1 = KeyedToken.macInput k2 p2) : k1 = k2 ∧ p1 = p2 :=
  KeyedToken.macInput_injective h

example (t : KeyedToken) : KeyedToken.ofText t.toText = .ok t :=
  KeyedToken.ofText_toText t

example (c : Nat × Nat) :
    (Sealer.hmacKeyRing (kr1.rotate "k2" (utf8 "secret-key-two"))
      (ByteCodec.binary (Nat × Nat))).verify (binSealer1.mint c ()) = .ok c :=
  Sealer.hmacKeyRing_rotate_verifies_old kr1 (utf8 "secret-key-two")
    (ByteCodec.binary (Nat × Nat)) (by decide) c

/-! ## `GenericKeyRing`, `HasVerifyKey`, `MacBackend`, and `TokenTextCodec` checks -/

private structure DemoPair where
  sk : Nat
  pk : Nat
  deriving DecidableEq

private instance : HasVerifyKey DemoPair Nat where
  verifyKey p := p.pk

private def demoAsym1 : GenericKeyRing (Option UInt32) DemoPair Nat :=
  GenericKeyRing.single (some 1) ⟨100, 10⟩

private def demoAsym2 : GenericKeyRing (Option UInt32) DemoPair Nat :=
  demoAsym1.rotate (some 2) ⟨200, 20⟩

#guard demoAsym2.lookup (some 1) == some 10
#guard demoAsym2.lookup (some 2) == some 20
#guard demoAsym2.toVerifyRing.lookup (some 1) == some 10
#guard (demoAsym2.rotate? (some 1) ⟨300, 30⟩).isNone
#guard ((demoAsym2.prune (some 1)).lookup (some 1)).isNone
#guard (KeyRing.ofEntries? "k1" (utf8 "a") [("k2", utf8 "b")]).isSome
#guard (KeyRing.ofEntries? "k1" (utf8 "a") [("k1", utf8 "b")]).isNone
#guard (KeyRing.ofEntries? "k1" (utf8 "a") [("k2", utf8 "b"), ("k2", utf8 "c")]).isNone
#guard (TokenTextCodec.keyedToken.ofText (TokenTextCodec.keyedToken.toText t1)).toOption ==
  some t1

example (kr : GenericKeyRing (Option UInt32) DemoPair Nat) (hd : kr.DistinctKids)
    (kid : Option UInt32) : (kr.prune kid).DistinctKids :=
  GenericKeyRing.distinctKids_prune kid hd

example {activeKid : String} {activeKey : ByteArray} {retired : List (String × ByteArray)}
    {kr : KeyRing} (h : KeyRing.ofEntries? activeKid activeKey retired = some kr) :
    kr.DistinctKids :=
  GenericKeyRing.distinctKids_of_ofEntries?_eq_some h

example (t : SealedToken) :
    TokenTextCodec.sealedToken.ofText (TokenTextCodec.sealedToken.toText t) = .ok t :=
  TokenTextCodec.Lawful.ofText_toText t

end PolyFunServer.SealTest.Vectors
