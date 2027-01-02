import LSpec
import PolyFunServer.Seal

/-!
# SHA-256 and HMAC-SHA256 test vectors, and sealer round trips

* SHA-256: FIPS 180-4 examples (empty string, `"abc"`, 448-bit, and 896-bit messages).
* HMAC-SHA256: RFC 4231 test cases 1, 2, 3, 4, 5, 6, and 7.
* `Sealer.hmac`, `KeyedToken`, `HmacKeyRing`, `KeyRing`, and `TokenTextCodec` round-trips.
-/

namespace PolyFunServer.SealTest.Vectors

open LSpec PolyFunServer.Seal PolyFunServer.Schema

/-- Lowercase hexadecimal rendering of bytes. -/
def hex (bytes : ByteArray) : String :=
  String.join (bytes.toList.map fun b ↦
    let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)])

/-- UTF-8 bytes of a string. -/
def utf8 (s : String) : ByteArray := s.toUTF8

/-- `n` copies of the byte `b`. -/
def rep (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

/-- Decode a lowercase/uppercase hex string (ignoring whitespace) into bytes for test vectors. -/
private def unhex (s : String) : ByteArray :=
  let nibble (c : Char) : Nat :=
    if '0' ≤ c && c ≤ '9' then c.toNat - 48
    else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87
    else c.toNat - 55
  let cs := s.toList.filter fun c ↦ c != ' ' && c != '\n'
  let rec go (acc : Array UInt8) : List Char → Array UInt8
    | hi :: lo :: rest => go (acc.push (UInt8.ofNat (nibble hi * 16 + nibble lo))) rest
    | _ => acc
  ⟨go #[] cs⟩

/-- A sealer for pairs of naturals through the JSON schema codec. -/
def pairSealer : Sealer (Nat × Nat) SealedToken Unit (SealError DecodeError) :=
  Sealer.hmac (utf8 "server-secret") (ByteCodec.json (Nat × Nat))

/-- The same sealer under a different key. -/
def otherSealer : Sealer (Nat × Nat) SealedToken Unit (SealError DecodeError) :=
  Sealer.hmac (utf8 "another-secret") (ByteCodec.json (Nat × Nat))

/-- Unsigned test-only sealer for pairs of naturals. -/
def unsignedPairSealer : Sealer (Nat × Nat) ByteArray Unit DecodeError :=
  Sealer.unsigned (ByteCodec.json (Nat × Nat))

private def kr1 : HmacKeyRing := HmacKeyRing.single "k1" (utf8 "secret-key-one")
private def kr2 : HmacKeyRing := kr1.rotate "k2" (utf8 "secret-key-two")

private def binSealer1 : Sealer (Nat × Nat) KeyedToken Unit (SealError DecodeError) :=
  Sealer.hmacKeyRing kr1 (ByteCodec.binary (Nat × Nat))

private def binSealer2 : Sealer (Nat × Nat) KeyedToken Unit (SealError DecodeError) :=
  Sealer.hmacKeyRing kr2 (ByteCodec.binary (Nat × Nat))

private def t1 : KeyedToken := binSealer1.mint (10, 20) ()
private def t2 : KeyedToken := binSealer2.mint (30, 40) ()

private structure DemoPair where
  sk : Nat
  pk : Nat
  deriving DecidableEq

private instance : HasVerifyKey DemoPair Nat where
  verifyKey p := p.pk

private def demoAsym1 : KeyRing (Option UInt32) DemoPair Nat :=
  KeyRing.single (some 1) ⟨100, 10⟩

private def demoAsym2 : KeyRing (Option UInt32) DemoPair Nat :=
  demoAsym1.rotate (some 2) ⟨200, 20⟩

private def hashVectorsSpec : Spec :=
  describe "FIPS 180-4 SHA-256 and RFC 4231 HMAC-SHA256" do
    it "matches FIPS 180-4 SHA-256 vectors" do
      shouldBe (hex (SHA256.hash (utf8 "")))
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      shouldBe (hex (SHA256.hash (utf8 "abc")))
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
      shouldBe (hex (SHA256.hash (utf8 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")))
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
      let msg896 :=
        "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
        "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
      shouldBe (hex (SHA256.hash (utf8 msg896)))
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
    it "matches RFC 4231 HMAC-SHA256 cases 1 through 7" do
      shouldBe (hex (PureHmac.hmacSha256 (rep 20 0x0b) (utf8 "Hi There")))
        "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
      shouldBe (hex (PureHmac.hmacSha256 (utf8 "Jefe") (utf8 "what do ya want for nothing?")))
        "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
      shouldBe (hex (PureHmac.hmacSha256 (rep 20 0xaa) (rep 50 0xdd)))
        "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"
      let k4 := unhex "0102030405060708090a0b0c0d0e0f10111213141516171819"
      shouldBe (hex (PureHmac.hmacSha256 k4 (rep 50 0xcd)))
        "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"
      expect ((hex (PureHmac.hmacSha256 (rep 20 0x0c) (utf8 "Test With Truncation"))).startsWith
        "a3b6167473100ee06e0c796c2955552b")
      shouldBe (hex (PureHmac.hmacSha256 (rep 131 0xaa)
          (utf8 "Test Using Larger Than Block-Size Key - Hash Key First")))
        "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
      let msg7 :=
        "This is a test using a larger than block-size key and a larger " ++
        "than block-size data. The key needs to be hashed before being used " ++
        "by the HMAC algorithm."
      shouldBe (hex (PureHmac.hmacSha256 (rep 131 0xaa) (utf8 msg7)))
        "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"

private def sealerSpec : Spec :=
  describe "Sealer and KeyedToken" do
    it "verifies and rejects tampered SealedToken values" do
      let t := pairSealer.mint (3, 4) ()
      expect (pairSealer.verify t matches .ok (3, 4))
      expect (otherSealer.verify t matches .error .badTag)
      expect (pairSealer.verify { t with payload := (ByteCodec.json (Nat × Nat)).encode (3, 5) }
        matches .error .badTag)
      expect ((SealedToken.ofText t.toText).toOption == some t)
      expect (SealedToken.ofText "no-dot-here").toOption.isNone
      expect (unsignedPairSealer.verify (unsignedPairSealer.mint (7, 8) ()) matches .ok (7, 8))
    it "enforces pre-MAC kid and token bounds and rejects invalid UTF-8 kids" do
      let badOuter := base64UrlEncode (rep 16 0xff)
      let badInner := base64UrlEncode (ByteArray.mk #[0x01] ++ rep 16 0xff)
      let hugeKid := base64UrlEncode (rep 130 0x41)
      let hugeTok := String.ofList (List.replicate (KeyedToken.defaultMaxTokenBytes + 1) 'a')
      let okTok : KeyedToken := { kid := "k1", payload := utf8 "p", tag := utf8 "t" }
      expect (KeyedToken.ofText s!"{badOuter}.AA.AA").toOption.isNone
      expect (KeyedToken.ofText s!"{badInner}.AA.AA").toOption.isNone
      expect (KeyedToken.ofText s!"{hugeKid}.AA.AA").toOption.isNone
      expect (KeyedToken.ofText hugeTok).toOption.isNone
      expect (TokenTextCodec.ofText (Tok := KeyedToken) s!"{hugeKid}.AA.AA").toOption.isNone
      expect (TokenTextCodec.ofText (Tok := KeyedToken) hugeTok).toOption.isNone
      expect ((KeyedToken.ofText okTok.toText).toOption == some okTok)
    it "supports HmacKeyRing rotation, kid binding, and malformed rejection" do
      expect (binSealer1.verify t1 matches .ok (10, 20))
      expect (binSealer2.verify t1 matches .ok (10, 20))
      expect (binSealer2.verify t2 matches .ok (30, 40))
      expect (binSealer1.verify t2 matches .error .badTag)
      expect (binSealer2.verify { t1 with kid := "k2" } matches .error .badTag)
      expect (binSealer2.verify { t1 with kid := "unknown" } matches .error .badTag)
      expect ((KeyedToken.ofText t1.toText).toOption == some t1)
      let emptyKid : KeyedToken := { kid := "", payload := utf8 "p", tag := utf8 "t" }
      let uniKid : KeyedToken := { kid := "key-🔑-2026", payload := utf8 "p", tag := utf8 "t" }
      expect ((KeyedToken.ofText emptyKid.toText).toOption == some emptyKid)
      expect ((KeyedToken.ofText uniKid.toText).toOption == some uniKid)
      for bad in ["a.b", "a.b.c.d", "A.AA.AA", s!"{base64UrlEncode (rep 4 0xff)}.AA.AA"] do
        expect (KeyedToken.ofText bad).toOption.isNone

private def keyRingSpec : Spec :=
  describe "HmacKeyRing and KeyRing" do
    it "rejects duplicate kids and supports pruning and TokenTextCodec" do
      expect (kr1.rotate? "k1" (utf8 "dup")).isNone
      expect (kr2.rotate? "k1" (utf8 "dup")).isNone
      expect (kr2.rotate? "k3" (utf8 "secret-key-three")).isSome
      expect ((kr2.prune "k1").lookup "k1").isNone
      shouldBe (demoAsym2.lookup (some 1)) (some 10)
      shouldBe (demoAsym2.lookup (some 2)) (some 20)
      shouldBe (demoAsym2.toPublicRing.lookup (some 1)) (some 10)
      expect (demoAsym2.rotate? (some 1) ⟨300, 30⟩).isNone
      expect ((demoAsym2.prune (some 1)).lookup (some 1)).isNone
      expect (HmacKeyRing.ofEntries? "k1" (utf8 "a") [("k2", utf8 "b")]).isSome
      expect (HmacKeyRing.ofEntries? "k1" (utf8 "a") [("k1", utf8 "b")]).isNone
      expect (HmacKeyRing.ofEntries? "k1" (utf8 "a") [("k2", utf8 "b"), ("k2", utf8 "c")]).isNone
      expect ((TokenTextCodec.ofText (Tok := KeyedToken) (TokenTextCodec.toText t1)).toOption ==
        some t1)

/-- `LSpec` suite for `PolyFunServer.Seal` vectors and round-trips. -/
def spec : Spec :=
  describe "Seal Vectors" do
    hashVectorsSpec
    sealerSpec
    keyRingSpec

-- Kernel-verified proofs preserved from the original vector suite.
example (key : ByteArray) (codec : ByteCodec (Nat × Nat) DecodeError) [codec.Lawful]
    (c : Nat × Nat) :
    (Sealer.hmac key codec).verify ((Sealer.hmac key codec).mint c ()) = .ok c :=
  Sealer.Lawful.verify_mint (B := Sealer.hmac key codec) c ()

example (t : SealedToken) : SealedToken.ofText t.toText = .ok t :=
  SealedToken.ofText_toText t

example (key : ByteArray) (codec : ByteCodec (Nat × Nat) DecodeError)
    (t : SealedToken) (c : Nat × Nat) :
    (Sealer.hmac key codec).verify t = .ok c ↔
      t.tag = PureHmac.hmacSha256 key (Sealer.macInput t.payload) ∧
        codec.decode t.payload = .ok c :=
  Sealer.hmac_verify_eq_ok_iff

example (kid : String) (p₁ p₂ : ByteArray) :
    KeyedToken.macInput kid p₁ ≠ Sealer.macInput p₂ :=
  KeyedToken.macInput_ne_sealer_macInput kid p₁ p₂

example (kr : HmacKeyRing) (c : Nat × Nat) :
    (Sealer.hmacKeyRing kr (ByteCodec.binary (Nat × Nat))).verify
      ((Sealer.hmacKeyRing kr (ByteCodec.binary (Nat × Nat))).mint c ()) = .ok c :=
  Sealer.Lawful.verify_mint c ()

example {k1 k2 : String} {p1 p2 : ByteArray}
    (h : KeyedToken.macInput k1 p1 = KeyedToken.macInput k2 p2) : k1 = k2 ∧ p1 = p2 :=
  KeyedToken.macInput_injective h

example (t : KeyedToken) : KeyedToken.ofTextUnbounded t.toText = .ok t :=
  KeyedToken.ofTextUnbounded_toText t

example (c : Nat × Nat) :
    (Sealer.hmacKeyRing (kr1.rotate "k2" (utf8 "secret-key-two"))
      (ByteCodec.binary (Nat × Nat))).verify (binSealer1.mint c ()) = .ok c :=
  Sealer.hmacKeyRing_rotate_verifies_old kr1 (utf8 "secret-key-two")
    (ByteCodec.binary (Nat × Nat)) (by decide) c

example (kr : KeyRing (Option UInt32) DemoPair Nat) (hd : kr.DistinctKids)
    (kid : Option UInt32) : (kr.prune kid).DistinctKids :=
  KeyRing.distinctKids_prune kid hd

example {activeKid : String} {activeKey : ByteArray} {retired : List (String × ByteArray)}
    {kr : HmacKeyRing} (h : HmacKeyRing.ofEntries? activeKid activeKey retired = some kr) :
    kr.DistinctKids :=
  KeyRing.distinctKids_of_ofEntries?_eq_some h

example (t : SealedToken) :
    TokenTextCodec.ofText (TokenTextCodec.toText t) = .ok t :=
  TokenTextCodec.Lawful.ofText_toText (codec := SealedToken.textCodec) t

end PolyFunServer.SealTest.Vectors
