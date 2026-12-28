import PolyFunServer.Crypto

/-!
# Tests for `PolyFunServer.Crypto`

Verifies FIPS 180-4 SHA-256 vectors, RFC 4231 HMAC-SHA256 vectors (including empty keys and keys
longer than one 64-byte block), `Sodium.constantTimeEq`, and bidirectional wire compatibility
with pure-Lean `PolyFunServer.Seal` sealers (single-key and rotating `KeyRing`).
-/

namespace PolyFunServer.CryptoTest

open PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Crypto

/-- Lowercase hexadecimal rendering of bytes. -/
private def hex (bytes : ByteArray) : String :=
  String.join (bytes.toList.map fun b ↦
    let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)])

/-- UTF-8 bytes of a string. -/
private def utf8 (s : String) : ByteArray := s.toUTF8

/-- `n` copies of the byte `b`. -/
private def rep (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

/-- Assert a boolean condition with a diagnostic message. -/
private def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL: {label}")
  IO.println s!"  ok: {label}"

end PolyFunServer.CryptoTest

open PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Crypto PolyFunServer.CryptoTest

/-- Run all `PolyFunServer.Crypto` test vectors and cross-compatibility checks. -/
def main : IO Unit := do
  IO.println "Running PolyFunServer.Crypto (libsodium) tests..."

  -- SHA-256 (FIPS 180-4).
  check "SHA-256 empty string" <|
    hex (Sodium.sha256 (utf8 "")) ==
      "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  check "SHA-256 abc" <|
    hex (Sodium.sha256 (utf8 "abc")) ==
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  check "SHA-256 448-bit message" <|
    hex (Sodium.sha256 (utf8 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) ==
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
  check "SHA-256 matches pure-Lean SHA256" <|
    Sodium.sha256 (utf8 "polyfun-server") == SHA256.hash (utf8 "polyfun-server")

  -- HMAC-SHA256 (RFC 4231 cases 1, 2, 6, 7 + empty key).
  check "HMAC-SHA256 RFC 4231 case 1" <|
    hex (Sodium.hmacSha256 (rep 20 0x0b) (utf8 "Hi There")) ==
      "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
  check "HMAC-SHA256 RFC 4231 case 2" <|
    hex (Sodium.hmacSha256 (utf8 "Jefe") (utf8 "what do ya want for nothing?")) ==
      "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
  check "HMAC-SHA256 RFC 4231 case 6 (131-byte key)" <|
    hex (Sodium.hmacSha256 (rep 131 0xaa)
        (utf8 "Test Using Larger Than Block-Size Key - Hash Key First")) ==
      "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
  check "HMAC-SHA256 RFC 4231 case 7 (131-byte key, long msg)" <|
    hex (Sodium.hmacSha256 (rep 131 0xaa)
        (utf8 ("This is a test using a larger than block-size key and a larger " ++
               "than block-size data. The key needs to be hashed before being used " ++
               "by the HMAC algorithm."))) ==
      "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"
  check "HMAC-SHA256 empty key matches pure Lean" <|
    Sodium.hmacSha256 ByteArray.empty (utf8 "msg") == hmacSha256 ByteArray.empty (utf8 "msg")
  check "HMAC-SHA256 empty message matches pure Lean" <|
    Sodium.hmacSha256 (utf8 "key") ByteArray.empty == hmacSha256 (utf8 "key") ByteArray.empty
  check "HMAC-SHA256 64-byte key boundary matches pure Lean" <|
    Sodium.hmacSha256 (rep 64 0x55) (utf8 "boundary") ==
      hmacSha256 (rep 64 0x55) (utf8 "boundary")
  check "HMAC-SHA256 65-byte key boundary matches pure Lean" <|
    Sodium.hmacSha256 (rep 65 0x55) (utf8 "boundary") ==
      hmacSha256 (rep 65 0x55) (utf8 "boundary")

  -- Constant-time equality.
  check "constantTimeEq equal non-empty" <|
    Sodium.constantTimeEq (utf8 "abcdef") (utf8 "abcdef")
  check "constantTimeEq equal empty" <|
    Sodium.constantTimeEq ByteArray.empty ByteArray.empty
  check "constantTimeEq rejects single-bit flip" <|
    !Sodium.constantTimeEq (utf8 "abcdef") (utf8 "abcdeg")
  check "constantTimeEq rejects different lengths" <|
    !Sodium.constantTimeEq (utf8 "abc") (utf8 "abcd")

  -- Bidirectional cross-compat: single-key SealedToken.
  let secret := utf8 "shared-signing-secret-32-bytes!!"
  let codec := ByteCodec.binary (Nat × String)
  let pureS := Sealer.hmac secret codec
  let sodS := sodiumHmacSealer secret codec
  let val := (42, "alice")
  let tPure := pureS.mint val ()
  let tSod := sodS.mint val ()
  check "pure-Lean mint verifies under libsodium" <|
    (sodS.verify tPure).toOption == some val
  check "libsodium mint verifies under pure-Lean" <|
    (pureS.verify tSod).toOption == some val
  check "libsodium rejects tampered payload" <|
    match sodS.verify { tPure with payload := codec.encode (43, "alice") } with
    | .error .badTag => true
    | _ => false
  check "libsodium rejects tampered tag" <|
    let badTag := tPure.tag.set! 0 (tPure.tag.get! 0 ^^^ 0x01)
    match sodS.verify { tPure with tag := badTag } with
    | .error .badTag => true
    | _ => false
  check "libsodium rejects short tag" <|
    match sodS.verify { tPure with tag := ByteArray.empty } with
    | .error .badTag => true
    | _ => false

  -- Bidirectional cross-compat: rotating KeyRing & KeyedToken.
  let kr1 := KeyRing.single "k1" (utf8 "secret-key-one-0000")
  let kr2 := kr1.rotate "k2" (rep 100 0x42)
  let pKr1 := Sealer.hmacKeyRing kr1 codec
  let sKr1 := sodiumKeyRingSealer kr1 codec
  let pKr2 := Sealer.hmacKeyRing kr2 codec
  let sKr2 := sodiumKeyRingSealer kr2 codec
  let tk1Pure := pKr1.mint val ()
  let tk2Sod := sKr2.mint (99, "bob") ()
  check "KeyRing pure k1 verifies under libsodium k2" <|
    (sKr2.verify tk1Pure).toOption == some val
  check "KeyRing libsodium k2 (>64B key) verifies under pure k2" <|
    (pKr2.verify tk2Sod).toOption == some (99, "bob")
  check "KeyRing libsodium rejects swapped kid" <|
    match sKr2.verify { tk1Pure with kid := "k2" } with
    | .error .badTag => true
    | _ => false
  check "KeyRing libsodium rejects unknown kid" <|
    match sKr2.verify { tk1Pure with kid := "ghost" } with
    | .error .badTag => true
    | _ => false
  let sKrPruned := sodiumKeyRingSealer (kr2.prune "k1") codec
  check "KeyRing libsodium rejects pruned k1" <|
    match sKrPruned.verify (sKr1.mint val ()) with
    | .error .badTag => true
    | _ => false

  -- Argon2id password hashing (`crypto_pwhash_ALG_ARGON2ID13`).
  let pwHash ← Sodium.hashPassword "correct horse battery staple" .testFast
  check "Argon2id hash has $argon2id$ prefix" (pwHash.startsWith "$argon2id$")
  check "Argon2id verifies matching password"
    (← Sodium.verifyPassword pwHash "correct horse battery staple")
  check "Argon2id rejects wrong password"
    !(← Sodium.verifyPassword pwHash "wrong password")
  check "Argon2id rejects malformed hash"
    !(← Sodium.verifyPassword "not-a-valid-hash" "pw")
  check "Argon2id rejects oversized hash"
    !(← Sodium.verifyPassword (String.ofList (List.replicate 200 'x')) "pw")
  check "Argon2id needsRehash false for matching params"
    !(← Sodium.passwordNeedsRehash pwHash .testFast)
  check "Argon2id needsRehash true for stronger params"
    (← Sodium.passwordNeedsRehash pwHash .interactive)
  check "Argon2id needsRehash true for malformed hash"
    (← Sodium.passwordNeedsRehash "bad" .testFast)
  let badParamsErr ←
    try
      let _ ← Sodium.hashPassword "pw" ⟨0, 8192⟩
      pure false
    catch _ => pure true
  check "Argon2id rejects opsLimit=0" badParamsErr
  let badMemErr ←
    try
      let _ ← Sodium.hashPassword "pw" ⟨1, 4096⟩
      pure false
    catch _ => pure true
  check "Argon2id rejects memLimit<MEMLIMIT_MIN" badMemErr
  let badRehashErr ←
    try
      let _ ← Sodium.passwordNeedsRehash pwHash ⟨0, 8192⟩
      pure false
    catch _ => pure true
  check "Argon2id needsRehash rejects opsLimit=0" badRehashErr
  let emptyHash ← Sodium.hashPassword "" .testFast
  check "Argon2id empty password round-trip" (← Sodium.verifyPassword emptyHash "")
  let nulHash ← Sodium.hashPassword "ab\x00cd" .testFast
  check "Argon2id embedded-NUL password matches exact bytes"
    ((← Sodium.verifyPassword nulHash "ab\x00cd") && !(← Sodium.verifyPassword nulHash "ab"))
  check "Argon2id rejects embedded-NUL stored hash"
    (!(← Sodium.verifyPassword (pwHash ++ "\x00extra") "correct horse battery staple") &&
      (← Sodium.passwordNeedsRehash (pwHash ++ "\x00extra") .testFast))

  IO.println "All PolyFunServer.Crypto tests passed!"
