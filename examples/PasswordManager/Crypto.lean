module

public import PolyFunServer.Seal
public import PolyFunServer.Auth
public import PasswordManager.Model

/-!
# Password hashing, MFA codes, and session token sealing

Reuses `PolyFunServer.Seal.hmacSha256`, `PolyFunServer.Seal.hmacBlockKey`,
`PolyFunServer.Seal.constantTimeEq`, `PolyFunServer.Seal.Sealer.hmacKeyRing`, and
`PolyFunServer.Schema.base64UrlEncode` to implement:
* Constant-time string comparison (`constantTimeStrEq`).
* Salted iterated HMAC-SHA256 password hashing (`derivePasswordHash`, `verifyPasswordHash`).
* Deterministic HMAC-SHA256 6-digit MFA code derivation (`deriveMfaCode`, `verifyMfaCodeStep`,
  `verifyMfaCode`).
* Tamper-evident key-rotating `Sealer` for `TokenClaims SessionState Nat Nat` (`vaultSealer`).
-/

@[expose] public section

namespace PasswordManager

open PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth

/-- Upper bound on password byte length to prevent unbounded KDF work. -/
def maxPasswordBytes : Nat := 1024

/-- Upper bound on username byte length. -/
def maxUsernameBytes : Nat := 128

/-- Upper bound on short metadata fields (`mfaSecret`, entry `title`, entry `username`). -/
def maxFieldBytes : Nat := 512

/-- Upper bound on client-encrypted entry ciphertext payload. -/
def maxCiphertextBytes : Nat := 65536

/-- Fixed salt used for dummy password hashing on unknown usernames to reduce timing leakage. -/
def dummyPasswordSalt : String := "polyfun-pm-dummy-salt-v1"

/-- Fixed 43-character dummy base64url digest matching SHA-256 output length. -/
def dummyPasswordHash : String := String.ofList (List.replicate 43 'A')

/-- Constant-time comparison for UTF-8 strings via `PolyFunServer.Seal.constantTimeEq`. -/
def constantTimeStrEq (a b : String) : Bool :=
  constantTimeEq a.toUTF8 b.toUTF8

/-- Generate a 16-byte base64url salt using OS randomness (`IO.getRandomBytes`). -/
def generateSalt : IO String := do
  let bytes ← IO.getRandomBytes 16
  pure (base64UrlEncode bytes)

/-- Iterated HMAC-SHA256 password key derivation with domain separation and precomputed block key
(preventing repeated hashing of long passwords inside the loop). Note: `rounds := 1000` is sized
for pure-Lean SHA-256 demonstration speed; production deployments should use a native Argon2id or
scrypt KDF. Returns a base64url-encoded 32-byte digest. -/
def derivePasswordHash (salt password : String) (rounds : Nat := 1000) : String := Id.run do
  let key := hmacBlockKey ("pm-pwd-v1:" ++ password).toUTF8
  let mut acc := hmacSha256 key (salt.toUTF8 ++ ByteArray.mk #[0, 0, 0, 1])
  for _ in [:rounds] do
    acc := hmacSha256 key acc
  return base64UrlEncode acc

/-- Verify `password` against stored `salt` and `expectedHash` in constant time. -/
def verifyPasswordHash (salt password expectedHash : String) (rounds : Nat := 1000) : Bool :=
  constantTimeStrEq (derivePasswordHash salt password rounds) expectedHash

/-- Derive a 6-digit decimal MFA code from `mfaSecret` and `timeStep` (defaulting to
`0` for deterministic single-step verification or `now / 30` for 30-second windows). -/
def deriveMfaCode (mfaSecret : String) (timeStep : Nat := 0) : String :=
  let digest := hmacSha256 ("pm-mfa-v1:" ++ mfaSecret).toUTF8 (toString timeStep).toUTF8
  if h : 4 ≤ digest.size then
    let b0 := (digest[0] &&& 0x7f).toNat
    let b1 := digest[1].toNat
    let b2 := digest[2].toNat
    let b3 := digest[3].toNat
    let raw := (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
    let s := toString (raw % 1000000)
    String.ofList (List.replicate (6 - s.length) '0') ++ s
  else
    "000000"

/-- Verify a submitted 6-digit MFA code against `mfaSecret` at `timeStep` (checking both `timeStep`
and `timeStep - 1` without short-circuiting), returning the matched time step for replay
tracking. -/
def verifyMfaCodeStep (mfaSecret code : String) (timeStep : Nat) : Option Nat :=
  let curr := constantTimeStrEq (deriveMfaCode mfaSecret timeStep) code
  let prev :=
    if timeStep > 0 then constantTimeStrEq (deriveMfaCode mfaSecret (timeStep - 1)) code
    else false
  if curr then some timeStep
  else if prev then some (timeStep - 1)
  else none

/-- Verify a submitted 6-digit MFA code against `mfaSecret` at `timeStep` (accepting `timeStep`
and `timeStep - 1` for minor clock skew) in constant time. -/
def verifyMfaCode (mfaSecret code : String) (timeStep : Nat) : Bool :=
  (verifyMfaCodeStep mfaSecret code timeStep).isSome

/-- Key-rotating HMAC-SHA256 sealer for password-manager session token claims (uses
`PolyFunServer.Seal.Sealer.hmacKeyRing` and kernel-verified `ByteCodec.binary`). -/
def vaultSealer (keyRing : KeyRing) :
    Sealer (TokenClaims SessionState Nat Nat) KeyedToken Unit (SealError DecodeError) :=
  Sealer.hmacKeyRing keyRing (ByteCodec.binary (TokenClaims SessionState Nat Nat))

end PasswordManager
