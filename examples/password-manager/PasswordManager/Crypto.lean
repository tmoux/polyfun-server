module

public import PolyFunServer.Seal
public import PolyFunServer.Crypto
public import PolyFunServer.Auth
public import PasswordManager.Model

/-!
# Password hashing, RFC 6238 TOTP-SHA256, and session token sealing

Reuses `PolyFunServer.Crypto.Sodium` for Argon2id password hashing and
`PolyFunServer.Seal` for constant-time comparison, HMAC-SHA256, and key-rotating token sealing:
* `constantTimeStrEq`: constant-time UTF-8 string comparison.
* `u64BeBytes` / `totpSha256` / `deriveMfaCode` / `verifyMfaCodeStep` / `verifyMfaCode`:
  RFC 6238 TOTP-SHA256 with RFC 4226 §5.3 dynamic truncation.
* `vaultSealer`: kernel-verified key-rotating HMAC-SHA256 sealer for session token claims.
-/

@[expose] public section

namespace PasswordManager

open PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Crypto

/-- Upper bound on password byte length to prevent unbounded KDF work. -/
def maxPasswordBytes : Nat := 1024

/-- Upper bound on username byte length. -/
def maxUsernameBytes : Nat := 128

/-- Upper bound on short metadata fields (`mfaSecret`, entry `title`, entry `username`). -/
def maxFieldBytes : Nat := 512

/-- Upper bound on client-encrypted entry ciphertext payload. -/
def maxCiphertextBytes : Nat := 65536

/-- Constant-time comparison for UTF-8 strings via `PolyFunServer.Seal.constantTimeEq`. -/
def constantTimeStrEq (a b : String) : Bool :=
  constantTimeEq a.toUTF8 b.toUTF8

/-- Encode the lower 64 bits of `n` as an 8-byte big-endian counter per RFC 4226 §5.3. -/
def u64BeBytes (n : Nat) : ByteArray :=
  let u := UInt64.ofNat n
  ByteArray.mk #[
    UInt8.ofNat ((u >>> 56).toNat &&& 0xff),
    UInt8.ofNat ((u >>> 48).toNat &&& 0xff),
    UInt8.ofNat ((u >>> 40).toNat &&& 0xff),
    UInt8.ofNat ((u >>> 32).toNat &&& 0xff),
    UInt8.ofNat ((u >>> 24).toNat &&& 0xff),
    UInt8.ofNat ((u >>> 16).toNat &&& 0xff),
    UInt8.ofNat ((u >>> 8).toNat &&& 0xff),
    UInt8.ofNat (u.toNat &&& 0xff)
  ]

/-- Compute an RFC 6238 TOTP-SHA256 code of length `digits` (default `6`) for `secret` and
counter `timeStep` using RFC 4226 §5.3 dynamic truncation. -/
def totpSha256 (secret : ByteArray) (timeStep : Nat) (digits : Nat := 6) : String :=
  let hs := hmacSha256 secret (u64BeBytes timeStep)
  if h : hs.size ≥ 20 then
    let off := (hs[hs.size - 1] &&& 0x0f).toNat
    if h2 : off + 3 < hs.size then
      let b0 := (hs[off] &&& 0x7f).toNat
      let b1 := hs[off + 1].toNat
      let b2 := hs[off + 2].toNat
      let b3 := hs[off + 3].toNat
      let raw := (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
      let s := toString (raw % (10 ^ digits))
      String.ofList (List.replicate (digits - s.length) '0') ++ s
    else
      String.ofList (List.replicate digits '0')
  else
    String.ofList (List.replicate digits '0')

/-- Derive a 6-digit RFC 6238 TOTP-SHA256 code from UTF-8 `mfaSecret` and `timeStep`. -/
def deriveMfaCode (mfaSecret : String) (timeStep : Nat := 0) : String :=
  totpSha256 mfaSecret.toUTF8 timeStep 6

/-- Verify a submitted 6-digit TOTP code against `mfaSecret` at `timeStep` (checking both
`timeStep` and `timeStep - 1` without short-circuiting), returning the matched step for replay
tracking. -/
def verifyMfaCodeStep (mfaSecret code : String) (timeStep : Nat) : Option Nat :=
  let curr := constantTimeStrEq (deriveMfaCode mfaSecret timeStep) code
  let prev :=
    if timeStep > 0 then constantTimeStrEq (deriveMfaCode mfaSecret (timeStep - 1)) code
    else false
  if curr then some timeStep
  else if prev then some (timeStep - 1)
  else none

/-- Verify a submitted 6-digit TOTP code at `timeStep` (accepting `timeStep` and `timeStep - 1`
for minor clock skew) in constant time. -/
def verifyMfaCode (mfaSecret code : String) (timeStep : Nat) : Bool :=
  (verifyMfaCodeStep mfaSecret code timeStep).isSome

/-- Key-rotating HMAC-SHA256 sealer for password-manager session token claims. -/
def vaultSealer (keyRing : KeyRing) :
    Sealer (TokenClaims SessionState Nat Nat) KeyedToken Unit (SealError DecodeError) :=
  Sealer.hmacKeyRing keyRing (ByteCodec.binary (TokenClaims SessionState Nat Nat))

/-- `vaultSealer` is kernel-verified `Sealer.Lawful` via `ByteCodec.binary`. -/
instance vaultSealer_lawful (keyRing : KeyRing) : (vaultSealer keyRing).Lawful := by
  dsimp only [vaultSealer]
  infer_instance

end PasswordManager
