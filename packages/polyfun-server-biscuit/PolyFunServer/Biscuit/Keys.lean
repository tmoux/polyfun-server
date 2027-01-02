import PolyFunServer.Biscuit.Token

/-!
# Ed25519 key management helpers (`PolyFunServer.Biscuit.Keys`)

Reusable helpers for generating, encoding, and decoding Ed25519 root keys.
-/

namespace PolyFunServer.Biscuit

open PolyFunServer.Schema _root_.Biscuit.Crypto

/-- Generate a fresh Ed25519 root key pair using `libsodium` via `BiscuitExtern.suite`. -/
def genEd25519KeyPair : IO KeyPair := do
  match ← BiscuitExtern.suite.keygen .ed25519 with
  | .ok kp => pure kp
  | .error e => throw (IO.userError s!"Ed25519 keygen failed: {reprStr e}")

/-- Construct an Ed25519 `KeyPair` from a raw 32-byte secret key. -/
def keyPairFromSecretBytes (skBytes : ByteArray) : Except String KeyPair := do
  if skBytes.size != Algorithm.ed25519.secretKeySize then
    throw s!"expected 32-byte Ed25519 secret key, got {skBytes.size} bytes"
  let sk : SecretKey := { algorithm := .ed25519, bytes := skBytes }
  match BiscuitExtern.suite.publicFromSk sk with
  | .ok pk => pure ⟨pk, sk⟩
  | .error e => throw s!"invalid Ed25519 secret key: {reprStr e}"

/-- Encode an Ed25519 public key as base64url. -/
def encodePublicKeyB64 (pk : PublicKey) : String :=
  base64UrlEncode pk.bytes

/-- Encode an Ed25519 secret key as base64url. -/
def encodeSecretKeyB64 (sk : SecretKey) : String :=
  base64UrlEncode sk.bytes

/-- Decode and validate a base64url-encoded 32-byte Ed25519 public key. -/
def decodePublicKeyB64 (s : String) : Except String PublicKey := do
  let bytes ← match base64UrlDecode s with
    | .ok bs => pure bs
    | .error err => throw s!"invalid base64url public key: {reprStr err}"
  if bytes.size != Algorithm.ed25519.publicKeySize then
    throw s!"expected 32-byte Ed25519 public key, got {bytes.size} bytes"
  pure { algorithm := .ed25519, bytes := bytes }

/-- Decode a base64url-encoded 32-byte Ed25519 secret key into a `KeyPair`. -/
def decodeSecretKeyB64 (s : String) : Except String KeyPair := do
  match base64UrlDecode s with
  | .error err => throw s!"invalid base64url secret key: {reprStr err}"
  | .ok bs => keyPairFromSecretBytes bs

end PolyFunServer.Biscuit
