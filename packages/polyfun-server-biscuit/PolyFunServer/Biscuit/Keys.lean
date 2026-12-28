import PolyFunServer.Biscuit.Sealer

/-!
# Ed25519 key management, time facts, and offline Biscuit attenuation helpers

Reusable helpers for generating/encoding/decoding Ed25519 keys, injecting integer or date time
facts, and attenuating Biscuit tokens offline using only a `BiscuitPublicKeyRing`.
-/

namespace PolyFunServer.Biscuit

open PolyFunServer.Schema _root_.Biscuit.Crypto _root_.Biscuit.Datalog.Parser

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

private def natToInt64? (n : Nat) : Option Int64 :=
  if n ≤ Int64.maxValue.toNatClampNeg then some (Int64.ofNat n) else none

/-- Structured `current_time(<unix_seconds>)` integer fact (clamped to `Int64.maxValue`
fail-closed on overflow). -/
def currentTimeFact (nowSec : Nat) : DatalogFact :=
  { predicate := "current_time", args := [.int ((natToInt64? nowSec).getD Int64.maxValue)] }

/-- Structured `time(<date>)` Datalog fact using native `DatalogValue.date`. -/
def timeDateFact (nowSec : UInt64) : DatalogFact :=
  { predicate := "time", args := [.date nowSec] }

/-- Offline read-only attenuation: permits only safe read methods (`GET`, `HEAD`, `OPTIONS`). -/
def attenuateReadOnly (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (cfg : BiscuitConfig := {}) : IO (Except (BiscuitError Unit) BiscuitToken) :=
  attenuateBiscuit BiscuitExtern.suite pkRing cfg tok "check if operation(\"read\");" {}

/-- Offline integer time-bounded attenuation (`current_time($t), $t <= deadlineSec`). -/
def attenuateExpiresAt (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken) (deadlineSec : Nat)
    (cfg : BiscuitConfig := {}) : IO (Except (BiscuitError Unit) BiscuitToken) := do
  let some deadline64 := natToInt64? deadlineSec
    | return .error (.biscuit (.parse
        { offset := 0, message := s!"deadline exceeds signed Int64 range: {deadlineSec}" }))
  let params : Params := { terms := #[("deadline", .integer deadline64)] }
  attenuateBiscuit BiscuitExtern.suite pkRing cfg tok
    "check if current_time($t), $t <= {deadline};" params

/-- Offline native date time-bounded attenuation (`time($t), $t <= deadlineSec`). -/
def attenuateDateExpiresAt (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (deadlineSec : UInt64) (cfg : BiscuitConfig := {}) :
    IO (Except (BiscuitError Unit) BiscuitToken) :=
  let params : Params := { terms := #[("deadline", .date deadlineSec)] }
  attenuateBiscuit BiscuitExtern.suite pkRing cfg tok "check if time($t), $t <= {deadline};" params

end PolyFunServer.Biscuit
