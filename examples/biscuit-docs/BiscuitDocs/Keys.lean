import PolyFunServer.Seal
import PolyFunServer.Biscuit
import BiscuitDocs.Model

/-!
# Password hashing, Ed25519 key management, and offline Biscuit attenuation

Provides:
* Salted iterated HMAC-SHA256 password hashing (reusing `PolyFunServer.Seal`).
* Ed25519 `KeyPair` / `PublicKey` generation, base64url parsing, and `PublicKeyRingResp`
  conversion with strict 32-byte key-size and `UInt32` `rootKeyId` checks.
* Shared `docShareBiscuitConfig` and structured `currentTimeFact`.
* Pure **offline** client-side Biscuit attenuation and inspection helpers requiring **only**
  `BiscuitPublicKeyRing` (never the root secret key and never making network calls).
-/

namespace BiscuitDocs

open PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Biscuit
open _root_.Biscuit.Crypto _root_.Biscuit.Datalog.Parser

/-! ## Salted password hashing -/

/-- Fixed salt used for dummy hashing on unknown usernames to reduce timing differences. -/
def dummyPasswordSalt : String := "polyfun-biscuit-docs-dummy-salt-v1"

/-- Fixed 43-character dummy base64url digest matching SHA-256 output length. -/
def dummyPasswordHash : String := String.ofList (List.replicate 43 'A')

/-- Constant-time UTF-8 string comparison via `PolyFunServer.Seal.constantTimeEq`. -/
def constantTimeStrEq (a b : String) : Bool :=
  constantTimeEq a.toUTF8 b.toUTF8

/-- Generate a random 16-byte base64url salt using OS randomness. -/
def generateSalt : IO String := do
  let bytes ← IO.getRandomBytes 16
  pure (base64UrlEncode bytes)

/-- Salted iterated HMAC-SHA256 password KDF (`rounds := 1000` for demo responsiveness;
production deployments should use Argon2id or scrypt). -/
def derivePasswordHash (salt password : String) (rounds : Nat := 1000) : String := Id.run do
  let key := hmacBlockKey ("biscuit-docs-pwd-v1:" ++ password).toUTF8
  let mut acc := hmacSha256 key (salt.toUTF8 ++ ByteArray.mk #[0, 0, 0, 1])
  for _ in [:rounds] do
    acc := hmacSha256 key acc
  return base64UrlEncode acc

/-- Verify `password` against stored `salt` and `expectedHash` in constant time. -/
def verifyPasswordHash (salt password expectedHash : String) (rounds : Nat := 1000) : Bool :=
  constantTimeStrEq (derivePasswordHash salt password rounds) expectedHash

/-! ## Ed25519 key-pair and key-ring helpers -/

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

/-- Checked conversion from `Nat` to `UInt32`. -/
def natToUInt32? (n : Nat) : Option UInt32 :=
  if n < UInt32.size then some (UInt32.ofNat n) else none

/-- Parse an optional `UInt32` key ID from text (empty or `"none"` maps to `none`). -/
def parseKeyIdOpt (s : String) : Except String (Option UInt32) :=
  if s.isEmpty || s == "none" then
    .ok none
  else
    match s.toNat? with
    | some n =>
      match natToUInt32? n with
      | some id => .ok (some id)
      | none => .error s!"keyId out of UInt32 range: {s}"
    | none => .error s!"invalid keyId: {s}"

/-- Split `"<keyId>:<b64url>"` (or bare `"<b64url>"`) into `(Option UInt32, String)`.
Rejects empty key IDs when a colon is present, and redacts the input string on error when
`redact` is `true` so secret keys are never echoed in diagnostics. -/
private def splitKeySpec (spec : String) (redact : Bool := false) :
    Except String (Option UInt32 × String) :=
  match spec.splitOn ":" with
  | [b64] => .ok (none, b64)
  | [idStr, b64] =>
    if idStr.isEmpty then
      .error "empty keyId before ':' (use '<id>:<b64url>', 'none:<b64url>', or '<b64url>')"
    else
      match parseKeyIdOpt idStr with
      | .ok kid => .ok (kid, b64)
      | .error err => .error err
  | _ =>
    if redact then
      .error "expected '<keyId>:<b64url>' or '<b64url>' (secret key redacted)"
    else
      .error s!"expected '<keyId>:<b64url>' or '<b64url>', got '{spec}'"

/-- Parse a public key spec (`"<keyId>:<b64url>"` or `"<b64url>"`). -/
def parsePublicKeySpec (spec : String) : Except String (Option UInt32 × PublicKey) := do
  let (kid, b64) ← splitKeySpec spec (redact := false)
  let pk ← decodePublicKeyB64 b64
  pure (kid, pk)

/-- Parse a secret key spec (`"<keyId>:<b64url>"` or `"<b64url>"`). -/
def parseSecretKeySpec (spec : String) : Except String (Option UInt32 × KeyPair) := do
  let (kid, b64) ← splitKeySpec spec (redact := true)
  let kp ← decodeSecretKeyB64 b64
  pure (kid, kp)

/-- Format a `(Option UInt32, PublicKey)` pair as `"<keyId>:<b64url>"` or `"<b64url>"`. -/
def formatPublicKeySpec (kid : Option UInt32) (pk : PublicKey) : String :=
  match kid with
  | some id => s!"{id}:{encodePublicKeyB64 pk}"
  | none => encodePublicKeyB64 pk

/-- Convert a `BiscuitPublicKeyRing` into its wire `PublicKeyRingResp` representation. -/
def toPublicKeyRingResp (kr : BiscuitPublicKeyRing) : PublicKeyRingResp :=
  { active := ⟨kr.activeKeyId.map (·.toNat), encodePublicKeyB64 kr.activePublicKey⟩
    retired := kr.retiredPublicKeys.map fun (kid, pk) ↦
      ⟨kid.map (·.toNat), encodePublicKeyB64 pk⟩ }

/-- Ensure all `Option UInt32` key IDs across active and retired entries are pairwise distinct. -/
def checkDistinctKeyIds (activeId : Option UInt32) (retiredIds : List (Option UInt32)) :
    Except String Unit := do
  let mut seen : List (Option UInt32) := [activeId]
  for kid in retiredIds do
    if seen.contains kid then
      throw s!"duplicate rootKeyId in key ring: {reprStr kid}"
    seen := kid :: seen

/-- Convert a wire `PublicKeyRingResp` back into a `BiscuitPublicKeyRing`, validating every
key length, `UInt32` key ID bound, and pairwise distinctness of key IDs. -/
def ofPublicKeyRingResp (resp : PublicKeyRingResp) : Except String BiscuitPublicKeyRing := do
  let parseEntry (e : PublicKeyEntry) : Except String (Option UInt32 × PublicKey) := do
    let kid ← match e.keyId with
      | none => pure none
      | some n =>
        match natToUInt32? n with
        | some id => pure (some id)
        | none => throw s!"keyId out of UInt32 range: {n}"
    let pk ← decodePublicKeyB64 e.publicKeyB64
    pure (kid, pk)
  let (actKid, actPk) ← parseEntry resp.active
  let retired ← resp.retired.mapM parseEntry
  checkDistinctKeyIds actKid (retired.map Prod.fst)
  pure ⟨actKid, actPk, retired⟩

/-! ## Shared Biscuit configuration and time fact -/

/-- Default Biscuit configuration for BiscuitDocs: tags every minted authority block with
`app("docshare");` and requires `app("docshare")` in the authorizer so tokens minted for
other services under a shared root key are rejected. -/
def docShareBiscuitConfig : BiscuitConfig :=
  { claimsPredicate := "polyfun_claims"
    extraAuthorityCode := "app(\"docshare\");"
    authorizerCode := "allow if app(\"docshare\");" }

/-- Structured `current_time(<unix_seconds>)` Datalog fact injected into the authorizer.
Clamps out-of-range timestamps to `Int64.maxValue` (fail-closed for deadline checks). -/
def currentTimeFact (nowSec : Nat) : DatalogFact :=
  { predicate := "current_time", args := [.int ((natToInt64? nowSec).getD Int64.maxValue)] }

/-! ## Offline client-side Biscuit attenuation & inspection -/

/-- Helper converting `BiscuitError Unit` to a readable string error. -/
private def formatBiscuitErr {E : Type} [Repr E] (err : BiscuitError E) : String :=
  match err with
  | .unknownRootKey kid => s!"unknown rootKeyId: {reprStr kid}"
  | .biscuit _ => "Biscuit cryptographic or Datalog verification failed"
  | .missingClaims => "missing or malformed authority claims fact"
  | .badPayload e => s!"claims payload decode failed: {reprStr e}"

/-- Attenuate a token offline with arbitrary Datalog check code using only `pkRing`. -/
def attenuateDatalog (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (blockCode : String) (params : Params := {})
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) := do
  match ← attenuateBiscuit BiscuitExtern.suite pkRing cfg tok blockCode params with
  | .ok tok' => pure (.ok tok')
  | .error err => pure (.error (formatBiscuitErr err))

/-- Offline read-only attenuation: permits only safe read methods (`GET`, `HEAD`, `OPTIONS`). -/
def attenuateReadOnly (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) :=
  attenuateDatalog pkRing tok "check if operation(\"read\");" {} cfg

/-- Offline single-document attenuation: permits only `/docs/:id` for the specified `docId`. -/
def attenuateDocId (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken) (docId : Nat)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) :=
  let params : Params := { terms := #[("id", .string (toString docId))] }
  let code := "check if route_template(\"/docs/:id\"); check if resource_id({id});"
  attenuateDatalog pkRing tok code params cfg

/-- Offline time-bounded attenuation: rejects requests once `current_time > deadlineSec`.
Rejects deadlines exceeding `Int64.maxValue` to avoid signed wrap-around. -/
def attenuateExpiresAt (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken) (deadlineSec : Nat)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) := do
  let some deadline64 := natToInt64? deadlineSec
    | return .error s!"deadline exceeds signed Int64 range: {deadlineSec}"
  let params : Params := { terms := #[("deadline", .integer deadline64)] }
  attenuateDatalog pkRing tok "check if current_time($t), $t <= {deadline};" params cfg

/-- Seal an unsealed `BiscuitToken` offline so no further attenuation blocks can be appended. -/
def sealBiscuitToken (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) := do
  let raw ← match _root_.Biscuit.Format.Protobuf.decodeRawToken tok.bytes cfg.decodeLimits with
    | .ok r => pure r
    | .error _ => return .error "failed to decode Biscuit token"
  let some rootPk := pkRing.lookupPublicKey raw.rootKeyId
    | return .error s!"unknown rootKeyId: {reprStr raw.rootKeyId}"
  let parsed ← match _root_.Biscuit.parseToken
      BiscuitExtern.suite rootPk tok.bytes false cfg.decodeLimits with
    | .ok t => pure t
    | .error _ => return .error "cannot seal invalid or already-sealed Biscuit token"
  match ← _root_.Biscuit.sealToken BiscuitExtern.suite parsed with
  | .ok sealed => pure (.ok ⟨sealed.toBytes⟩)
  | .error _ => pure (.error "failed to seal Biscuit token")

/-- Summary returned by offline `inspectBiscuitToken`. -/
structure TokenInspection where
  /-- Root key identifier stored in the token header. -/
  rootKeyId : Option Nat
  /-- Total number of blocks (1 authority block + attenuation blocks). -/
  blockCount : Nat
  /-- Whether the token is cryptographically sealed against further attenuation. -/
  isSealed : Bool
  /-- Verified session claims extracted strictly from authority block 0. -/
  claims : TokenClaims DocSessionState Nat Nat

/-- Verify and inspect a `BiscuitToken` offline using only `BiscuitPublicKeyRing`
(does not run request-specific Datalog checks). -/
def inspectBiscuitToken (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : Except String TokenInspection := do
  let raw ← match _root_.Biscuit.Format.Protobuf.decodeRawToken tok.bytes cfg.decodeLimits with
    | .ok r => pure r
    | .error _ => throw "failed to decode Biscuit token"
  let some rootPk := pkRing.lookupPublicKey raw.rootKeyId
    | throw s!"unknown rootKeyId: {reprStr raw.rootKeyId}"
  let parsed ← match _root_.Biscuit.parseToken
      BiscuitExtern.suite rootPk tok.bytes cfg.allowSealed cfg.decodeLimits with
    | .ok t => pure t
    | .error _ => throw "invalid Biscuit signature chain"
  let claimsBytes ← match extractAuthorityClaims (E := DecodeError) parsed cfg.claimsPredicate with
    | .ok bs => pure bs
    | .error err => throw (formatBiscuitErr err)
  let codec := ByteCodec.binaryBounded (TokenClaims DocSessionState Nat Nat) cfg.binaryLimits
  let claims ← match codec.decode claimsBytes with
    | .ok c => pure c
    | .error err => throw s!"claims decode failed: {reprStr err}"
  let isSealed := match raw.proof with | .finalSignature _ => true | .nextSecret _ => false
  pure {
    rootKeyId := raw.rootKeyId.map (·.toNat)
    blockCount := parsed.blocks.size
    isSealed := isSealed
    claims := claims
  }

end BiscuitDocs
