import PolyFunServer.Seal
import PolyFunServer.Biscuit
import BiscuitDocs.Model

/-!
# Password hashing, Ed25519 key management, and offline Biscuit attenuation

Provides:
* Salted iterated HMAC-SHA256 password hashing (reusing `PolyFunServer.Seal`).
* `PublicKeyRingResp` wire conversion and key-spec CLI parsing with strict 32-byte key-size and
  `UInt32` `rootKeyId` checks (reusing Ed25519 helpers from `PolyFunServer.Biscuit`).
* Shared `docShareBiscuitConfig`.
* Convenience `Except String`-returning wrappers around offline Biscuit attenuation, sealing, and
  inspection helpers requiring **only** `BiscuitPublicKeyRing` (never secret keys or network).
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

/-! ## Key-ring wire conversions and shared Biscuit configuration -/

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

/-- Split `"<keyId>:<b64url>"` (or bare `"<b64url>"`) into `(Option UInt32, String)`. -/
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
    if redact then .error "expected '<keyId>:<b64url>' or '<b64url>' (secret key redacted)"
    else .error s!"expected '<keyId>:<b64url>' or '<b64url>', got '{spec}'"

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
  { active := ⟨kr.activeKid.map (·.toNat), encodePublicKeyB64 kr.activeKey⟩
    retired := kr.retiredKeys.map fun (kid, pk) ↦
      ⟨kid.map (·.toNat), encodePublicKeyB64 pk⟩ }

/-- Ensure all `Option UInt32` key IDs across active and retired entries are pairwise distinct. -/
def checkDistinctKeyIds (activeId : Option UInt32) (retiredIds : List (Option UInt32)) :
    Except String Unit :=
  if PolyFunServer.Seal.GenericKeyRing.listNodupB (activeId :: retiredIds) then .ok ()
  else .error "duplicate rootKeyId in key ring"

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
  match BiscuitPublicKeyRing.ofEntries? actKid actPk retired with
  | some kr => pure kr
  | none => throw "duplicate rootKeyId in key ring"

/-- Default Biscuit configuration for BiscuitDocs: tags every minted authority block with
`app("docshare");` and requires `app("docshare")` in the authorizer. -/
def docShareBiscuitConfig : BiscuitConfig :=
  { claimsPredicate := "polyfun_claims"
    extraAuthorityCode := "app(\"docshare\");"
    authorizerCode := "allow if app(\"docshare\");" }

/-! ## Offline client-side Biscuit attenuation & inspection -/

private def formatBiscuitErr {E : Type} [Repr E] (err : BiscuitError E) : String :=
  reprStr err

/-- Attenuate a token offline with arbitrary Datalog check code using only `pkRing`. -/
def attenuateDatalog (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (blockCode : String) (params : Params := {})
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) := do
  match ← attenuateBiscuit BiscuitExtern.suite pkRing cfg tok blockCode params with
  | .ok tok' => pure (.ok tok')
  | .error err => pure (.error (formatBiscuitErr err))

/-- Offline read-only attenuation: permits only safe read methods (`GET`, `HEAD`, `OPTIONS`). -/
def attenuateReadOnly (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) := do
  match ← PolyFunServer.Biscuit.attenuateReadOnly pkRing tok cfg with
  | .ok tok' => pure (.ok tok')
  | .error err => pure (.error (formatBiscuitErr err))

/-- Offline single-document attenuation: permits only `/docs/:id` for the specified `docId`. -/
def attenuateDocId (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken) (docId : Nat)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) :=
  let params : Params := { terms := #[("id", .string (toString docId))] }
  let code := "check if route_template(\"/docs/:id\"); check if resource_id({id});"
  attenuateDatalog pkRing tok code params cfg

/-- Offline time-bounded attenuation: rejects requests once `current_time > deadlineSec`. -/
def attenuateExpiresAt (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken) (deadlineSec : Nat)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) := do
  match ← PolyFunServer.Biscuit.attenuateExpiresAt pkRing tok deadlineSec cfg with
  | .ok tok' => pure (.ok tok')
  | .error err => pure (.error (formatBiscuitErr err))

/-- Seal an unsealed `BiscuitToken` offline so no further attenuation blocks can be appended. -/
def sealBiscuitToken (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) := do
  match ← sealBiscuit BiscuitExtern.suite pkRing cfg tok with
  | .ok sealed => pure (.ok sealed)
  | .error err => pure (.error (formatBiscuitErr err))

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

/-- Verify and inspect a `BiscuitToken` offline using only `BiscuitPublicKeyRing`. -/
def inspectBiscuitToken (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : Except String TokenInspection := do
  let codec := ByteCodec.binaryBounded (TokenClaims DocSessionState Nat Nat) cfg.binaryLimits
  match inspectBiscuit BiscuitExtern.suite pkRing cfg codec tok with
  | .error err => throw (formatBiscuitErr err)
  | .ok info =>
    pure { rootKeyId := info.rootKeyId.map (·.toNat)
           blockCount := info.blockCount
           isSealed := info.isSealed
           claims := info.claims }

end BiscuitDocs
