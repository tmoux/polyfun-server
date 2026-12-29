import PolyFunServer.Biscuit
import BiscuitDocs.Model

/-!
# Ed25519 key management and offline Biscuit attenuation

Provides:
* `PublicKeyRingResp` wire conversion and key-spec CLI parsing with strict 32-byte key-size and
  `UInt32` `rootKeyId` checks (reusing Ed25519 helpers from `PolyFunServer.Biscuit`).
* Shared `docShareBiscuitConfig`.
* Convenience `Except String`-returning wrappers around offline Biscuit attenuation, sealing, and
  inspection helpers requiring **only** `BiscuitPublicKeyRing` (never secret keys or network).
-/

namespace BiscuitDocs

open PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Biscuit
open _root_.Biscuit.Crypto _root_.Biscuit.Datalog.Parser

/-! ## Key-ring wire conversions and shared Biscuit configuration -/

/-- Checked conversion from `Nat` to `UInt32`. -/
def natToUInt32? (n : Nat) : Option UInt32 :=
  if n < UInt32.size then some (UInt32.ofNat n) else none

/-- Parse an optional `UInt32` key ID from text (empty or `"none"` maps to `none`). -/
def parseKeyIdOpt (s : String) : Except String (Option UInt32) := do
  if s.isEmpty || s == "none" then return none
  let some n := s.toNat? | throw s!"invalid keyId: {s}"
  let some id := natToUInt32? n | throw s!"keyId out of UInt32 range: {s}"
  return some id

/-- Split `"<keyId>:<b64url>"` (or bare `"<b64url>"`) into `(Option UInt32, String)`. -/
private def splitKeySpec (spec : String) (redact : Bool := false) :
    Except String (Option UInt32 × String) :=
  match spec.splitOn ":" with
  | [b64] => .ok (none, b64)
  | [idStr, b64] => do
    if idStr.isEmpty then
      throw "empty keyId before ':' (use '<id>:<b64url>', 'none:<b64url>', or '<b64url>')"
    match parseKeyIdOpt idStr with
    | .ok kid => return (kid, b64)
    | .error err =>
      throw (if redact then "invalid keyId in secret key spec (redacted)" else err)
  | _ =>
    if redact then .error "expected '<keyId>:<b64url>' or '<b64url>' (secret key redacted)"
    else .error s!"expected '<keyId>:<b64url>' or '<b64url>', got '{spec}'"

/-- Parse a public key spec (`"<keyId>:<b64url>"` or `"<b64url>"`). -/
def parsePublicKeySpec (spec : String) : Except String (Option UInt32 × PublicKey) := do
  let (kid, b64) ← splitKeySpec spec (redact := false)
  return (kid, ← decodePublicKeyB64 b64)

/-- Parse a secret key spec (`"<keyId>:<b64url>"` or `"<b64url>"`). -/
def parseSecretKeySpec (spec : String) : Except String (Option UInt32 × KeyPair) := do
  let (kid, b64) ← splitKeySpec spec (redact := true)
  return (kid, ← decodeSecretKeyB64 b64)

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
      | some n => match natToUInt32? n with
        | some id => pure (some id)
        | none => throw s!"keyId out of UInt32 range: {n}"
    return (kid, ← decodePublicKeyB64 e.publicKeyB64)
  let (actKid, actPk) ← parseEntry resp.active
  let retired ← resp.retired.mapM parseEntry
  let some kr := GenericKeyRing.ofEntries? actKid actPk retired
    | throw "duplicate rootKeyId in key ring"
  return kr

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
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) :=
  (·.mapError formatBiscuitErr) <$>
    attenuateBiscuit BiscuitExtern.suite pkRing cfg tok blockCode params

/-- Offline read-only attenuation: permits only safe read methods (`GET`, `HEAD`, `OPTIONS`). -/
def attenuateReadOnly (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) :=
  (·.mapError formatBiscuitErr) <$> PolyFunServer.Biscuit.attenuateReadOnly pkRing tok cfg

/-- Offline single-document attenuation: permits only `/docs/:id` for the specified `docId`. -/
def attenuateDocId (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken) (docId : Nat)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) :=
  let params : Params := { terms := #[("id", .string (toString docId))] }
  let code := "check if route_template(\"/docs/:id\"); check if resource_id({id});"
  attenuateDatalog pkRing tok code params cfg

/-- Offline time-bounded attenuation: rejects requests once `current_time > deadlineSec`. -/
def attenuateExpiresAt (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken) (deadlineSec : Nat)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) :=
  (·.mapError formatBiscuitErr) <$>
    PolyFunServer.Biscuit.attenuateExpiresAt pkRing tok deadlineSec cfg

/-- Seal an unsealed `BiscuitToken` offline so no further attenuation blocks can be appended. -/
def sealBiscuitToken (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (cfg : BiscuitConfig := docShareBiscuitConfig) : IO (Except String BiscuitToken) :=
  (·.mapError formatBiscuitErr) <$> sealBiscuit BiscuitExtern.suite pkRing cfg tok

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
