import Biscuit
import BiscuitExtern
import PolyFunServer.Seal
import PolyFunServer.Auth.Effects

/-!
# Biscuit token backend, AST minting, and generic key-ring rotation

Integrates `biscuit-lean` as a pluggable asymmetric, offline-attenuatable token backend without
depending on HTTP or API packages:

* `BiscuitToken` with kernel-verified base64url text codec (`ofText_toText`) and
  `TokenTextCodec.biscuitToken`.
* `BiscuitPublicKeyRing` / `BiscuitKeyRing` specializing `PolyFunServer.Seal.GenericKeyRing`
  via `HasVerifyKey KeyPair PublicKey`.
* Structured `DatalogValue` (including `.date`) and `DatalogFact` injection without text parsing.
* AST-based authority block 0 construction in `mintBiscuit`, rejecting Datalog keywords and
  fact- or rule-head spoofing of `claimsPredicate`.
* Proof-carrying `VerifiedBiscuit`, `BiscuitSessionToken` for single-pass policy+claims handoff,
  `verifyBiscuitToVerifiedIO` / `verifyBiscuitIO` enforcing `runLimits.maxTimeMs` via
  `Authorizer.authorizeIO`, `sealBiscuit`, and `inspectBiscuit`.

Note: `biscuit-lean` does not use Lean 4 `module` headers, so this package is non-`module`.
-/

universe u

namespace PolyFunServer.Biscuit

open PFunctor PolyFunServer.Seal PolyFunServer.Auth
open _root_.Biscuit.Crypto _root_.Biscuit.Datalog _root_.Biscuit.Datalog.Parser
open _root_.Biscuit.Format _root_.Biscuit.Format.Protobuf

export PolyFunServer.Seal (TokenTextCodec)

/-- Serialized Biscuit wire token. -/
structure BiscuitToken where
  /-- Raw Protobuf-encoded Biscuit bytes. -/
  bytes : ByteArray
  deriving DecidableEq, Inhabited

namespace BiscuitToken

/-- Base64url text encoding suitable for HTTP `Authorization: Bearer` headers. -/
def toText (t : BiscuitToken) : String :=
  PolyFunServer.Schema.base64UrlEncode t.bytes

/-- Parse a base64url-encoded `BiscuitToken`. -/
def ofText (s : String) : Except PolyFunServer.Schema.DecodeError BiscuitToken :=
  BiscuitToken.mk <$> PolyFunServer.Schema.base64UrlDecode s

/-- Kernel-verified round-trip soundness for `BiscuitToken.ofText ∘ BiscuitToken.toText`. -/
@[simp] theorem ofText_toText (t : BiscuitToken) :
    ofText t.toText = .ok t := by
  simp [ofText, toText, PolyFunServer.Schema.base64UrlDecode_base64UrlEncode,
    Functor.map, Except.map]

end BiscuitToken

/-- Canonical HTTP header text codec for `BiscuitToken`.
Callers referencing `TokenTextCodec.biscuitToken` without qualifying
`PolyFunServer.Seal.TokenTextCodec.biscuitToken` must `open PolyFunServer.Seal`. -/
def _root_.PolyFunServer.Seal.TokenTextCodec.biscuitToken : TokenTextCodec BiscuitToken where
  toText := BiscuitToken.toText
  ofText s := (BiscuitToken.ofText s).mapError reprStr

instance : _root_.PolyFunServer.Seal.TokenTextCodec.biscuitToken.Lawful where
  ofText_toText t := by
    simp [_root_.PolyFunServer.Seal.TokenTextCodec.biscuitToken,
      BiscuitToken.ofText_toText, Except.mapError]

/-- Bounded HTTP header text codec for `BiscuitToken`, rejecting oversized text before
base64url decoding. -/
def _root_.PolyFunServer.Seal.TokenTextCodec.biscuitTokenBounded (maxTextBytes : Nat) :
    TokenTextCodec BiscuitToken where
  toText := BiscuitToken.toText
  ofText s :=
    if s.utf8ByteSize > maxTextBytes then
      .error s!"Biscuit token exceeds maximum encoded length ({maxTextBytes} bytes)"
    else
      (BiscuitToken.ofText s).mapError reprStr

instance : HasVerifyKey KeyPair PublicKey where
  verifyKey := KeyPair.publicKey

/-- Public-key-only verification ring for Biscuit tokens. -/
abbrev BiscuitPublicKeyRing : Type := GenericKeyRing (Option UInt32) PublicKey PublicKey

namespace BiscuitPublicKeyRing

/-- Construct a single-key public verification ring with no retired keys. -/
abbrev single (pk : PublicKey) (keyId : Option UInt32 := none) : BiscuitPublicKeyRing :=
  GenericKeyRing.single keyId pk

/-- Look up the verifying public key for `keyId`. -/
abbrev lookupPublicKey (kr : BiscuitPublicKeyRing) (keyId : Option UInt32) : Option PublicKey :=
  GenericKeyRing.lookup kr keyId

/-- Check whether `keyId` is present in the ring. -/
abbrev containsKeyId (kr : BiscuitPublicKeyRing) (keyId : Option UInt32) : Bool :=
  GenericKeyRing.containsKid kr keyId

/-- Remove a retired key identifier from `retiredKeys`. -/
abbrev prune (kr : BiscuitPublicKeyRing) (keyId : Option UInt32) : BiscuitPublicKeyRing :=
  GenericKeyRing.prune kr keyId

/-- Construct a public verification ring rejecting duplicate `rootKeyId` values. -/
abbrev ofEntries? (activeKeyId : Option UInt32) (activePublicKey : PublicKey)
    (retiredPublicKeys : List (Option UInt32 × PublicKey) := []) : Option BiscuitPublicKeyRing :=
  GenericKeyRing.ofEntries? activeKeyId activePublicKey retiredPublicKeys

/-- Looking up `activeKid` returns `some kr.activeKey`. -/
theorem lookupPublicKey_active (kr : BiscuitPublicKeyRing) :
    kr.lookupPublicKey kr.activeKid = some kr.activeKey :=
  GenericKeyRing.lookup_active kr

end BiscuitPublicKeyRing

/-- Asymmetric root key ring supporting zero-downtime key rotation via Biscuit `rootKeyId`. -/
abbrev BiscuitKeyRing : Type := GenericKeyRing (Option UInt32) KeyPair PublicKey

namespace BiscuitKeyRing

/-- Project to the least-privilege public-key-only verification ring. -/
abbrev toPublicKeyRing (kr : BiscuitKeyRing) : BiscuitPublicKeyRing :=
  GenericKeyRing.toVerifyRing kr

/-- Construct a single-key Biscuit key ring with no retired keys. -/
abbrev single (kp : KeyPair) (keyId : Option UInt32 := none) : BiscuitKeyRing :=
  GenericKeyRing.single keyId kp

/-- Look up the verifying public key for `keyId`. -/
abbrev lookupPublicKey (kr : BiscuitKeyRing) (keyId : Option UInt32) : Option PublicKey :=
  GenericKeyRing.lookup kr keyId

/-- Check whether `keyId` is present in the ring. -/
abbrev containsKeyId (kr : BiscuitKeyRing) (keyId : Option UInt32) : Bool :=
  GenericKeyRing.containsKid kr keyId

/-- Rotate to a new active `(newKeyId, newKeyPair)`, demoting the old public key to retired. -/
abbrev rotate (kr : BiscuitKeyRing) (newKeyId : Option UInt32) (newKeyPair : KeyPair) :
    BiscuitKeyRing :=
  GenericKeyRing.rotate kr newKeyId newKeyPair

/-- Rotate to a new active `(newKeyId, newKeyPair)`, returning `none` if `newKeyId` exists. -/
abbrev rotate? (kr : BiscuitKeyRing) (newKeyId : Option UInt32) (newKeyPair : KeyPair) :
    Option BiscuitKeyRing :=
  GenericKeyRing.rotate? kr newKeyId newKeyPair

/-- Remove a retired key identifier from `retiredKeys`. -/
abbrev prune (kr : BiscuitKeyRing) (keyId : Option UInt32) : BiscuitKeyRing :=
  GenericKeyRing.prune kr keyId

/-- Construct a signing key ring rejecting duplicate `rootKeyId` values. -/
abbrev ofEntries? (activeKeyId : Option UInt32) (activeKeyPair : KeyPair)
    (retiredPublicKeys : List (Option UInt32 × PublicKey) := []) : Option BiscuitKeyRing :=
  GenericKeyRing.ofEntries? activeKeyId activeKeyPair retiredPublicKeys

/-- Looking up `activeKid` returns the active public key. -/
theorem lookupPublicKey_active (kr : BiscuitKeyRing) :
    kr.lookupPublicKey kr.activeKid = some kr.activeKey.publicKey :=
  GenericKeyRing.lookup_active kr

/-- Looking up `newKeyId` immediately after rotation returns `newKeyPair.publicKey`. -/
theorem lookupPublicKey_rotate_active (kr : BiscuitKeyRing)
    (newKeyId : Option UInt32) (newKeyPair : KeyPair) :
    (kr.rotate newKeyId newKeyPair).lookupPublicKey newKeyId = some newKeyPair.publicKey :=
  GenericKeyRing.lookup_rotate_active kr newKeyId newKeyPair

/-- Rotating to a distinct `newKeyId` preserves lookup of any `oldKeyId ≠ newKeyId`. -/
theorem lookupPublicKey_rotate_old (kr : BiscuitKeyRing) {newKeyId oldKeyId : Option UInt32}
    (newKeyPair : KeyPair) (hne : oldKeyId ≠ newKeyId) :
    (kr.rotate newKeyId newKeyPair).lookupPublicKey oldKeyId = kr.lookupPublicKey oldKeyId :=
  GenericKeyRing.lookup_rotate_old kr newKeyPair hne

end BiscuitKeyRing

instance : Coe BiscuitKeyRing BiscuitPublicKeyRing := ⟨GenericKeyRing.toVerifyRing⟩

/-- Typed ground Datalog value injected into a Biscuit `Authorizer` without string parsing. -/
inductive DatalogValue where
  /-- UTF-8 string value (interned into `Authorizer.symbols`). -/
  | str (val : String)
  /-- Signed 64-bit integer value. -/
  | int (val : Int64)
  /-- Boolean value. -/
  | bool (val : Bool)
  /-- Raw byte array value. -/
  | bytes (val : ByteArray)
  /-- Unix timestamp in seconds (`Term.date`). -/
  | date (unixSeconds : UInt64)
  deriving DecidableEq

/-- A ground Datalog fact `(predicate, args)` constructed structurally. -/
structure DatalogFact where
  /-- Predicate name (e.g. `"http_method"`, `"operation"`, `"time"`). -/
  predicate : String
  /-- Ordered ground term arguments. -/
  args : List DatalogValue
  deriving DecidableEq

private def internDatalogValue (st : SymbolTable) : DatalogValue → SymbolTable × Term
  | .str s => let (st', idx) := st.intern s; (st', .string idx)
  | .int n => (st, .integer n)
  | .bool b => (st, .bool b)
  | .bytes bs => (st, .bytes bs)
  | .date ts => (st, .date ts)

/-- Add a single structured `DatalogFact` directly to `auth` without Datalog text parsing,
invalidating any cached `world` state. -/
def addDatalogFact (auth : _root_.Biscuit.Authorizer) (fact : DatalogFact) :
    _root_.Biscuit.Authorizer :=
  let (st1, predIdx) := auth.symbols.intern fact.predicate
  let (st2, revTerms) :=
    fact.args.foldl (init := (st1, ([] : List Term))) fun (st, acc) v ↦
      let (st', term) := internDatalogValue st v
      (st', term :: acc)
  let built : Fact := { predicate := { name := predIdx, terms := revTerms.reverse.toArray } }
  { auth with
    symbols := st2
    facts := auth.facts.push built
    world := {}
    worldConverged := false }

/-- Add a list of structured `DatalogFact`s directly to `auth` in order. -/
def addDatalogFacts (auth : _root_.Biscuit.Authorizer) (facts : List DatalogFact) :
    _root_.Biscuit.Authorizer :=
  facts.foldl addDatalogFact auth

/-- Default Protobuf decoding limit for HTTP Bearer Biscuit tokens (64 KiB). -/
def defaultBiscuitMaxMessageSize : Nat := 64 * 1024

/-- Configuration controlling claim embedding, Datalog authorization, and decoding limits.
`verifyBiscuitIO` / `verifyBiscuitWithFactsIO` enforce wall-clock `runLimits.maxTimeMs` via
`Authorizer.authorizeIO`; pure `verifyBiscuit` enforces only `maxFacts`, `maxIterations`, and
`maxSteps`. -/
structure BiscuitConfig where
  /-- Authority-block fact storing serialized claims bytes (`[A-Za-z_][A-Za-z0-9_]*`,
  excluding Datalog keywords). -/
  claimsPredicate : String := "polyfun_claims"
  /-- Optional extra Datalog declarations added to authority block 0 (parsed with empty `Params`
  and forbidden from declaring facts or rule heads named `claimsPredicate`). -/
  extraAuthorityCode : String := ""
  /-- Datalog authorizer policy evaluated on every verification. -/
  authorizerCode : String := "allow if true;"
  /-- Parameters substituted into `authorizerCode`. -/
  authorizerParams : Params := {}
  /-- Whether sealed tokens are accepted during verification. -/
  allowSealed : Bool := true
  /-- Protobuf decoding limits enforced before signature verification (defaults to 64 KiB). -/
  decodeLimits : DecodeLimits := { maxMessageSize := defaultBiscuitMaxMessageSize }
  /-- Binary schema decoding limits enforced on extracted claims bytes. -/
  binaryLimits : PolyFunServer.Schema.BinaryLimits := {}
  /-- Datalog execution resource limits enforced during authorization. -/
  runLimits : RunLimits := RunLimits.specDefault
  /-- Signature framing version for newly minted blocks. -/
  sigVersion : UInt32 := 1

/-- Errors returned during Biscuit verification, attenuation, and claim extraction. -/
inductive BiscuitError (E : Type u) where
  /-- The token's `rootKeyId` is not present in the configured `BiscuitPublicKeyRing`. -/
  | unknownRootKey (keyId : Option UInt32)
  /-- Signature chain, Protobuf decode, symbol, or Datalog authorization failed. -/
  | biscuit (err : _root_.Biscuit.AuthError)
  /-- The authority block did not contain a unique well-formed claims fact. -/
  | missingClaims
  /-- Claims bytes from authority block 0 failed codec decoding. -/
  | badPayload (err : E)
  deriving BEq

private def authErrorTagStr : _root_.Biscuit.AuthError → String
  | .crypto _ => "crypto"
  | .decode _ => "decode"
  | .symbol _ => "symbol"
  | .parse e => s!"parse({e.offset}: {e.message})"
  | .unsupportedBlockVersion i v => s!"unsupportedBlockVersion({i}, {v})"
  | .invalidBlockFact i j _ => s!"invalidBlockFact({i}, {j})"
  | .invalidBlockRule i j _ _ => s!"invalidBlockRule({i}, {j})"
  | .invalidBlockCheck i j _ => s!"invalidBlockCheck({i}, {j})"
  | .invalidPolicy i _ => s!"invalidPolicy({i})"
  | .invalidAuthorizerScope => "invalidAuthorizerScope"
  | .datalog .tooManyFacts => "datalog(tooManyFacts)"
  | .datalog .tooManyIterations => "datalog(tooManyIterations)"
  | .datalog .tooManySteps => "datalog(tooManySteps)"
  | .datalog .timeout => "datalog(timeout)"
  | .datalog (.exprError _) => "datalog(exprError)"
  | .unauthorized _ checks => s!"unauthorized({checks.size} failed checks)"
  | .noMatchingPolicy checks => s!"noMatchingPolicy({checks.size} failed checks)"

instance {E : Type u} [Repr E] : Repr (BiscuitError E) where
  reprPrec err _ := match err with
    | .unknownRootKey kid => f!"BiscuitError.unknownRootKey {repr kid}"
    | .biscuit e => f!"BiscuitError.biscuit ({authErrorTagStr e})"
    | .missingClaims => f!"BiscuitError.missingClaims"
    | .badPayload e => f!"BiscuitError.badPayload ({repr e})"

/-- Datalog keywords forbidden as `claimsPredicate` identifiers. -/
private def datalogKeywords : List String :=
  ["check", "reject", "allow", "deny", "trusting", "all",
   "any", "or", "true", "false", "null", "if"]

/-- Check that `name` is a non-keyword ASCII Datalog identifier (`[A-Za-z_][A-Za-z0-9_]*`). -/
def isValidPredicateName (name : String) : Bool :=
  !datalogKeywords.contains name &&
    match name.toList with
    | [] => false
    | c :: rest => (c.isAlpha || c == '_') && rest.all fun ch ↦ ch.isAlphanum || ch == '_'

/-- Extract serialized claims bytes strictly from **authority block 0** (unique single-`.bytes`
fact named `predName`). -/
def extractAuthorityClaims {E : Type u} (tok : _root_.Biscuit.Token) (predName : String) :
    Except (BiscuitError E) ByteArray :=
  match tok.blocks[0]?, tok.symbols.indexOf? predName with
  | some authBlk, some predIdx =>
    match (authBlk.facts.filter fun f ↦ f.predicate.name == predIdx).toList with
    | [f] =>
      match f.predicate.terms.toList with
      | [.bytes bs] => .ok bs
      | _ => .error .missingClaims
    | _ => .error .missingClaims
  | _, _ => .error .missingClaims

/-- Exact soundness characterization for `extractAuthorityClaims`. -/
theorem extractAuthorityClaims_eq_ok_iff {E : Type u} (tok : _root_.Biscuit.Token)
    (predName : String) (bs : ByteArray) :
    extractAuthorityClaims (E := E) tok predName = .ok bs ↔
      ∃ authBlk predIdx f,
        tok.blocks[0]? = some authBlk ∧
        tok.symbols.indexOf? predName = some predIdx ∧
        (authBlk.facts.filter fun fact ↦ fact.predicate.name == predIdx).toList = [f] ∧
        f.predicate.terms.toList = [.bytes bs] := by
  unfold extractAuthorityClaims
  cases hb : tok.blocks[0]? with
  | none => simp
  | some authBlk =>
    cases hs : tok.symbols.indexOf? predName with
    | none => simp
    | some predIdx =>
      cases hm : authBlk.facts.toList.filter (fun fact ↦ fact.predicate.name == predIdx) with
      | nil => simp [hm]
      | cons f rest =>
        cases rest with
        | nil =>
          cases ht : f.predicate.terms.toList with
          | nil => simp [hm, ht]
          | cons t ts =>
            cases ts with
            | nil => cases t <;> simp [hm, ht]
            | cons _ _ => simp [hm, ht]
        | cons _ _ => simp [hm]

/-- Parse `cfg.extraAuthorityCode` with empty `Params`, rejecting any fact or rule head named
`cfg.claimsPredicate`. -/
private def validateExtraAuthority (cfg : BiscuitConfig) :
    Except _root_.Biscuit.AuthError ParsedBlock := do
  if cfg.extraAuthorityCode.isEmpty then
    return { symbols := .empty }
  let parsed ← match parseBlock cfg.extraAuthorityCode with
    | .ok p => pure p
    | .error e => throw (.parse e)
  if let some predIdx := parsed.symbols.indexOf? cfg.claimsPredicate then
    if parsed.facts.any (·.predicate.name == predIdx) then
      throw (.parse { offset := 0, message := s!"duplicate claims fact '{cfg.claimsPredicate}'" })
    if parsed.rules.any (·.head.name == predIdx) then
      throw (.parse { offset := 0, message := s!"rule targets claims '{cfg.claimsPredicate}'" })
  pure parsed

/-- Mint a signed `BiscuitToken` carrying `c` in authority block 0 constructed directly as AST. -/
def mintBiscuit {m : Type → Type} [Monad m] {C : Type} {E : Type u}
    (suite : SignatureSuite m) (kr : BiscuitKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) (c : C) : m (Except _root_.Biscuit.AuthError BiscuitToken) := do
  if !isValidPredicateName cfg.claimsPredicate then
    return .error (.parse {
      offset := 0
      message := s!"invalid claims predicate identifier '{cfg.claimsPredicate}'"
    })
  let parsed ← match validateExtraAuthority cfg with
    | .ok p => pure p
    | .error err => return .error err
  let (st1, predIdx) := parsed.symbols.intern cfg.claimsPredicate
  let claimsFact : Fact := { predicate := { name := predIdx, terms := #[.bytes (codec.encode c)] } }
  let blk0 : Protobuf.Block :=
    { symbols := st1.symbols
      facts := #[claimsFact] ++ parsed.facts
      rules := parsed.rules
      checks := parsed.checks
      scope := parsed.scopes
      publicKeys := st1.publicKeys }
  let (blk, nextTokenSt) ← match _root_.Biscuit.finalizeBuiltBlock 0 false SymbolTable.empty
      blk0 none with
    | .ok pair => pure pair
    | .error err => return .error err
  let sk := kr.activeKey.secretKey
  match ← _root_.Biscuit.Crypto.createAuthority suite sk (encodeBlock blk)
      sk.algorithm cfg.sigVersion kr.activeKid with
  | .error e => pure (.error (.crypto e))
  | .ok raw =>
    let tok : _root_.Biscuit.Token :=
      { raw, rootAlg := some sk.algorithm, symbols := nextTokenSt, blocks := #[blk] }
    pure (.ok ⟨tok.toBytes⟩)

/-- Decode a raw Biscuit token header, resolve its root key in `kr`, and verify its signature
chain. -/
private def parseWithKeyRing {m : Type → Type} [Monad m] {E : Type u}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (allowSealed : Bool) (tok : BiscuitToken) :
    Except (BiscuitError E) (RawToken × _root_.Biscuit.Token) := do
  let raw ← match decodeRawToken tok.bytes cfg.decodeLimits with
    | .ok r => pure r
    | .error e => throw (.biscuit (.decode e))
  let some rootPk := kr.lookupPublicKey raw.rootKeyId
    | throw (.unknownRootKey raw.rootKeyId)
  let parsed ← match _root_.Biscuit.parseToken suite rootPk tok.bytes
      allowSealed cfg.decodeLimits with
    | .ok t => pure t
    | .error e => throw (.biscuit e)
  pure (raw, parsed)

/-- Offline client-side attenuation of an unsealed `BiscuitToken` using only public keys. -/
def attenuateBiscuit {m : Type → Type} [Monad m]
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (tok : BiscuitToken) (blockCode : String) (params : Params := {}) :
    m (Except (BiscuitError Unit) BiscuitToken) := do
  let (_, parsed) ← match parseWithKeyRing (E := Unit) suite kr cfg false tok with
    | .ok pair => pure pair
    | .error err => return .error err
  match ← _root_.Biscuit.attenuateToken suite parsed blockCode params
      (sigVersion := cfg.sigVersion) with
  | .ok tok' => pure (.ok ⟨tok'.toBytes⟩)
  | .error e => pure (.error (.biscuit e))

/-- Offline client-side sealing of an unsealed `BiscuitToken` using only public keys. -/
def sealBiscuit {m : Type → Type} [Monad m]
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (tok : BiscuitToken) : m (Except (BiscuitError Unit) BiscuitToken) := do
  let (_, parsed) ← match parseWithKeyRing (E := Unit) suite kr cfg false tok with
    | .ok pair => pure pair
    | .error err => return .error err
  match ← _root_.Biscuit.sealToken suite parsed with
  | .ok sealed => pure (.ok ⟨sealed.toBytes⟩)
  | .error e => pure (.error (.biscuit e))

/-- Summary produced by `inspectBiscuit` after verifying a token's signature chain. -/
structure BiscuitInspection (C : Type) where
  /-- Optional numeric root key ID recorded in the token header. -/
  rootKeyId : Option UInt32
  /-- Total block count (authority block plus attenuation blocks). -/
  blockCount : Nat
  /-- Whether the token is cryptographically sealed against further attenuation. -/
  isSealed : Bool
  /-- Verified claims decoded strictly from authority block 0. -/
  claims : C

/-- Verify a token's signature chain and decode authority block 0 claims without running
request-specific Datalog checks. -/
def inspectBiscuit {m : Type → Type} [Monad m] {C : Type} {E : Type u}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) (tok : BiscuitToken) :
    Except (BiscuitError E) (BiscuitInspection C) := do
  let (raw, parsed) ← parseWithKeyRing suite kr cfg cfg.allowSealed tok
  let claimsBytes ← extractAuthorityClaims parsed cfg.claimsPredicate
  let claims ← (codec.decode claimsBytes).mapError .badPayload
  pure { rootKeyId := raw.rootKeyId, blockCount := parsed.blocks.size
         isSealed := parsed.isSealed, claims }

/-- Proof-carrying witness that a `BiscuitToken` passed signature-chain verification, Datalog
authorization, and authority-block-0 claim extraction for `claimsPredicate`. Note: this value
does **not** encode the verifying key ring, authorizer policy, `allowSealed`, or request facts;
only feed it directly from `withBiscuitSession` / a matching `biscuitVerifyEffectHandler`. -/
structure VerifiedBiscuit where
  private mk ::
  /-- Original verified wire token. -/
  token : BiscuitToken
  /-- Unique claims bytes extracted strictly from authority block 0. -/
  claimsBytes : ByteArray
  /-- Authority predicate name from which `claimsBytes` was extracted. -/
  claimsPredicate : String
  deriving DecidableEq

/-- Decode authority-block-0 claims from a `VerifiedBiscuit` without re-verifying signatures. -/
def VerifiedBiscuit.decodeClaims {C : Type} {E : Type u} (codec : ByteCodec C E)
    (v : VerifiedBiscuit) : Except (BiscuitError E) C :=
  (codec.decode v.claimsBytes).mapError .badPayload

/-- Verify signature chain and prepare a populated `Authorizer` ready for execution. -/
private def prepareAuthorizer {m : Type → Type} [Monad m] {E : Type u}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (tok : BiscuitToken) (extraFacts : List DatalogFact) :
    Except (BiscuitError E) (_root_.Biscuit.Token × _root_.Biscuit.Authorizer) := do
  let (_, parsed) ← parseWithKeyRing suite kr cfg cfg.allowSealed tok
  let auth := _root_.Biscuit.Authorizer.empty.withLimits cfg.runLimits
  let auth ← match auth.addToken parsed with
    | .ok a => pure a
    | .error e => throw (.biscuit e)
  let auth ← match auth.addCode cfg.authorizerCode cfg.authorizerParams with
    | .ok a => pure a
    | .error e => throw (.biscuit e)
  pure (parsed, addDatalogFacts auth extraFacts)

/-- Purely verify a token and return a `VerifiedBiscuit` witness. -/
def verifyBiscuitToVerified {m : Type → Type} [Monad m] {E : Type u}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (tok : BiscuitToken) (extraFacts : List DatalogFact := []) :
    Except (BiscuitError E) VerifiedBiscuit := do
  let (parsed, auth) ← prepareAuthorizer suite kr cfg tok extraFacts
  match auth.authorize with
  | .deny reason => throw (.biscuit reason)
  | .allow _ =>
    let claimsBytes ← extractAuthorityClaims parsed cfg.claimsPredicate
    pure ⟨tok, claimsBytes, cfg.claimsPredicate⟩

/-- Verify a token in `IO` via `Authorizer.authorizeIO`, enforcing wall-clock `maxTimeMs`. -/
def verifyBiscuitToVerifiedIO {m : Type → Type} [Monad m] {E : Type}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (tok : BiscuitToken) (extraFacts : List DatalogFact := []) :
    IO (Except (BiscuitError E) VerifiedBiscuit) := do
  let (parsed, auth) ← match prepareAuthorizer (E := E) suite kr cfg tok extraFacts with
    | .ok pair => pure pair
    | .error err => return .error err
  match ← auth.authorizeIO with
  | .deny reason => return .error (.biscuit reason)
  | .allow _ =>
    match extractAuthorityClaims parsed cfg.claimsPredicate with
    | .ok claimsBytes => return .ok ⟨tok, claimsBytes, cfg.claimsPredicate⟩
    | .error err => return .error err

/-- Purely verify a token with structured `extraFacts` and decode authority claims. -/
def verifyBiscuitWithFacts {m : Type → Type} [Monad m] {C : Type} {E : Type u}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) (tok : BiscuitToken) (extraFacts : List DatalogFact := []) :
    Except (BiscuitError E) C :=
  (verifyBiscuitToVerified suite kr cfg tok extraFacts).bind (·.decodeClaims codec)

/-- Verify a token in `IO` (enforcing `maxTimeMs`) with `extraFacts` and decode claims. -/
def verifyBiscuitWithFactsIO {m : Type → Type} [Monad m] {C : Type} {E : Type}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) (tok : BiscuitToken) (extraFacts : List DatalogFact := []) :
    IO (Except (BiscuitError E) C) := do
  return (← verifyBiscuitToVerifiedIO suite kr cfg tok extraFacts).bind (·.decodeClaims codec)

/-- Purely verify a token without extra facts and decode authority claims. -/
def verifyBiscuit {m : Type → Type} [Monad m] {C : Type} {E : Type u}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) (tok : BiscuitToken) : Except (BiscuitError E) C :=
  verifyBiscuitWithFacts suite kr cfg codec tok []

/-- Verify a token in `IO` (enforcing `maxTimeMs`) without extra facts and decode claims. -/
def verifyBiscuitIO {m : Type → Type} [Monad m] {C : Type} {E : Type}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) (tok : BiscuitToken) : IO (Except (BiscuitError E) C) :=
  verifyBiscuitWithFactsIO suite kr cfg codec tok []

/-- Token carrier enabling single-pass Biscuit policy + claims verification across `Auth.compile`:
inbound verified requests carry `.verified`, while newly issued responses carry `.minted`. -/
inductive BiscuitSessionToken where
  /-- Inbound token already verified against request facts and Datalog authorizer policies. -/
  | verified (v : VerifiedBiscuit)
  /-- Newly minted outbound token returned in response headers. -/
  | minted (tok : BiscuitToken)
  deriving DecidableEq

/-- Extract the underlying wire `BiscuitToken`. -/
def BiscuitSessionToken.toBiscuitToken : BiscuitSessionToken → BiscuitToken
  | .verified v => v.token
  | .minted tok => tok

/-- Test-only adapter exposing a pure deterministic `SignatureSuite Id` as a `Sealer`. -/
def toSealer {C : Type} {E : Type u}
    (suite : SignatureSuite Id) (kr : BiscuitKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) : Sealer C BiscuitToken Unit (BiscuitError E) where
  mint c _ := match mintBiscuit suite kr cfg codec c with | .ok t => t | .error _ => ⟨.empty⟩
  verify := verifyBiscuit suite kr.toPublicKeyRing cfg codec

/-- Construct an `IO` `IssueE S Time BiscuitToken` handler using `BiscuitExtern.suite`. -/
@[simps]
def biscuitIssueHandler {S Id Time : Type}
    [PolyFunServer.Schema.HasSchema (TokenClaims S Id Time)]
    (kr : BiscuitKeyRing) (cfg : BiscuitConfig) (nextId : IO Id)
    (suite : SignatureSuite IO := BiscuitExtern.suite) :
    Handler IO (IssueE S Time BiscuitToken) where
  toFun q := do
    let claims : TokenClaims S Id Time := ⟨q.1, ← nextId, q.2⟩
    match ← mintBiscuit suite kr cfg (ByteCodec.binary (TokenClaims S Id Time)) claims with
    | .ok tok => pure tok
    | .error _ => throw (IO.userError "failed to mint Biscuit session token")

/-- Construct an `IO` `VerifyE` handler enforcing `maxTimeMs` via `verifyBiscuitIO`. -/
@[simps]
def biscuitVerifyHandler {S Id Time : Type}
    [PolyFunServer.Schema.HasSchema (TokenClaims S Id Time)]
    (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (suite : SignatureSuite IO := BiscuitExtern.suite) :
    Handler IO
      (VerifyE S Id Time BiscuitToken (BiscuitError PolyFunServer.Schema.DecodeError)) where
  toFun tok :=
    verifyBiscuitIO suite kr cfg
      (ByteCodec.binaryBounded (TokenClaims S Id Time) cfg.binaryLimits) tok

/-- Construct an `IO` `IssueE S Time BiscuitSessionToken` handler returning `.minted` tokens. -/
@[simps]
def biscuitSessionIssueHandler {S Id Time : Type}
    [PolyFunServer.Schema.HasSchema (TokenClaims S Id Time)]
    (kr : BiscuitKeyRing) (cfg : BiscuitConfig) (nextId : IO Id)
    (suite : SignatureSuite IO := BiscuitExtern.suite) :
    Handler IO (IssueE S Time BiscuitSessionToken) where
  toFun q := .minted <$> (biscuitIssueHandler kr cfg nextId suite q)

/-- Single-pass `VerifyE` handler decoding `VerifiedBiscuit` claims without re-verifying
signatures. Fails closed with `.missingClaims` on unverified `.minted` values or when
`v.claimsPredicate ≠ cfg.claimsPredicate`. Because `VerifiedBiscuit` does not bind the key ring
or authorizer policy, only pair this handler directly with `withBiscuitSession` and a matching
`biscuitVerifyEffectHandler`. -/
@[simps]
def biscuitSessionVerifyHandler {S Id Time : Type}
    [PolyFunServer.Schema.HasSchema (TokenClaims S Id Time)]
    (cfg : BiscuitConfig) :
    Handler IO
      (VerifyE S Id Time BiscuitSessionToken (BiscuitError PolyFunServer.Schema.DecodeError)) where
  toFun
    | .verified v =>
      if v.claimsPredicate == cfg.claimsPredicate then
        pure (v.decodeClaims (ByteCodec.binaryBounded (TokenClaims S Id Time) cfg.binaryLimits))
      else
        pure (.error .missingClaims)
    | .minted _ => pure (.error .missingClaims)

end PolyFunServer.Biscuit
