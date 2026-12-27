import Biscuit
import BiscuitExtern
import PolyFunServer.Seal
import PolyFunServer.Auth.Http
import PolyFunServer.Biscuit.HttpFacts

/-!
# Biscuit token backend and key-ring rotation

Integrates `biscuit-lean` as a pluggable asymmetric, offline-attenuatable token backend for
`polyfun-server`:

* `BiscuitToken`: serialized Protobuf token wrapper with kernel-verified base64url text codec
  (`ofText_toText`) and `TokenTextCodec.biscuitToken`.
* `BiscuitPublicKeyRing` / `BiscuitKeyRing`: least-privilege `rootKeyId`-based public key
  verification and collision-safe secret/public key rotation (`rotate?`, `prune`,
  `lookupPublicKey_rotate_active`, `lookupPublicKey_rotate_old`).
* `mintBiscuit`: validates `claimsPredicate` and `extraAuthorityCode` (preventing `{claims}`
  leakage and duplicate claims facts), then encodes server claims into authority block 0.
* `attenuateBiscuit`: offline client-side attenuation taking only `BiscuitPublicKeyRing`.
* `verifyBiscuit`: resolves `rootKeyId` via `BiscuitPublicKeyRing`, verifies the full signature
  chain, runs the Datalog authorizer, extracts a **unique** well-formed claims fact **strictly
  from authority block 0**, and decodes claims.
* `toSealer`: pure test-only `PolyFunServer.Seal.Sealer` adapter for deterministic suites.
* `biscuitIssueHandler` / `biscuitVerifyHandler`: `IO` handlers using `BiscuitExtern.suite`
  and bounded binary decoding, ready to plug into `PolyFunServer.Auth`.

Note: `biscuit-lean` does not use Lean 4 `module` headers, so this package is non-`module`.
-/

universe u

namespace PolyFunServer.Biscuit

open PFunctor PolyFunServer.Seal PolyFunServer.Auth
open _root_.Biscuit.Crypto _root_.Biscuit.Datalog _root_.Biscuit.Datalog.Parser
open _root_.Biscuit.Format.Protobuf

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

/-- Canonical HTTP header text codec for `BiscuitToken`. -/
def TokenTextCodec.biscuitToken : TokenTextCodec BiscuitToken where
  toText := BiscuitToken.toText
  ofText s := (BiscuitToken.ofText s).mapError reprStr

instance : TokenTextCodec.biscuitToken.Lawful where
  ofText_toText t := by
    simp [TokenTextCodec.biscuitToken, BiscuitToken.ofText_toText, Except.mapError]

/-- Public-key-only verification ring for Biscuit tokens, supporting least-privilege offline
attenuation and verifier deployments without holding the root `SecretKey`. -/
structure BiscuitPublicKeyRing where
  /-- Optional numeric key ID for the primary verification key. -/
  activeKeyId : Option UInt32 := none
  /-- Primary public key used to verify tokens with `activeKeyId`. -/
  activePublicKey : PublicKey
  /-- Previously active `(rootKeyId, publicKey)` entries still accepted on verification. -/
  retiredPublicKeys : List (Option UInt32 × PublicKey) := []

namespace BiscuitPublicKeyRing

/-- Construct a single-key public verification ring with no retired public keys. -/
def single (pk : PublicKey) (keyId : Option UInt32 := none) : BiscuitPublicKeyRing :=
  ⟨keyId, pk, []⟩

/-- Look up the verifying public key for `keyId`, checking `activeKeyId` first and then
`retiredPublicKeys`. -/
def lookupPublicKey (kr : BiscuitPublicKeyRing) (keyId : Option UInt32) : Option PublicKey :=
  if keyId == kr.activeKeyId then some kr.activePublicKey
  else (kr.retiredPublicKeys.find? fun p ↦ p.1 == keyId).map (·.2)

/-- Check whether `keyId` is already present as `activeKeyId` or in `retiredPublicKeys`. -/
def containsKeyId (kr : BiscuitPublicKeyRing) (keyId : Option UInt32) : Bool :=
  (kr.lookupPublicKey keyId).isSome

/-- Remove a retired key identifier from `retiredPublicKeys`. -/
def prune (kr : BiscuitPublicKeyRing) (keyId : Option UInt32) : BiscuitPublicKeyRing :=
  { kr with retiredPublicKeys := kr.retiredPublicKeys.filter fun p ↦ p.1 != keyId }

@[simp] theorem lookupPublicKey_active (kr : BiscuitPublicKeyRing) :
    kr.lookupPublicKey kr.activeKeyId = some kr.activePublicKey := by
  simp [lookupPublicKey]

end BiscuitPublicKeyRing

/-- Asymmetric root key ring supporting zero-downtime key rotation via Biscuit `rootKeyId`. -/
structure BiscuitKeyRing where
  /-- Optional numeric key ID embedded in newly minted tokens. -/
  activeKeyId : Option UInt32 := none
  /-- Root key pair used to sign newly minted authority blocks. -/
  activeKeyPair : KeyPair
  /-- Previously active `(rootKeyId, publicKey)` entries still accepted on verification. -/
  retiredPublicKeys : List (Option UInt32 × PublicKey) := []

namespace BiscuitKeyRing

/-- Project to the least-privilege public-key-only verification ring. -/
def toPublicKeyRing (kr : BiscuitKeyRing) : BiscuitPublicKeyRing :=
  ⟨kr.activeKeyId, kr.activeKeyPair.publicKey, kr.retiredPublicKeys⟩

/-- Construct a single-key Biscuit key ring with no retired public keys. -/
def single (kp : KeyPair) (keyId : Option UInt32 := none) : BiscuitKeyRing :=
  ⟨keyId, kp, []⟩

/-- Look up the verifying public key for `keyId`, checking `activeKeyId` first and then
`retiredPublicKeys`. -/
def lookupPublicKey (kr : BiscuitKeyRing) (keyId : Option UInt32) : Option PublicKey :=
  kr.toPublicKeyRing.lookupPublicKey keyId

/-- Check whether `keyId` is already present as `activeKeyId` or in `retiredPublicKeys`. -/
def containsKeyId (kr : BiscuitKeyRing) (keyId : Option UInt32) : Bool :=
  kr.toPublicKeyRing.containsKeyId keyId

/-- Rotate to a new active `(newKeyId, newKeyPair)`, demoting the old active public key into
`retiredPublicKeys`. Assumes `newKeyId` is distinct from all existing key IDs; use `rotate?` to
reject duplicate key IDs dynamically. -/
def rotate (kr : BiscuitKeyRing) (newKeyId : Option UInt32) (newKeyPair : KeyPair) :
    BiscuitKeyRing :=
  ⟨newKeyId, newKeyPair, (kr.activeKeyId, kr.activeKeyPair.publicKey) :: kr.retiredPublicKeys⟩

/-- Rotate to a new active `(newKeyId, newKeyPair)`, returning `none` if `newKeyId` is already
present in the ring. -/
def rotate? (kr : BiscuitKeyRing) (newKeyId : Option UInt32) (newKeyPair : KeyPair) :
    Option BiscuitKeyRing :=
  if kr.containsKeyId newKeyId then none else some (kr.rotate newKeyId newKeyPair)

/-- Remove a retired key identifier from `retiredPublicKeys`. -/
def prune (kr : BiscuitKeyRing) (keyId : Option UInt32) : BiscuitKeyRing :=
  { kr with retiredPublicKeys := kr.retiredPublicKeys.filter fun p ↦ p.1 != keyId }

@[simp] theorem lookupPublicKey_active (kr : BiscuitKeyRing) :
    kr.lookupPublicKey kr.activeKeyId = some kr.activeKeyPair.publicKey := by
  simp [lookupPublicKey, toPublicKeyRing, BiscuitPublicKeyRing.lookupPublicKey]

@[simp] theorem lookupPublicKey_rotate_active (kr : BiscuitKeyRing)
    (newKeyId : Option UInt32) (newKeyPair : KeyPair) :
    (kr.rotate newKeyId newKeyPair).lookupPublicKey newKeyId = some newKeyPair.publicKey := by
  simp [rotate, lookupPublicKey, toPublicKeyRing, BiscuitPublicKeyRing.lookupPublicKey]

/-- After rotating to a distinct `newKeyId`, any previously resolvable `oldKeyId` still resolves
to the exact same verifying public key. -/
theorem lookupPublicKey_rotate_old (kr : BiscuitKeyRing) {newKeyId oldKeyId : Option UInt32}
    (newKeyPair : KeyPair) (hne : oldKeyId ≠ newKeyId) :
    (kr.rotate newKeyId newKeyPair).lookupPublicKey oldKeyId = kr.lookupPublicKey oldKeyId := by
  have hbeq : (oldKeyId == newKeyId) = false := beq_eq_false_iff_ne.mpr hne
  simp only [rotate, lookupPublicKey, toPublicKeyRing, BiscuitPublicKeyRing.lookupPublicKey,
    hbeq, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
  by_cases hold : oldKeyId = kr.activeKeyId
  · subst hold; simp
  · have hbeq2 : (kr.activeKeyId == oldKeyId) = false := beq_eq_false_iff_ne.mpr (Ne.symm hold)
    have hbeq3 : (oldKeyId == kr.activeKeyId) = false := beq_eq_false_iff_ne.mpr hold
    simp [hbeq2, hbeq3]

end BiscuitKeyRing

instance : Coe BiscuitKeyRing BiscuitPublicKeyRing := ⟨BiscuitKeyRing.toPublicKeyRing⟩

/-- Default Protobuf decoding limit for HTTP Bearer Biscuit tokens (64 KiB). -/
def defaultBiscuitMaxMessageSize : Nat := 64 * 1024

/-- Configuration controlling claim embedding, Datalog authorization, and decoding limits.
Note: `verifyBiscuit` evaluates the Datalog authorizer purely, so `runLimits.maxFacts`,
`maxIterations`, and `maxSteps` are enforced while wall-clock `runLimits.maxTimeMs` is not. -/
structure BiscuitConfig where
  /-- Name of the authority-block fact storing serialized claims bytes (must be a valid Datalog
  identifier: `[A-Za-z_][A-Za-z0-9_]*`). -/
  claimsPredicate : String := "polyfun_claims"
  /-- Optional additional Datalog declarations appended to the authority block on mint. Parsed
  separately with empty parameters (preventing `{claims}` leakage) and forbidden from declaring
  facts named `claimsPredicate`. -/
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

/-- Check that `name` is a non-empty ASCII Datalog predicate identifier (`[A-Za-z_][A-Za-z0-9_]*`),
preventing Datalog syntax injection when formatting `claimsPredicate`. -/
def isValidPredicateName (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: rest =>
    (c.isAlpha || c == '_') && rest.all fun ch ↦ ch.isAlphanum || ch == '_'

/-- Extract the serialized claims byte array strictly from **authority block 0**. Facts added in
later attenuation or third-party blocks are ignored, and authority block 0 must contain **exactly
one** fact named `predName`, which must have the single `.bytes` term shape `[.bytes bs]`. -/
def extractAuthorityClaims {E : Type u} (tok : _root_.Biscuit.Token) (predName : String) :
    Except (BiscuitError E) ByteArray :=
  match tok.blocks[0]?, tok.symbols.indexOf? predName with
  | some authBlk, some predIdx =>
    let matches_ := authBlk.facts.filter fun f ↦ f.predicate.name == predIdx
    match matches_.toList with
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

/-- Validate `cfg.extraAuthorityCode` independently with empty `Params` (disallowing `{claims}`
references) and verify it does not declare any fact matching `cfg.claimsPredicate`. -/
private def validateExtraAuthority (cfg : BiscuitConfig) :
    Except _root_.Biscuit.AuthError Unit := do
  if cfg.extraAuthorityCode.isEmpty then
    pure ()
  else
    let parsed ← match parseBlock cfg.extraAuthorityCode with
      | .ok p => pure p
      | .error e => throw (.parse e)
    match parsed.symbols.indexOf? cfg.claimsPredicate with
    | none => pure ()
    | some predIdx =>
      if parsed.facts.any (fun f ↦ f.predicate.name == predIdx) then
        throw (.parse { offset := 0, message := s!"duplicate claims fact '{cfg.claimsPredicate}'" })
      else
        pure ()

/-- Mint a signed `BiscuitToken` carrying `c` encoded with `codec` inside authority block 0. -/
def mintBiscuit {m : Type → Type} [Monad m] {C : Type} {E : Type u}
    (suite : SignatureSuite m) (kr : BiscuitKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) (c : C) : m (Except _root_.Biscuit.AuthError BiscuitToken) := do
  if !isValidPredicateName cfg.claimsPredicate then
    return .error (.parse {
      offset := 0
      message := s!"invalid claims predicate identifier '{cfg.claimsPredicate}'"
    })
  if let .error err := validateExtraAuthority cfg then
    return .error err
  let payload := codec.encode c
  let code :=
    if cfg.extraAuthorityCode.isEmpty then
      s!"{cfg.claimsPredicate}(\{claims});"
    else
      s!"{cfg.claimsPredicate}(\{claims});\n{cfg.extraAuthorityCode}"
  let params : Params := { terms := #[("claims", .bytes payload)] }
  let tok? ← _root_.Biscuit.createToken suite kr.activeKeyPair.secretKey code params
    (sigVersion := cfg.sigVersion) (rootKeyId := kr.activeKeyId)
  pure (tok?.map fun tok ↦ ⟨tok.toBytes⟩)

/-- Offline client-side attenuation of an unsealed `BiscuitToken` by appending a Datalog check
block. Requires only the public verification ring `BiscuitPublicKeyRing` (never the root secret
key). Always rejects sealed tokens (`allowSealed := false`). -/
def attenuateBiscuit {m : Type → Type} [Monad m]
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (tok : BiscuitToken) (blockCode : String) (params : Params := {}) :
    m (Except (BiscuitError Unit) BiscuitToken) := do
  let raw ← match decodeRawToken tok.bytes cfg.decodeLimits with
    | .ok r => pure r
    | .error e => return .error (.biscuit (.decode e))
  let some rootPk := kr.lookupPublicKey raw.rootKeyId
    | return .error (.unknownRootKey raw.rootKeyId)
  let parsed ← match _root_.Biscuit.parseToken suite rootPk tok.bytes false cfg.decodeLimits with
    | .ok t => pure t
    | .error e => return .error (.biscuit e)
  match ← _root_.Biscuit.attenuateToken suite parsed blockCode params
      (sigVersion := cfg.sigVersion) with
  | .ok tok' => pure (.ok ⟨tok'.toBytes⟩)
  | .error e => pure (.error (.biscuit e))

/-- Verify a `BiscuitToken` using only public keys, injecting structured `extraFacts` (such as
per-request HTTP and `ApiSpec` route facts) into the Datalog `Authorizer` before evaluation.
Validates the full cryptographic signature chain, all attenuation-block checks, and the authorizer
policy, then extracts the unique well-formed claims fact strictly from authority block 0 and
decodes via `codec`. -/
def verifyBiscuitWithFacts {m : Type → Type} [Monad m] {C : Type} {E : Type u}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) (tok : BiscuitToken) (extraFacts : List DatalogFact := []) :
    Except (BiscuitError E) C := do
  let raw ← match decodeRawToken tok.bytes cfg.decodeLimits with
    | .ok r => pure r
    | .error e => throw (.biscuit (.decode e))
  let some rootPk := kr.lookupPublicKey raw.rootKeyId
    | throw (.unknownRootKey raw.rootKeyId)
  let parsed ←
    match _root_.Biscuit.parseToken suite rootPk tok.bytes cfg.allowSealed cfg.decodeLimits with
    | .ok t => pure t
    | .error e => throw (.biscuit e)
  let auth := _root_.Biscuit.Authorizer.empty.withLimits cfg.runLimits
  let auth ← match auth.addToken parsed with
    | .ok a => pure a
    | .error e => throw (.biscuit e)
  let auth ← match auth.addCode cfg.authorizerCode cfg.authorizerParams with
    | .ok a => pure a
    | .error e => throw (.biscuit e)
  let auth := addDatalogFacts auth extraFacts
  match auth.authorize with
  | .deny reason => throw (.biscuit reason)
  | .allow _ =>
    let claimsBytes ← extractAuthorityClaims parsed cfg.claimsPredicate
    (codec.decode claimsBytes).mapError .badPayload

/-- Verify a `BiscuitToken` using only public keys: resolve `rootKeyId`, verify the full
cryptographic signature chain, evaluate the Datalog authorizer (including all attenuation-block
checks), extract the unique well-formed claims fact strictly from authority block 0, and decode
via `codec`. -/
def verifyBiscuit {m : Type → Type} [Monad m] {C : Type} {E : Type u}
    (suite : SignatureSuite m) (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) (tok : BiscuitToken) : Except (BiscuitError E) C :=
  verifyBiscuitWithFacts suite kr cfg codec tok []

/-- Raw identity `ByteCodec` used by `biscuitRequestPolicyMiddleware` when checking Datalog
attenuation policies prior to state-typed claim decoding inside `Auth.compile`. -/
private def rawClaimsCodec : ByteCodec ByteArray Unit where
  encode bs := bs
  decode bs := .ok bs

/-- Enforce Biscuit Datalog authorization (including offline client attenuation blocks) against
live per-request HTTP facts (`httpRequestFacts`), matched `ApiSpec` route facts (`apiRouteFacts`),
and optional application `extraFacts` **before** delegating to `inner` (so unauthorized attenuated
tokens never burn nullifiers in `Auth.compile`).

`extraFacts` shares authorizer provenance with built-in facts and must not reuse reserved
predicate names (`http_method`, `http_path`, `http_segment`, `operation`, `route_template`,
`route_param`, `resource_id`).

Requests without an `Authorization` header pass straight through to `inner`. On allow, the
original `req` (with `Authorization` intact) is forwarded so downstream `bearerServerMiddleware`
can decode claims (which verifies the token header again). Malformed headers or invalid token
signatures return `401 Unauthorized` (`x-auth-error: bad_token`); Datalog policy or attenuation
denials return `403 Forbidden` (`x-auth-error: forbidden`); Datalog runtime/config errors return
`500 Internal Server Error` (`x-auth-error: policy_error`). -/
@[simps]
def biscuitRequestPolicyMiddleware {S : Type} (api : PolyFunServer.Api.ApiSpec S S)
    (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig := {})
    (bearerCfg : BearerConfig := {})
    (extraFacts : PolyFunServer.Api.HttpRequest PolyFunServer.Api.HttpBody → List DatalogFact :=
      fun _ ↦ [])
    (maxSegments : Nat := defaultMaxHttpSegments)
    (suite : SignatureSuite IO := BiscuitExtern.suite)
    (inner : Handler IO (PolyFunServer.Api.HttpWire PolyFunServer.Api.HttpBody)) :
    Handler IO (PolyFunServer.Api.HttpWire PolyFunServer.Api.HttpBody) where
  toFun req := do
    match parseBearerRequest bearerCfg TokenTextCodec.biscuitToken req with
    | .error msg =>
      pure (tagAuthErrorHeader bearerCfg "bad_token"
        (PolyFunServer.Api.HttpError.unauthorized msg))
    | .ok ⟨none, _⟩ => inner req
    | .ok ⟨some tok, _⟩ =>
      let facts := httpRequestFacts req maxSegments ++ apiRouteFacts api req ++ extraFacts req
      match verifyBiscuitWithFacts suite kr cfg rawClaimsCodec tok facts with
      | .ok _ => inner req
      | .error (.biscuit (.unauthorized _ _))
      | .error (.biscuit (.noMatchingPolicy _)) =>
        pure (tagAuthErrorHeader bearerCfg "forbidden"
          (PolyFunServer.Api.HttpError.forbidden "token policy denied request"))
      | .error (.biscuit (.datalog _))
      | .error (.biscuit (.parse _))
      | .error (.biscuit (.invalidPolicy _ _))
      | .error (.biscuit .invalidAuthorizerScope) =>
        pure (tagAuthErrorHeader bearerCfg "policy_error"
          (PolyFunServer.Api.HttpError.internalServerError "token policy evaluation failed"))
      | .error (.unknownRootKey _) =>
        pure (tagAuthErrorHeader bearerCfg "bad_token"
          (PolyFunServer.Api.HttpError.unauthorized "unknown token root key"))
      | .error _ =>
        pure (tagAuthErrorHeader bearerCfg "bad_token"
          (PolyFunServer.Api.HttpError.unauthorized "invalid session token"))

/-- Test-only adapter exposing a pure deterministic `SignatureSuite Id` as a
`PolyFunServer.Seal.Sealer`.

Caveats: `Sealer.mint` is total, so configuration or crypto errors collapse to an empty invalid
token `⟨ByteArray.empty⟩` (rejected by `verify`), and `Seed := Unit` relies on the suite supplying
distinct ephemeral attenuation keys. Production code should use `mintBiscuit` /
`biscuitIssueHandler` directly. -/
def toSealer {C : Type} {E : Type u}
    (suite : SignatureSuite Id) (kr : BiscuitKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) :
    Sealer C BiscuitToken Unit (BiscuitError E) where
  mint c _ :=
    match mintBiscuit suite kr cfg codec c with
    | .ok t => t
    | .error _ => ⟨ByteArray.empty⟩
  verify := verifyBiscuit suite kr.toPublicKeyRing cfg codec

/-- Construct an `IO` `IssueE S Time BiscuitToken` handler using `BiscuitExtern.suite` and an
atomic token-ID allocator. -/
@[simps]
def biscuitIssueHandler {S Id Time : Type}
    [PolyFunServer.Schema.HasSchema (TokenClaims S Id Time)]
    (kr : BiscuitKeyRing) (cfg : BiscuitConfig) (nextId : IO Id)
    (suite : SignatureSuite IO := BiscuitExtern.suite) :
    Handler IO (IssueE S Time BiscuitToken) where
  toFun q := do
    let tokId ← nextId
    let claims : TokenClaims S Id Time := ⟨q.1, tokId, q.2⟩
    match ← mintBiscuit suite kr cfg (ByteCodec.binary (TokenClaims S Id Time)) claims with
    | .ok tok => pure tok
    | .error _ => throw (IO.userError "failed to mint Biscuit session token")

/-- Construct an `IO` `VerifyE S Id Time BiscuitToken (BiscuitError Schema.DecodeError)` handler
using `BiscuitExtern.suite`, taking only the public verification ring `BiscuitPublicKeyRing` and
enforcing `cfg.binaryLimits` via `ByteCodec.binaryBounded`. -/
@[simps]
def biscuitVerifyHandler {S Id Time : Type}
    [PolyFunServer.Schema.HasSchema (TokenClaims S Id Time)]
    (kr : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (suite : SignatureSuite IO := BiscuitExtern.suite) :
    Handler IO
      (VerifyE S Id Time BiscuitToken (BiscuitError PolyFunServer.Schema.DecodeError)) where
  toFun tok :=
    pure (verifyBiscuit suite kr cfg
      (ByteCodec.binaryBounded (TokenClaims S Id Time) cfg.binaryLimits) tok)

end PolyFunServer.Biscuit
