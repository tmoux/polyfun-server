import PolyFunServer.Biscuit.Http
import PolyFunServer.Auth

/-!
# Live Ed25519 Biscuit token backend and HTTP middleware tests

Exercises `PolyFunServer.Biscuit` and opt-in `PolyFunServer.Biscuit.Http` with real Ed25519
signatures via `BiscuitExtern.suite`, including generic key-ring rotation, AST authority-block
minting, keyword/rule-head spoofing rejection, `.date` facts, `sealBiscuit`, `inspectBiscuit`,
`Repr (BiscuitError _)`, `.datalog` → `403`, non-truncating `httpRequestFacts`, `maxSegments`
rejection (`400`), single-pass `biscuitBearerServerMiddleware` handoff, and `WithinCharge` proofs.
-/

open PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Biscuit
open PolyFunServer.Api
open scoped PolyFunServer.Api.Notation

private structure TestClaims where
  user : String
  role : String
  tokenId : Nat
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

private def expect (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL: {label}")
  IO.println s!"  ok: {label}"

private def runBasicAndRotationTests (kp1 _kp2 : Biscuit.Crypto.KeyPair)
    (kr1 kr2 : BiscuitKeyRing) (cfg : BiscuitConfig) (tok1 : BiscuitToken) : IO Unit := do
  let pk1 := kr1.toPublicKeyRing
  let pk2 := kr2.toPublicKeyRing
  let codec := ByteCodec.binary TestClaims
  let claims : TestClaims := ⟨"alice", "admin", 42⟩
  expect "mint + verifyIO round-trip"
    ((← verifyBiscuitIO BiscuitExtern.suite pk1 cfg codec tok1).toOption == some claims)
  expect "BiscuitToken text round-trip"
    ((BiscuitToken.ofText tok1.toText).toOption == some tok1)
  expect "TokenTextCodec.biscuitToken round-trip"
    ((TokenTextCodec.biscuitToken.ofText (TokenTextCodec.biscuitToken.toText tok1)).toOption ==
      some tok1)
  expect "BiscuitToken.ofText rejects invalid base64url"
    ((BiscuitToken.ofText "!!!not-base64!!!").toOption.isNone)
  expect "rotate? rejects duplicate active keyId" (kr2.rotate? (some 2) kp1 |>.isNone)
  expect "rotate? rejects duplicate retired keyId" (kr2.rotate? (some 1) kp1 |>.isNone)
  expect "ofEntries? rejects duplicate keyId"
    (BiscuitPublicKeyRing.ofEntries? (some 1) pk1.activeKey [(some 1, pk2.activeKey)] |>.isNone)
  let tok2 ← match ← mintBiscuit BiscuitExtern.suite kr2 cfg codec ⟨"bob", "user", 43⟩ with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: mintBiscuit after rotate failed")
  expect "rotated keyring verifies old keyId=1 token"
    ((verifyBiscuit BiscuitExtern.suite pk2 cfg codec tok1).toOption == some claims)
  expect "rotated keyring verifies new keyId=2 token"
    ((verifyBiscuit BiscuitExtern.suite pk2 cfg codec tok2).toOption == some ⟨"bob", "user", 43⟩)
  expect "old keyring rejects unknown keyId=2 token"
    (match verifyBiscuit BiscuitExtern.suite pk1 cfg codec tok2 with
     | .error (.unknownRootKey (some 2)) => true
     | _ => false)
  let pruned := pk2.prune (some 1)
  expect "pruned keyring rejects retired keyId=1 token"
    (match verifyBiscuit BiscuitExtern.suite pruned cfg codec tok1 with
     | .error (.unknownRootKey (some 1)) => true
     | _ => false)
  expect "Repr BiscuitError formats cleanly"
    (!(reprStr (BiscuitError.unknownRootKey (E := DecodeError) (some 7))).isEmpty &&
      !(reprStr (BiscuitError.missingClaims (E := DecodeError))).isEmpty)

private def runHardeningTests (kp1 : Biscuit.Crypto.KeyPair) (kr1 : BiscuitKeyRing)
    (pk2 : BiscuitPublicKeyRing) (cfg : BiscuitConfig) (tok1 : BiscuitToken) : IO Unit := do
  let pk1 := kr1.toPublicKeyRing
  let codec := ByteCodec.binary TestClaims
  let claims : TestClaims := ⟨"alice", "admin", 42⟩
  let flipByte (bs : ByteArray) (i : Nat) (mask : UInt8) : ByteArray :=
    if h : i < bs.size then bs.set i (bs[i] ^^^ mask) h else bs
  let lastIdx := tok1.bytes.size - 1
  let badTail := flipByte tok1.bytes lastIdx 0xff
  expect "tampered proof bytes rejected"
    (match verifyBiscuit BiscuitExtern.suite pk2 cfg codec ⟨badTail⟩ with
     | .error (.biscuit _) => true
     | _ => false)
  let badBlk0 := flipByte tok1.bytes 4 0x01
  expect "tampered block-0 bytes rejected"
    (match verifyBiscuit BiscuitExtern.suite pk2 cfg codec ⟨badBlk0⟩ with
     | .error (.biscuit _) => true
     | _ => false)
  for kw in ["allow", "check", "if", "bad); allow if true; ("] do
    let kwCfg : BiscuitConfig := { cfg with claimsPredicate := kw }
    expect s!"mintBiscuit rejects predicate '{kw}'"
      (match ← mintBiscuit BiscuitExtern.suite kr1 kwCfg codec claims with
       | .error (.parse _) => true
       | _ => false)
  let leakCfg : BiscuitConfig := { cfg with extraAuthorityCode := "leaked({claims});" }
  expect "mintBiscuit blocks {claims} reference in extraAuthorityCode"
    (match ← mintBiscuit BiscuitExtern.suite kr1 leakCfg codec claims with
     | .error (.parse _) => true
     | _ => false)
  let dupCfg : BiscuitConfig := { cfg with extraAuthorityCode := "polyfun_claims(\"dup\");" }
  expect "mintBiscuit rejects duplicate claims fact in extraAuthorityCode"
    (match ← mintBiscuit BiscuitExtern.suite kr1 dupCfg codec claims with
     | .error (.parse _) => true
     | _ => false)
  let ruleCfg : BiscuitConfig :=
    { cfg with extraAuthorityCode := "polyfun_claims(\"spoof\") <- true;" }
  expect "mintBiscuit rejects rule head targeting claimsPredicate"
    (match ← mintBiscuit BiscuitExtern.suite kr1 ruleCfg codec claims with
     | .error (.parse _) => true
     | _ => false)
  let rawDupTok ← match ← Biscuit.createToken BiscuitExtern.suite kp1.secretKey
      "polyfun_claims({c}); polyfun_claims(\"extra\");"
      { terms := #[("c", .bytes (codec.encode claims))] } (rootKeyId := some 1) with
    | .ok t => pure ⟨t.toBytes⟩
    | .error _ => throw (IO.userError "FAIL: raw dup token mint failed")
  expect "verifyBiscuit rejects duplicate claims fact in block 0"
    (match verifyBiscuit BiscuitExtern.suite pk1 { authorizerCode := "allow if true;" }
        codec rawDupTok with
     | .error .missingClaims => true
     | _ => false)

private def runAttenuationAndSealTests (pk1 pk2 : BiscuitPublicKeyRing)
    (cfg : BiscuitConfig) (tok1 : BiscuitToken) : IO Unit := do
  let codec := ByteCodec.binary TestClaims
  let claims : TestClaims := ⟨"alice", "admin", 42⟩
  let dateTok ← match ← attenuateDateExpiresAt pk2 tok1 1000 cfg with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: attenuateDateExpiresAt failed")
  expect "date attenuation allows before deadline"
    ((← verifyBiscuitWithFactsIO BiscuitExtern.suite pk2 cfg codec dateTok
        [timeDateFact 900]).toOption == some claims)
  expect "date attenuation denies after deadline"
    (match ← verifyBiscuitWithFactsIO BiscuitExtern.suite pk2 cfg codec dateTok
        [timeDateFact 1100] with
     | .error (.biscuit _) => true
     | _ => false)
  let spoofed := codec.encode ⟨"eve", "superadmin", 999⟩
  let spoofTok ← match ← attenuateBiscuit BiscuitExtern.suite pk2 cfg tok1
      "polyfun_claims({fake});" { terms := #[("fake", .bytes spoofed)] } with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: spoof attenuate failed")
  expect "spoofed polyfun_claims in attenuation block ignored"
    ((verifyBiscuit BiscuitExtern.suite pk2 cfg codec spoofTok).toOption == some claims)
  let sealedTok ← match ← sealBiscuit BiscuitExtern.suite pk1 cfg tok1 with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: sealBiscuit failed")
  expect "inspectBiscuit reports sealed token metadata"
    (match inspectBiscuit BiscuitExtern.suite pk1 cfg codec sealedTok with
     | .ok info => info.isSealed && info.rootKeyId == some 1 && info.blockCount == 1
     | .error _ => false)
  expect "verifyBiscuit rejects sealed token when allowSealed=false"
    (match verifyBiscuit BiscuitExtern.suite pk1 { cfg with allowSealed := false }
        codec sealedTok with
     | .error (.biscuit _) => true
     | _ => false)
  expect "attenuateBiscuit rejects sealed token"
    (match ← attenuateBiscuit BiscuitExtern.suite pk1 cfg sealedTok "check if true;" with
     | .error (.biscuit _) => true
     | _ => false)
  expect "verifyBiscuit rejects token exceeding decodeLimits"
    (match verifyBiscuit BiscuitExtern.suite pk1
        { cfg with decodeLimits := { maxMessageSize := 8 } } codec tok1 with
     | .error (.biscuit (.decode _)) => true
     | _ => false)
  expect "verifyBiscuit surfaces badPayload on claims decode failure"
    (match verifyBiscuit BiscuitExtern.suite pk1 cfg (ByteCodec.binary Nat) tok1 with
     | .error (.badPayload _) => true
     | _ => false)

private def runHttpPolicyTests (pk2 : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (tok1 : BiscuitToken) : IO Unit := do
  let epGet : Endpoint Unit :=
    "vault" :> Query "v" (Option Nat) :> "entries" :> Capture "id" String :> Get PlainText
  let epDel : Endpoint Unit :=
    "vault" :> "entries" :> Capture "id" String :> Delete NoContent
  let vaultApi : ApiSpec Unit Unit := epGet :<|> epDel
  let innerCalls ← IO.mkRef 0
  let innerHandler : PFunctor.Handler IO (HttpWire HttpBody) :=
    ⟨fun _ ↦ do innerCalls.modify (· + 1); pure ⟨.ok, [], .empty⟩⟩
  let policyHandler := withBiscuitPolicy vaultApi pk2 cfg (inner := innerHandler)
  let rAnon ← policyHandler ⟨.get, ["vault", "entries", "42"], [], [], .empty, none⟩
  expect "unauthenticated request passes through"
    (rAnon.status.toCode == 200 && (← innerCalls.get) == 1)
  let readOnlyTok ← match ← attenuateReadOnly pk2 tok1 cfg with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: readOnly attenuation failed")
  let rDup ← policyHandler
    ⟨.get, ["vault", "entries", "42"], [],
      [("authorization", "Bearer " ++ readOnlyTok.toText),
       ("Authorization", "Bearer " ++ readOnlyTok.toText)], .empty, none⟩
  expect "duplicate Authorization header rejected (401)"
    (rDup.status.toCode == 401 && lookupHeader rDup.headers "x-auth-error" == some "bad_token")
  let rGet ← policyHandler
    ⟨.get, ["vault", "entries", "42"], [],
      [("authorization", "Bearer " ++ readOnlyTok.toText)], .empty, none⟩
  expect "read-only token allows GET" (rGet.status.toCode == 200 && (← innerCalls.get) == 2)
  let rDel ← policyHandler
    ⟨.delete, ["vault", "entries", "42"], [],
      [("authorization", "Bearer " ++ readOnlyTok.toText)], .empty, none⟩
  expect "read-only token denies DELETE without calling inner"
    (rDel.status.toCode == 403 && lookupHeader rDel.headers "x-auth-error" == some "forbidden" &&
      (← innerCalls.get) == 2)
  let datalogErrResp :=
    biscuitErrorToHttpResponse {} (.biscuit (.datalog .tooManyFacts))
  expect ".datalog error maps to 403 forbidden"
    (datalogErrResp.status.toCode == 403 &&
      lookupHeader datalogErrResp.headers "x-auth-error" == some "forbidden")
  let longReq : HttpRequest HttpBody := ⟨.get, List.replicate 100 "seg", [], [], .empty, none⟩
  let segCount := (httpRequestFacts longReq).filter (·.predicate == "http_segment") |>.length
  expect "httpRequestFacts emits all segments (no truncation)" (segCount == 100)
  let rTooLong ← policyHandler longReq
  expect "biscuitPolicyMiddleware rejects paths exceeding maxSegments (400)"
    (rTooLong.status.toCode == 400 && (← innerCalls.get) == 2)
  let bigTok := String.ofList (List.replicate (defaultMaxBiscuitTextBytes + 1) 'a')
  let rBigTok ← policyHandler
    ⟨.get, ["vault", "entries", "42"], [], [("authorization", "Bearer " ++ bigTok)], .empty, none⟩
  expect "biscuitPolicyMiddleware rejects oversized bearer token before decode (401)"
    (rBigTok.status.toCode == 401 &&
      lookupHeader rBigTok.headers "x-auth-error" == some "bad_token")

private def runRouteFactTests (pk2 : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (tok1 : BiscuitToken) : IO Unit := do
  let epGet : Endpoint Unit :=
    "vault" :> Query "v" (Option Nat) :> "entries" :> Capture "id" String :> Get PlainText
  let epAlt : Endpoint Unit :=
    "vault" :> "entries" :> Capture "entryId" String :> Get PlainText
  let vaultApi : ApiSpec Unit Unit := .ep epGet
  let ambigApi : ApiSpec Unit Unit := epGet :<|> epAlt
  let req42 : HttpRequest HttpBody := ⟨.get, ["vault", "entries", "42"], [], [], .empty, none⟩
  let facts := apiRouteFacts vaultApi req42
  expect "apiRouteFacts emits route_template and resource_id with interleaved Query"
    (facts.any (fun f ↦ f.predicate == "route_template" &&
        f.args == [.str "/vault/entries/:id"]) &&
      facts.any (fun f ↦ f.predicate == "resource_id" && f.args == [.str "42"]))
  expect "apiRouteFacts emits [] on ambiguous cross-state route match"
    ((apiRouteFacts ambigApi req42).isEmpty)
  expect "PathPattern.extractCaptures rejects short path and mismatch"
    ((PathPattern.extractCaptures (RequestSpec.pathPattern epGet.parts) ["vault"]).isNone &&
      (PathPattern.extractCaptures (RequestSpec.pathPattern epGet.parts)
        ["other", "entries", "42"]).isNone)
  let scopedTok ← match ← attenuateBiscuit BiscuitExtern.suite pk2 cfg tok1
      "check if route_template(\"/vault/entries/:id\"); check if resource_id(\"42\");" {} with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: scoped attenuation failed")
  let inner : PFunctor.Handler IO (HttpWire HttpBody) := ⟨fun _ ↦ pure ⟨.ok, [], .empty⟩⟩
  let h := withBiscuitPolicy vaultApi pk2 cfg (inner := inner)
  let r42 ← h ⟨.get, ["vault", "entries", "42"], [],
    [("authorization", "Bearer " ++ scopedTok.toText)], .empty, none⟩
  let r99 ← h ⟨.get, ["vault", "entries", "99"], [],
    [("authorization", "Bearer " ++ scopedTok.toText)], .empty, none⟩
  let rInj ← h ⟨.get, ["vault", "entries", "42\"); allow if true; (\""], [],
    [("authorization", "Bearer " ++ scopedTok.toText)], .empty, none⟩
  expect "scoped token allows id=42 and denies id=99 and URL injection (403)"
    (r42.status.toCode == 200 && r99.status.toCode == 403 && rInj.status.toCode == 403)

private def runSinglePassSessionTests (kr2 : BiscuitKeyRing) (cfg : BiscuitConfig)
    (_tok1 : BiscuitToken) : IO Unit := do
  let pk2 := kr2.toPublicKeyRing
  let hIssue : PFunctor.Handler IO (IssueE String Nat BiscuitSessionToken) :=
    biscuitSessionIssueHandler (S := String) (Id := Nat) (Time := Nat) kr2 cfg (pure 7)
  let hVerify : PFunctor.Handler IO
      (VerifyE String Nat Nat BiscuitSessionToken (BiscuitError DecodeError)) :=
    biscuitSessionVerifyHandler (S := String) (Id := Nat) (Time := Nat) cfg
  let mintedTok ← hIssue ("active", some 12345)
  expect "biscuitSessionVerifyHandler fails closed on unverified .minted"
    (match ← hVerify mintedTok with | .error .missingClaims => true | _ => false)
  let ep : Endpoint String := "ping" :> Get PlainText
  let pingApi : ApiSpec String String := .ep ep
  let verifyCalls ← IO.mkRef 0
  let vRaw := biscuitVerifyEffectHandler pingApi pk2 cfg
  let countedVerify : PFunctor.Handler IO BiscuitVerifyE :=
    ⟨fun p ↦ do verifyCalls.modify (· + 1); vRaw p⟩
  let stateless : PFunctor.Handler IO BiscuitStatelessF :=
    ⟨fun env ↦ do
      match env.token with
      | some tok =>
        match ← hVerify tok with
        | .ok c => pure (.ok ⟨⟨.ok, [], .raw "text/plain" c.state.toUTF8⟩, none⟩)
        | .error _ => pure (.error (.badToken .missingClaims))
      | none => pure (.error (.badRequest .unauthorized))⟩
  let singlePass :=
    (biscuitBearerServerMiddleware pingApi).apply (PFunctor.Handler.sum countedVerify stateless)
  let resp ← singlePass
    ⟨.get, ["ping"], [], [("authorization", "Bearer " ++ mintedTok.toBiscuitToken.toText)],
      .empty, none⟩
  expect "single-pass session middleware verifies once and returns 200"
    (resp.status.toCode == 200 && (← verifyCalls.get) == 1)
  let verifiedOk ← verifyBiscuitToVerifiedIO (E := DecodeError)
    BiscuitExtern.suite pk2 cfg mintedTok.toBiscuitToken
  let hVerifyOther : PFunctor.Handler IO
      (VerifyE String Nat Nat BiscuitSessionToken (BiscuitError DecodeError)) :=
    biscuitSessionVerifyHandler (S := String) (Id := Nat) (Time := Nat)
      { cfg with claimsPredicate := "other_claims" }
  let mismatchOk ← match verifiedOk with
    | .ok v =>
      match ← hVerifyOther (.verified v) with
      | .error .missingClaims => pure true
      | _ => pure false
    | .error _ => pure false
  expect "biscuitSessionVerifyHandler fails closed on claimsPredicate mismatch" mismatchOk

example (bearerCfg : BearerConfig) (maxSegs maxTok : Nat) :
    (biscuitPolicyMiddleware bearerCfg maxSegs maxTok).WithinCharge
      (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (fun _ ↦ 1) :=
  biscuitPolicyMiddleware_withinCharge bearerCfg maxSegs maxTok 1 0

example {S : Type} (api : ApiSpec S S) (bearerCfg : BearerConfig) (maxSegs maxTok : Nat) :
    (biscuitBearerServerMiddleware api bearerCfg maxSegs maxTok).WithinCharge
      (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (fun _ ↦ 1) :=
  biscuitBearerServerMiddleware_withinCharge api bearerCfg maxSegs maxTok 1 0

example {S : Type} (api : ApiSpec S S) (bearerCfg : BearerConfig) (maxSegs maxTok : Nat) :
    (biscuitBearerServerMiddleware api bearerCfg maxSegs maxTok).WithinCharge
      (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 1) :=
  biscuitBearerServerMiddleware_withinCharge api bearerCfg maxSegs maxTok 0 1

/-- Run all live Biscuit backend and opt-in HTTP middleware integration tests. -/
def main : IO UInt32 := do
  IO.println "Running PolyFunServer.Biscuit live Ed25519 tests..."
  let kp1 ← genEd25519KeyPair
  let kp2 ← genEd25519KeyPair
  let kr1 := BiscuitKeyRing.single kp1 (some 1)
  let kr2 ← match kr1.rotate? (some 2) kp2 with
    | some r => pure r
    | none => throw (IO.userError "FAIL: rotate? rejected distinct keyId")
  let cfg : BiscuitConfig := {
    extraAuthorityCode := "resource(\"vault\");"
    authorizerCode := "allow if true;"
  }
  let tok1 ← match ← mintBiscuit BiscuitExtern.suite kr1 cfg
      (ByteCodec.binary TestClaims) ⟨"alice", "admin", 42⟩ with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: mintBiscuit failed")
  runBasicAndRotationTests kp1 kp2 kr1 kr2 cfg tok1
  runHardeningTests kp1 kr1 kr2.toPublicKeyRing cfg tok1
  runAttenuationAndSealTests kr1.toPublicKeyRing kr2.toPublicKeyRing cfg tok1
  runHttpPolicyTests kr2.toPublicKeyRing cfg tok1
  runRouteFactTests kr2.toPublicKeyRing cfg tok1
  runSinglePassSessionTests kr2 cfg tok1
  IO.println "All PolyFunServer.Biscuit live Ed25519 tests passed!"
  return 0
