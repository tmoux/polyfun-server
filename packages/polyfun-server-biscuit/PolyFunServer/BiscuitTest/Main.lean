import LSpec
import PolyFunServer.Biscuit.Http
import PolyFunServer.Auth
import PolyFunServer.BiscuitTest.Property

/-!
# Live Ed25519 Biscuit token backend and HTTP middleware tests

Exercises `PolyFunServer.Biscuit` and opt-in `PolyFunServer.Biscuit.Http` with real Ed25519
signatures via `BiscuitExtern.suite`, including key-ring rotation, AST authority-block
minting, keyword/rule-head spoofing rejection, `.date` facts, `sealBiscuit`, `inspectBiscuit`,
`Repr (BiscuitError _)`, `.datalog` → `403`, non-truncating `httpRequestFacts`, `maxSegments`
rejection (`400`), single-pass `biscuitSessionMiddleware` handoff, `WithinCharge` proofs,
and fixed-seed `Plausible` properties.
-/

namespace PolyFunServer.BiscuitTest

open LSpec PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Biscuit
open PolyFunServer.Api
open scoped PolyFunServer.Api.DSL

private structure TestClaims where
  user : String
  role : String
  tokenId : Nat
  deriving DecidableEq, Repr, Wire

private def checkEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) :
    IO Unit := do
  if actual != expected then
    throw (IO.userError s!"[{label}] expected {repr expected}, got {repr actual}")

private def expect (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"FAIL: {label}")

private def ioCase (label : String) (act : IO Unit) : Spec :=
  it label do
    match ← liftM (m := IO) act.toBaseIO with
    | .ok () => pure ()
    | .error err => fail (toString err)

private def flipByte (bs : ByteArray) (i : Nat) (mask : UInt8) : ByteArray :=
  if h : i < bs.size then bs.set i (bs[i] ^^^ mask) h else bs

private def verifyBasicAndRotation (kp1 : Biscuit.Crypto.KeyPair) (kr1 kr2 : BiscuitKeyRing)
    (cfg : BiscuitConfig) (tok1 : BiscuitToken) : IO Unit := do
  let pk1 := kr1.toPublicRing
  let pk2 := kr2.toPublicRing
  let codec := ByteCodec.binary TestClaims
  let claims : TestClaims := ⟨"alice", "admin", 42⟩
  checkEq "mint + verifyIO"
    (← verifyBiscuitIO BiscuitExtern.suite pk1 cfg codec tok1).toOption (some claims)
  expect "BiscuitToken text round-trip" ((BiscuitToken.ofText tok1.toText).toOption == some tok1)
  expect "TokenTextCodec round-trip"
    ((BiscuitToken.textCodec.ofText (BiscuitToken.textCodec.toText tok1)).toOption == some tok1)
  expect "rejects invalid base64url" (BiscuitToken.ofText "!!!not-base64!!!").toOption.isNone
  expect "rotate? rejects dup active keyId" (kr2.rotate? (some 2) kp1).isNone
  expect "rotate? rejects dup retired keyId" (kr2.rotate? (some 1) kp1).isNone
  expect "ofEntries? rejects dup keyId"
    (KeyRing.ofEntries? (some 1) pk1.activeKey [(some 1, pk2.activeKey)]).isNone
  let tok2 ← match ← mintBiscuit BiscuitExtern.suite kr2 cfg codec ⟨"bob", "user", 43⟩ with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: mintBiscuit after rotate failed")
  checkEq "rotated keyring verifies old keyId=1"
    (verifyBiscuit BiscuitExtern.suite pk2 cfg codec tok1).toOption (some claims)
  checkEq "rotated keyring verifies new keyId=2"
    (verifyBiscuit BiscuitExtern.suite pk2 cfg codec tok2).toOption (some ⟨"bob", "user", 43⟩)
  expect "old keyring rejects unknown keyId=2" <|
    match verifyBiscuit BiscuitExtern.suite pk1 cfg codec tok2 with
    | .error (.unknownRootKey (some 2)) => true | _ => false
  expect "pruned keyring rejects retired keyId=1" <|
    match verifyBiscuit BiscuitExtern.suite (pk2.prune (some 1)) cfg codec tok1 with
    | .error (.unknownRootKey (some 1)) => true | _ => false
  expect "Repr BiscuitError formats cleanly" <|
    !(reprStr (BiscuitError.unknownRootKey (E := DecodeError) (some 7))).isEmpty &&
      !(reprStr (BiscuitError.missingClaims (E := DecodeError))).isEmpty

private def verifyHardening (kp1 : Biscuit.Crypto.KeyPair) (kr1 : BiscuitKeyRing)
    (pk2 : BiscuitPublicKeyRing) (cfg : BiscuitConfig) (tok1 : BiscuitToken) : IO Unit := do
  let pk1 := kr1.toPublicRing
  let codec := ByteCodec.binary TestClaims
  let claims : TestClaims := ⟨"alice", "admin", 42⟩
  let badTail := flipByte tok1.bytes (tok1.bytes.size - 1) 0xff
  expect "tampered proof bytes rejected" <|
    match verifyBiscuit BiscuitExtern.suite pk2 cfg codec ⟨badTail⟩ with
    | .error (.auth _) => true | _ => false
  let badBlk0 := flipByte tok1.bytes 4 0x01
  expect "tampered block-0 bytes rejected" <|
    match verifyBiscuit BiscuitExtern.suite pk2 cfg codec ⟨badBlk0⟩ with
    | .error (.auth _) => true | _ => false
  for kw in ["allow", "check", "if", "bad); allow if true; ("] do
    expect s!"mintBiscuit rejects predicate '{kw}'" <|
      match ← mintBiscuit BiscuitExtern.suite kr1
          { cfg with claimsPredicate := kw } codec claims with
      | .error (.parse _) => true | _ => false
  for extra in
      [ "leaked({claims});"
      , "polyfun_claims(\"dup\");"
      , "polyfun_claims(\"spoof\") <- true;" ] do
    expect s!"mintBiscuit rejects extraAuthorityCode '{extra}'" <|
      match ← mintBiscuit BiscuitExtern.suite kr1 { cfg with extraAuthorityCode := extra }
          codec claims with
      | .error (.parse _) => true | _ => false
  let rawDupTok ← match ← Biscuit.createToken BiscuitExtern.suite kp1.secretKey
      "polyfun_claims({c}); polyfun_claims(\"extra\");"
      { terms := #[("c", .bytes (codec.encode claims))] } (rootKeyId := some 1) with
    | .ok t => pure ⟨t.toBytes⟩
    | .error _ => throw (IO.userError "FAIL: raw dup token mint failed")
  expect "verifyBiscuit rejects duplicate claims fact in block 0" <|
    match verifyBiscuit BiscuitExtern.suite pk1 { authorizerCode := "allow if true;" }
        codec rawDupTok with
    | .error .missingClaims => true | _ => false

private def verifyAttenuationAndSeal (pk1 pk2 : BiscuitPublicKeyRing)
    (cfg : BiscuitConfig) (tok1 : BiscuitToken) : IO Unit := do
  let codec := ByteCodec.binary TestClaims
  let claims : TestClaims := ⟨"alice", "admin", 42⟩
  let dateTok ← match ← attenuateDateExpiresAt pk2 tok1 1000 cfg with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: attenuateDateExpiresAt failed")
  checkEq "date attenuation allows before deadline"
    (← verifyBiscuitWithFactsIO BiscuitExtern.suite pk2 cfg codec dateTok
      [timeDateFact 900]).toOption (some claims)
  expect "date attenuation denies after deadline" <|
    match ← verifyBiscuitWithFactsIO BiscuitExtern.suite pk2 cfg codec dateTok
        [timeDateFact 1100] with
    | .error (.auth _) => true | _ => false
  let spoofed := codec.encode ⟨"eve", "superadmin", 999⟩
  let spoofTok ← match ← attenuateBiscuit BiscuitExtern.suite pk2 cfg tok1
      "polyfun_claims({fake});" { terms := #[("fake", .bytes spoofed)] } with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: spoof attenuate failed")
  checkEq "spoofed polyfun_claims in attenuation block ignored"
    (verifyBiscuit BiscuitExtern.suite pk2 cfg codec spoofTok).toOption (some claims)
  let sealedTok ← match ← sealBiscuit BiscuitExtern.suite pk1 cfg tok1 with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: sealBiscuit failed")
  expect "inspectBiscuit reports sealed token metadata" <|
    match inspectBiscuit BiscuitExtern.suite pk1 cfg codec sealedTok with
    | .ok info => info.isSealed && info.rootKeyId == some 1 && info.blockCount == 1
    | .error _ => false
  expect "verifyBiscuit rejects sealed token when allowSealed=false" <|
    match verifyBiscuit BiscuitExtern.suite pk1 { cfg with allowSealed := false }
        codec sealedTok with
    | .error (.auth _) => true | _ => false
  expect "attenuateBiscuit rejects sealed token" <|
    match ← attenuateBiscuit BiscuitExtern.suite pk1 cfg sealedTok "check if true;" with
    | .error (.auth _) => true | _ => false
  expect "verifyBiscuit rejects token exceeding decodeLimits" <|
    match verifyBiscuit BiscuitExtern.suite pk1
        { cfg with decodeLimits := { maxMessageSize := 8 } } codec tok1 with
    | .error (.auth (.decode _)) => true | _ => false
  expect "verifyBiscuit surfaces badPayload on claims decode failure" <|
    match verifyBiscuit BiscuitExtern.suite pk1 cfg (ByteCodec.binary Nat) tok1 with
    | .error (.badPayload _) => true | _ => false

private def verifyHttpPolicy (pk2 : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (tok1 : BiscuitToken) : IO Unit := do
  let epGet : Endpoint Unit :=
    "vault" :> Query "v" (Option Nat) :> "entries" :> Capture "id" String :> Get PlainText
  let epDel : Endpoint Unit := "vault" :> "entries" :> Capture "id" String :> Delete NoContent
  let vaultApi : ApiSpec Unit Unit := epGet :<|> epDel
  let innerCalls ← IO.mkRef 0
  let innerHandler : PFunctor.Handler IO (HttpWire HttpBody) :=
    ⟨fun _ ↦ do innerCalls.modify (· + 1); pure ⟨.ok, [], .empty⟩⟩
  let policyHandler := withBiscuitPolicy vaultApi pk2 cfg (inner := innerHandler)
  let rAnon ← policyHandler ⟨.get, ["vault", "entries", "42"], [], [], .empty, none⟩
  checkEq "unauthenticated passes through" (rAnon.status.toCode, ← innerCalls.get) (200, 1)
  let readOnlyTok ← match ← attenuateReadOnly pk2 tok1 cfg with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: readOnly attenuation failed")
  let rDup ← policyHandler ⟨.get, ["vault", "entries", "42"], [],
    [("authorization", "Bearer " ++ readOnlyTok.toText),
     ("Authorization", "Bearer " ++ readOnlyTok.toText)], .empty, none⟩
  checkEq "dup Authorization 401"
    (rDup.status.toCode, lookupHeader rDup.headers "x-auth-error") (401, some "bad_token")
  let rGet ← policyHandler ⟨.get, ["vault", "entries", "42"], [],
    [("authorization", "Bearer " ++ readOnlyTok.toText)], .empty, none⟩
  checkEq "read-only allows GET" (rGet.status.toCode, ← innerCalls.get) (200, 2)
  let rDel ← policyHandler ⟨.delete, ["vault", "entries", "42"], [],
    [("authorization", "Bearer " ++ readOnlyTok.toText)], .empty, none⟩
  checkEq "read-only denies DELETE"
    (rDel.status.toCode, lookupHeader rDel.headers "x-auth-error", ← innerCalls.get)
    (403, some "forbidden", 2)
  let datalogErrResp := biscuitErrorToHttpResponse {} (.auth (.datalog .tooManyFacts))
  checkEq ".datalog maps to 403"
    (datalogErrResp.status.toCode, lookupHeader datalogErrResp.headers "x-auth-error")
    (403, some "forbidden")
  let parseErrResp := biscuitErrorToHttpResponse {}
    (.auth (.parse { offset := 0, message := "bad" }))
  checkEq ".parse maps to 500 policy_error"
    (parseErrResp.status.toCode, lookupHeader parseErrResp.headers "x-auth-error")
    (500, some "policy_error")
  let longReq : HttpRequest HttpBody := ⟨.get, List.replicate 100 "seg", [], [], .empty, none⟩
  checkEq "httpRequestFacts no truncation"
    ((httpRequestFacts longReq).filter (·.predicate == "http_segment") |>.length) 100
  let rTooLong ← policyHandler longReq
  checkEq "maxSegments rejects 400" (rTooLong.status.toCode, ← innerCalls.get) (400, 2)
  let bigTok := String.ofList (List.replicate (defaultMaxBiscuitTextBytes + 1) 'a')
  let rBigTok ← policyHandler ⟨.get, ["vault", "entries", "42"], [],
    [("authorization", "Bearer " ++ bigTok)], .empty, none⟩
  checkEq "oversized bearer rejected 401"
    (rBigTok.status.toCode, lookupHeader rBigTok.headers "x-auth-error") (401, some "bad_token")

private def verifyRouteFacts (pk2 : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (scopedTok : BiscuitToken) : IO Unit := do
  let epGet : Endpoint Unit :=
    "vault" :> Query "v" (Option Nat) :> "entries" :> Capture "id" String :> Get PlainText
  let epAlt : Endpoint Unit :=
    "vault" :> "entries" :> Capture "entryId" String :> Get PlainText
  let vaultApi : ApiSpec Unit Unit := .ep epGet
  let ambigApi : ApiSpec Unit Unit := epGet :<|> epAlt
  let req42 : HttpRequest HttpBody := ⟨.get, ["vault", "entries", "42"], [], [], .empty, none⟩
  let facts := apiRouteFacts vaultApi req42
  expect "apiRouteFacts emits template and resource_id" <|
    facts.any (fun f ↦ f.predicate == "route_template" &&
        f.args == [.str "/vault/entries/:id"]) &&
      facts.any (fun f ↦ f.predicate == "resource_id" && f.args == [.str "42"])
  expect "apiRouteFacts empty on ambiguous route" (apiRouteFacts ambigApi req42).isEmpty
  expect "extractCaptures rejects short path and mismatch" <|
    (PathPattern.extractCaptures (RequestParts.pathPattern epGet.parts) ["vault"]).isNone &&
      (PathPattern.extractCaptures (RequestParts.pathPattern epGet.parts)
        ["other", "entries", "42"]).isNone
  let inner : PFunctor.Handler IO (HttpWire HttpBody) := ⟨fun _ ↦ pure ⟨.ok, [], .empty⟩⟩
  let h := withBiscuitPolicy vaultApi pk2 cfg (inner := inner)
  let hdr := [("authorization", "Bearer " ++ scopedTok.toText)]
  checkEq "scoped allows id=42"
    (← h ⟨.get, ["vault", "entries", "42"], [], hdr, .empty, none⟩).status.toCode 200
  checkEq "scoped denies id=99"
    (← h ⟨.get, ["vault", "entries", "99"], [], hdr, .empty, none⟩).status.toCode 403
  let rInj ← h ⟨.get, ["vault", "entries", "42\"); allow if true; (\""], [], hdr, .empty, none⟩
  checkEq "scoped denies injection" rInj.status.toCode 403

private def verifySinglePassSession (kr2 : BiscuitKeyRing) (cfg : BiscuitConfig) : IO Unit := do
  let pk2 := kr2.toPublicRing
  let hIssue : PFunctor.Handler IO (IssueE String Nat BiscuitSessionToken) :=
    biscuitSessionIssueHandler (S := String) (Id := Nat) (Time := Nat) kr2 cfg (pure 7)
  let hVerify : PFunctor.Handler IO
      (VerifyE String Nat Nat BiscuitSessionToken (BiscuitError DecodeError)) :=
    biscuitSessionVerifyHandler (S := String) (Id := Nat) (Time := Nat) cfg
  let mintedTok ← hIssue ("active", some 12345)
  expect "biscuitSessionVerifyHandler fails closed on .minted" <|
    match ← hVerify mintedTok with | .error .missingClaims => true | _ => false
  let ep : Endpoint String := "ping" :> Get PlainText
  let pingApi : ApiSpec String String := .ep ep
  let verifyCalls ← IO.mkRef 0
  let vRaw := biscuitVerifyHandler pingApi pk2 cfg
  let countedVerify : PFunctor.Handler IO BiscuitVerifyE :=
    ⟨fun p ↦ do verifyCalls.modify (· + 1); vRaw p⟩
  let stateless : PFunctor.Handler IO BiscuitAuthWire :=
    ⟨fun env ↦ do
      match env.token with
      | some tok =>
        match ← hVerify tok with
        | .ok c => pure (.ok ⟨⟨.ok, [], .raw "text/plain" c.state.toUTF8⟩, none⟩)
        | .error _ => pure (.error (.badToken .missingClaims))
      | none => pure (.error (.requestError .unauthorized))⟩
  let singlePass :=
    (biscuitSessionMiddleware pingApi).wrap (PFunctor.Handler.sum countedVerify stateless)
  let resp ← singlePass ⟨.get, ["ping"], [],
    [("authorization", "Bearer " ++ mintedTok.toBiscuitToken.toText)], .empty, none⟩
  checkEq "single-pass verifies once and returns 200"
    (resp.status.toCode, ← verifyCalls.get) (200, 1)
  let verifiedOk ← authorizeBiscuitIO (E := DecodeError)
    BiscuitExtern.suite pk2 cfg mintedTok.toBiscuitToken
  let hVerifyOther : PFunctor.Handler IO
      (VerifyE String Nat Nat BiscuitSessionToken (BiscuitError DecodeError)) :=
    biscuitSessionVerifyHandler (S := String) (Id := Nat) (Time := Nat)
      { cfg with claimsPredicate := "other_claims" }
  let mismatchOk ← match verifiedOk with
    | .ok v =>
      match ← hVerifyOther (.verified v) with | .error .missingClaims => pure true | _ => pure false
    | .error _ => pure false
  expect "biscuitSessionVerifyHandler fails closed on claimsPredicate mismatch" mismatchOk

example (bearerCfg : BearerConfig) (maxSegs maxTok : Nat) :
    (biscuitPolicyMiddleware bearerCfg maxSegs maxTok).WithinCharge
      (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (fun _ ↦ 1) :=
  biscuitPolicyMiddleware_withinCharge bearerCfg maxSegs maxTok 1 0

example {S : Type} (api : ApiSpec S S) (bearerCfg : BearerConfig) (maxSegs maxTok : Nat) :
    (biscuitSessionMiddleware api bearerCfg maxSegs maxTok).WithinCharge
      (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (fun _ ↦ 1) :=
  biscuitSessionMiddleware_withinCharge api bearerCfg maxSegs maxTok 1 0

example {S : Type} (api : ApiSpec S S) (bearerCfg : BearerConfig) (maxSegs maxTok : Nat) :
    (biscuitSessionMiddleware api bearerCfg maxSegs maxTok).WithinCharge
      (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 1) :=
  biscuitSessionMiddleware_withinCharge api bearerCfg maxSegs maxTok 0 1

private inductive DocTestState : Type
  | guest | reader (user : String)
  deriving DecidableEq, Repr, Wire

private def docTestApi : ApiSpec DocTestState DocTestState :=
  ApiSpec.focusBorrow (fun | .reader u => some u | _ => none) (.ep ("doc" :> Get String))

private def verifyBiscuitSessionAuth (kr : BiscuitKeyRing) (cfg : BiscuitConfig) : IO Unit := do
  let tightMw := biscuitPolicyMiddleware { maxTokenBytes? := some 8 } 64 8192
  let req11 : HttpRequest HttpBody :=
    ⟨.get, ["doc"], [], [("authorization", "Bearer 12345678901")], .empty, none⟩
  let innerH : PFunctor.Handler Id (BiscuitVerifyE + HttpWire HttpBody) :=
    PFunctor.Handler.sum ⟨fun _ ↦ .error (.unknownRootKey none)⟩ ⟨fun _ ↦ ⟨.ok, [], .empty⟩⟩
  let rTight : HttpResponse HttpBody := (tightMw.wrap innerH) req11
  checkEq "effectiveMaxTokenBytes honors stricter bearer cap" rTight.status.toCode 401
  let pruned ← IO.mkRef (0 : Nat)
  let baseNs ← NullifierStore.mkConcurrentRef (Time := Nat)
  let ns : NullifierStore IO Nat Nat :=
    { baseNs with pruneExpired := fun t ↦ do pruned.modify (· + 1); pure t }
  let svc : VerifiedServiceSpec DocTestState := { init := .guest, sessionApi := docTestApi }
  let auth := SessionAuth.biscuit (svc := svc) (TokenPolicy.constTtl 60) kr ns cfg
  auth.onStartup
  checkEq "SessionAuth.biscuit onStartup invokes pruneExpired" (← pruned.get) 1
  let _vAuth := SessionAuth.biscuitVerifier (svc := svc) (TokenPolicy.constTtl 60)
    kr.toPublicRing ns.nullifierCheck cfg
  expect "SessionAuth.biscuitVerifier default AllBorrow compiles on String state" true

/-- Build the `LSpec` suite for `PolyFunServer.Biscuit` from freshly minted test tokens. -/
private def buildSpec (kp1 : Biscuit.Crypto.KeyPair) (kr1 kr2 : BiscuitKeyRing)
    (cfg : BiscuitConfig) (tok1 scopedTok : BiscuitToken) : Spec :=
  describe "PolyFunServer.Biscuit" do
    ioCase "mints, verifies, rotates, and prunes Ed25519 key rings"
      (verifyBasicAndRotation kp1 kr1 kr2 cfg tok1)
    ioCase "rejects tampering, reserved keywords, and duplicate/spoofed claims"
      (verifyHardening kp1 kr1 kr2.toPublicRing cfg tok1)
    ioCase "supports date attenuation, sealing, inspection, and decode limits"
      (verifyAttenuationAndSeal kr1.toPublicRing kr2.toPublicRing cfg tok1)
    ioCase "enforces HTTP policy middleware, segment caps, and token size limits"
      (verifyHttpPolicy kr2.toPublicRing cfg tok1)
    ioCase "emits route/resource facts and denies injection strings"
      (verifyRouteFacts kr2.toPublicRing cfg scopedTok)
    ioCase "hands off verified claims in single-pass session middleware"
      (verifySinglePassSession kr2 cfg)
    ioCase "enforces min token cap, NullifierStore startup pruning, and default AllBorrow"
      (verifyBiscuitSessionAuth kr2 cfg)
    Property.spec kr2.toPublicRing cfg (ByteCodec.binary TestClaims) scopedTok

/-- Run all live Biscuit backend, middleware, and property tests. -/
def runMain (args : List String) : IO UInt32 := do
  let kp1 ← genEd25519KeyPair
  let kp2 ← genEd25519KeyPair
  let kr1 := KeyRing.single (some 1) kp1
  let kr2 ← match kr1.rotate? (some 2) kp2 with
    | some r => pure r
    | none => throw (IO.userError "FAIL: rotate? rejected distinct keyId")
  let cfg : BiscuitConfig :=
    { extraAuthorityCode := "resource(\"vault\");"
      authorizerCode := "allow if true;" }
  let tok1 ← match ← mintBiscuit BiscuitExtern.suite kr1 cfg
      (ByteCodec.binary TestClaims) ⟨"alice", "admin", 42⟩ with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: mintBiscuit failed")
  let scopedTok ← match ← attenuateBiscuit BiscuitExtern.suite kr2.toPublicRing cfg tok1
      "check if route_template(\"/vault/entries/:id\"); check if resource_id(\"42\");" {} with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: scoped attenuation failed")
  LSpec.lspecMain (buildSpec kp1 kr1 kr2 cfg tok1 scopedTok) args

end PolyFunServer.BiscuitTest

/-- Test executable entrypoint. -/
def main (args : List String) : IO UInt32 :=
  PolyFunServer.BiscuitTest.runMain args
