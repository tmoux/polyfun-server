import PolyFunServer.Biscuit
import PolyFunServer.Auth

/-!
# Live Ed25519 Biscuit token backend tests

Exercises `PolyFunServer.Biscuit` with real cryptographic Ed25519 signatures via
`BiscuitExtern.suite`:
1. Mint + verify round-trip using kernel-verified `ByteCodec.binary` and `BiscuitPublicKeyRing`.
2. `BiscuitToken.ofText` / `toText` / `TokenTextCodec.biscuitToken` round-trips and invalid input.
3. Native `rootKeyId` key rotation, `rotate?` duplicate rejection, and `prune`.
4. Offline attenuation using only `BiscuitPublicKeyRing` (checks allow/deny).
5. Tampered bytes (block 0 and trailing proof) rejected.
6. Authority-fact spoofing from attenuation blocks ignored.
7. Hardening checks: duplicate/wrong-arity `polyfun_claims` in block 0, invalid
   `claimsPredicate`, `{claims}` leakage in `extraAuthorityCode`, `decodeLimits` size cap,
   `badPayload`, and sealed tokens with `allowSealed := false` / `attenuateBiscuit`.
8. `biscuitIssueHandler` + `biscuitVerifyHandler` (public-key-only) round-trip.
9. Per-request HTTP and `ApiSpec` route facts with offline attenuation, unauthenticated
   pass-through, duplicate `Authorization` rejection, injection resistance, and
   `extractEndpointCaptures` soundness.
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

private def genEd25519 : IO Biscuit.Crypto.KeyPair := do
  match ← BiscuitExtern.suite.keygen .ed25519 with
  | .ok kp => pure kp
  | .error _ => throw (IO.userError "FAIL: Ed25519 keygen failed")

private def runHttpPolicyTests (pk2 : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (tok1 : BiscuitToken) : IO Unit := do
  let epGet : Endpoint Unit :=
    "vault" :> QueryParam "v" Nat :> "entries" :> Capture "id" String :> Get PlainText
  let epDel : Endpoint Unit :=
    "vault" :> "entries" :> Capture "id" String :> DeleteNoContent
  let vaultApi : ApiSpec Unit Unit := epGet :<|> epDel
  let innerCalls ← IO.mkRef 0
  let innerHandler : PFunctor.Handler IO (HttpWire HttpBody) :=
    ⟨fun _ ↦ do
      innerCalls.modify (· + 1)
      pure ⟨.ok, [], .empty⟩⟩
  let policyHandler :=
    biscuitRequestPolicyMiddleware vaultApi pk2 cfg (inner := innerHandler)
  -- Unauthenticated request passes straight through.
  let rAnon ← policyHandler ⟨.get, ["vault", "entries", "42"], [], [], .empty, none⟩
  expect "unauthenticated request passes through"
    (rAnon.status.toCode == 200 && (← innerCalls.get) == 1)
  let readOnlyTok ← match ← attenuateBiscuit BiscuitExtern.suite pk2 cfg tok1
      "check if operation(\"read\");" with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: readOnly attenuation failed")
  -- Duplicate Authorization header rejected with 401 bad_token.
  let rDup ← policyHandler
    ⟨.get, ["vault", "entries", "42"], [],
      [("authorization", "Bearer " ++ readOnlyTok.toText),
       ("Authorization", "Bearer " ++ readOnlyTok.toText)], .empty, none⟩
  expect "duplicate Authorization header rejected (401)"
    (rDup.status.toCode == 401 && lookupHeader rDup.headers "x-auth-error" == some "bad_token" &&
      (← innerCalls.get) == 1)
  let rGet ← policyHandler
    ⟨.get, ["vault", "entries", "42"], [],
      [("authorization", "Bearer " ++ readOnlyTok.toText)], .empty, none⟩
  expect "read-only attenuated token allows GET /vault/entries/42"
    (rGet.status.toCode == 200 && (← innerCalls.get) == 2)
  let rDel ← policyHandler
    ⟨.delete, ["vault", "entries", "42"], [],
      [("authorization", "Bearer " ++ readOnlyTok.toText)], .empty, none⟩
  expect "read-only attenuated token denies DELETE without calling inner"
    (rDel.status.toCode == 403 &&
      lookupHeader rDel.headers "x-auth-error" == some "forbidden" &&
      (← innerCalls.get) == 2)
  let scopedTok ← match ← attenuateBiscuit BiscuitExtern.suite pk2 cfg tok1
      "check if route_template(\"/vault/entries/:id\"); check if resource_id(\"42\");" with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: resource-scoped attenuation failed")
  let rScopedOk ← policyHandler
    ⟨.get, ["vault", "entries", "42"], [],
      [("authorization", "Bearer " ++ scopedTok.toText)], .empty, none⟩
  let rScopedDeny ← policyHandler
    ⟨.get, ["vault", "entries", "99"], [],
      [("authorization", "Bearer " ++ scopedTok.toText)], .empty, none⟩
  expect "resource-scoped token allows id=42 (with interleaved QueryParam)"
    (rScopedOk.status.toCode == 200 && (← innerCalls.get) == 3)
  expect "resource-scoped token denies id=99 without calling inner"
    (rScopedDeny.status.toCode == 403 &&
      lookupHeader rScopedDeny.headers "x-auth-error" == some "forbidden" &&
      (← innerCalls.get) == 3)
  -- Injection attempt in URL segment is stored literally as Term.string and never bypasses policy
  let rInject ← policyHandler
    ⟨.get, ["vault", "entries", "\"); allow if true; //"], [],
      [("authorization", "Bearer " ++ scopedTok.toText)], .empty, none⟩
  expect "Datalog injection payload in URL segment denied safely"
    (rInject.status.toCode == 403 &&
      lookupHeader rInject.headers "x-auth-error" == some "forbidden" &&
      (← innerCalls.get) == 3)
  -- Standalone `extractEndpointCaptures` rejects mismatched literals and short paths.
  expect "extractEndpointCaptures rejects mismatched literal"
    (extractEndpointCaptures [.lit "a", Capture "id" String] ["b", "1"] == none)
  expect "extractEndpointCaptures rejects short path"
    (extractEndpointCaptures [.lit "a", Capture "id" String, CaptureAll "rest" String] ["a"] ==
      none)
  -- `httpRequestFacts` bounds `http_segment` emission by `maxSegments`.
  let longReq : HttpRequest HttpBody :=
    ⟨.get, List.replicate 100 "seg", [], [], .empty, none⟩
  let segCount := (httpRequestFacts longReq 10).filter (·.predicate == "http_segment") |>.length
  expect "httpRequestFacts respects maxSegments cap" (segCount == 10)

/-- Run all live Biscuit backend integration tests. -/
def main : IO UInt32 := do
  IO.println "Running PolyFunServer.Biscuit live Ed25519 tests..."
  let kp1 ← genEd25519
  let kp2 ← genEd25519
  let kr1 := BiscuitKeyRing.single kp1 (some 1)
  let kr2 ← match kr1.rotate? (some 2) kp2 with
    | some r => pure r
    | none => throw (IO.userError "FAIL: rotate? rejected distinct keyId")
  let pk1 := kr1.toPublicKeyRing
  let pk2 := kr2.toPublicKeyRing
  let codec := ByteCodec.binary TestClaims
  let cfg : BiscuitConfig := {
    extraAuthorityCode := "resource(\"vault\");"
    authorizerCode := "allow if true;"
  }
  let claims : TestClaims := ⟨"alice", "admin", 42⟩
  -- 1. Mint + verify round-trip (public-key-only ring)
  let tok1 ← match ← mintBiscuit BiscuitExtern.suite kr1 cfg codec claims with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: mintBiscuit failed")
  expect "mint + verify round-trip"
    (match verifyBiscuit BiscuitExtern.suite pk1 cfg codec tok1 with
     | .ok c => c == claims
     | .error _ => false)
  -- 2. Base64url text encoding & TokenTextCodec round-trips + invalid input
  expect "BiscuitToken text round-trip"
    ((BiscuitToken.ofText tok1.toText).toOption == some tok1)
  expect "TokenTextCodec.biscuitToken round-trip"
    ((TokenTextCodec.biscuitToken.ofText (TokenTextCodec.biscuitToken.toText tok1)).toOption ==
      some tok1)
  expect "BiscuitToken.ofText rejects invalid base64url"
    (match BiscuitToken.ofText "!!!not-base64!!!" with
     | .error _ => true
     | .ok _ => false)
  -- 3. Native rootKeyId key rotation, duplicate rejection, and prune
  expect "rotate? rejects duplicate active keyId"
    (kr2.rotate? (some 2) kp1 |>.isNone)
  expect "rotate? rejects duplicate retired keyId"
    (kr2.rotate? (some 1) kp1 |>.isNone)
  let tok2 ← match ← mintBiscuit BiscuitExtern.suite kr2 cfg codec ⟨"bob", "user", 43⟩ with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: mintBiscuit after rotate failed")
  expect "rotated keyring verifies old keyId=1 token"
    (match verifyBiscuit BiscuitExtern.suite pk2 cfg codec tok1 with
     | .ok c => c == claims
     | .error _ => false)
  expect "rotated keyring verifies new keyId=2 token"
    (match verifyBiscuit BiscuitExtern.suite pk2 cfg codec tok2 with
     | .ok c => c == ⟨"bob", "user", 43⟩
     | .error _ => false)
  expect "old keyring rejects unknown keyId=2 token"
    (match verifyBiscuit BiscuitExtern.suite pk1 cfg codec tok2 with
     | .error (.unknownRootKey (some 2)) => true
     | _ => false)
  let pruned := pk2.prune (some 1)
  expect "pruned keyring rejects retired keyId=1 token"
    (match verifyBiscuit BiscuitExtern.suite pruned cfg codec tok1 with
     | .error (.unknownRootKey (some 1)) => true
     | _ => false)
  -- 4. Offline attenuation using only BiscuitPublicKeyRing
  let attTok ← match ← attenuateBiscuit BiscuitExtern.suite pk2 cfg tok1
      "check if operation(\"read\");" with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: attenuateBiscuit failed")
  let readCfg : BiscuitConfig :=
    { cfg with authorizerCode := "operation(\"read\"); allow if true;" }
  let writeCfg : BiscuitConfig :=
    { cfg with authorizerCode := "operation(\"write\"); allow if true;" }
  expect "attenuated token allows operation(read)"
    (match verifyBiscuit BiscuitExtern.suite pk2 readCfg codec attTok with
     | .ok c => c == claims
     | .error _ => false)
  expect "attenuated token denies operation(write)"
    (match verifyBiscuit BiscuitExtern.suite pk2 writeCfg codec attTok with
     | .error (.biscuit _) => true
     | _ => false)
  -- 5. Tampered bytes rejected (both proof tail and authority block region)
  let lastIdx := tok1.bytes.size - 1
  let tamperedTail := tok1.bytes.set! lastIdx (tok1.bytes.get! lastIdx ^^^ 0xff)
  expect "tampered proof bytes rejected"
    (match verifyBiscuit BiscuitExtern.suite pk2 cfg codec ⟨tamperedTail⟩ with
     | .error (.biscuit _) => true
     | _ => false)
  let tamperedBlock0 := tok1.bytes.set! 4 (tok1.bytes.get! 4 ^^^ 0x01)
  expect "tampered block-0 bytes rejected"
    (match verifyBiscuit BiscuitExtern.suite pk2 cfg codec ⟨tamperedBlock0⟩ with
     | .error (.biscuit _) => true
     | _ => false)
  -- 6. Claim spoofing from an attenuation block is ignored (only authority block 0 trusted)
  let spoofedBytes := codec.encode ⟨"eve", "superadmin", 999⟩
  let spoofParams : Biscuit.Datalog.Parser.Params := { terms := #[("fake", .bytes spoofedBytes)] }
  let spoofTok ← match ← attenuateBiscuit BiscuitExtern.suite pk2 cfg tok1
      "polyfun_claims({fake});" spoofParams with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: attenuateBiscuit spoof failed")
  expect "spoofed polyfun_claims in attenuation block ignored"
    (match verifyBiscuit BiscuitExtern.suite pk2 cfg codec spoofTok with
     | .ok c => c == claims
     | .error _ => false)
  -- 7. Hardening checks
  let badPredCfg : BiscuitConfig := { cfg with claimsPredicate := "bad); allow if true; (" }
  expect "mintBiscuit rejects invalid claimsPredicate"
    (match ← mintBiscuit BiscuitExtern.suite kr1 badPredCfg codec claims with
     | .error (.parse _) => true
     | _ => false)
  let leakCfg : BiscuitConfig := { cfg with extraAuthorityCode := "leaked({claims});" }
  expect "mintBiscuit blocks {claims} reference in extraAuthorityCode"
    (match ← mintBiscuit BiscuitExtern.suite kr1 leakCfg codec claims with
     | .error (.parse _) => true
     | _ => false)
  let dupCfg : BiscuitConfig := { cfg with extraAuthorityCode := "polyfun_claims(\"dup\");" }
  expect "mintBiscuit rejects duplicate claimsPredicate fact in extraAuthorityCode"
    (match ← mintBiscuit BiscuitExtern.suite kr1 dupCfg codec claims with
     | .error (.parse _) => true
     | _ => false)
  -- Direct malformed/wrong-arity block-0 claims fact rejected by verifyBiscuit
  let rawDupTok ← match ← Biscuit.createToken BiscuitExtern.suite kp1.secretKey
      "polyfun_claims({c}); polyfun_claims(\"extra\");"
      { terms := #[("c", .bytes (codec.encode claims))] } (rootKeyId := some 1) with
    | .ok t => pure ⟨t.toBytes⟩
    | .error _ => throw (IO.userError "FAIL: raw dup token mint failed")
  expect "verifyBiscuit rejects wrong-arity/extra claims fact in block 0"
    (match verifyBiscuit BiscuitExtern.suite pk1 { authorizerCode := "allow if true;" }
        codec rawDupTok with
     | .error .missingClaims => true
     | _ => false)
  -- Tight decodeLimits size cap
  let tinyCfg : BiscuitConfig := { cfg with decodeLimits := { maxMessageSize := 8 } }
  expect "verifyBiscuit rejects token exceeding decodeLimits"
    (match verifyBiscuit BiscuitExtern.suite pk1 tinyCfg codec tok1 with
     | .error (.biscuit (.decode _)) => true
     | _ => false)
  -- badPayload when codec rejects valid authority claims bytes
  let wrongCodec := ByteCodec.binary Nat
  expect "verifyBiscuit surfaces badPayload on claims decode failure"
    (match verifyBiscuit BiscuitExtern.suite pk1 cfg wrongCodec tok1 with
     | .error (.badPayload _) => true
     | _ => false)
  -- Sealed token rejected when allowSealed := false and by attenuateBiscuit
  let parsed1 ← match Biscuit.parseToken BiscuitExtern.suite kp1.publicKey tok1.bytes with
    | .ok t => pure t
    | .error _ => throw (IO.userError "FAIL: parseToken failed")
  let sealedTok ← match ← Biscuit.sealToken BiscuitExtern.suite parsed1 with
    | .ok t => pure ⟨t.toBytes⟩
    | .error _ => throw (IO.userError "FAIL: sealToken failed")
  let noSealCfg : BiscuitConfig := { cfg with allowSealed := false }
  expect "verifyBiscuit rejects sealed token when allowSealed=false"
    (match verifyBiscuit BiscuitExtern.suite pk1 noSealCfg codec sealedTok with
     | .error (.biscuit _) => true
     | _ => false)
  expect "attenuateBiscuit rejects sealed token"
    (match ← attenuateBiscuit BiscuitExtern.suite pk1 cfg sealedTok "check if true;" with
     | .error (.biscuit _) => true
     | _ => false)
  -- 8. Verify IO Auth handlers plug in cleanly (verify takes public-key ring only)
  let hIssue : PFunctor.Handler IO (IssueE String Nat BiscuitToken) :=
    biscuitIssueHandler (S := String) (Id := Nat) (Time := Nat) kr2 cfg (pure 7)
  let hVerify : PFunctor.Handler IO
      (VerifyE String Nat Nat BiscuitToken (BiscuitError DecodeError)) :=
    biscuitVerifyHandler (S := String) (Id := Nat) (Time := Nat) pk2 cfg
  let issuedTok ← hIssue ("active", some 12345)
  let verified ← hVerify issuedTok
  expect "biscuitIssueHandler + biscuitVerifyHandler round-trip"
    (match verified with
     | .ok c => c.state == "active" && c.id == 7 && c.exp == some 12345
     | .error _ => false)
  -- 9. Per-request HTTP and ApiSpec route facts with offline attenuation
  runHttpPolicyTests pk2 cfg tok1
  IO.println "All PolyFunServer.Biscuit live Ed25519 tests passed!"
  return 0
