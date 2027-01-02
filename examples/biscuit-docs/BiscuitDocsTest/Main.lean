import LSpec
import BiscuitDocs
import PolyFunServer.Api.Introspect
import BiscuitDocsTest.CliE2E

/-! # End-to-end live TCP, in-memory `testClient`, SQLite, and Biscuit tests for `BiscuitDocs`. -/

namespace BiscuitDocsTest

open LSpec PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Api PolyFunServer.Http
open PolyFunServer.Auth PolyFunServer.Biscuit BiscuitDocs

private abbrev DocShareClient : Type := DocShareService.Client BiscuitToken

private def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"FAIL: {label}")

private def bnd {lo hi : Nat} (s : String) : IO (BoundedString lo hi) :=
  match BoundedString.ofString? s with
  | some v => pure v
  | none => throw (IO.userError s!"FAIL: string length out of bounds [{lo}, {hi}]: {reprStr s}")

private def ioCase (label : String) (act : IO Unit) : Spec :=
  it label do
    match ← liftM (m := IO) act.toBaseIO with
    | .ok () => pure ()
    | .error err => fail (toString err)

private def serverPort (srv : Std.Http.Server) : IO UInt16 :=
  match srv.localAddr with
  | some addr => pure addr.port
  | none => throw (IO.userError "FAIL: server has no bound localAddr")

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length ≥ 2

private def rawBearerReq (port : UInt16) (method : Std.Http.Method) (path : List String)
    (tok? : Option BiscuitToken) (body : HttpBody := .empty) : IO (HttpResponse HttpBody) := do
  let headers := tok?.elim [] fun tok ↦ [("authorization", s!"Bearer {tok.toText}")]
  match ← sendHttpRequest (ClientConfig.loopback port) ⟨method, path, [], headers, body, none⟩ with
  | .ok resp => pure resp
  | .error e => throw (IO.userError s!"raw HTTP request failed: {reprStr e}")

private def unwrapStr {α : Type} (label : String) (r : Except String α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"FAIL ({label}): {e}")

private def cleanupDbs (tmpBase : String) : IO Unit := do
  for suffix in ["", "-wal", "-shm"] do
    for stem in [s!"{tmpBase}.db", s!"{tmpBase}-rate.db", s!"{tmpBase}-mem.db"] do
      let p : System.FilePath := s!"{stem}{suffix}"
      try if ← p.pathExists then IO.FS.removeFile p catch _ => pure ()

private def verifyAttenuation (port : UInt16) (pkRing : BiscuitPublicKeyRing)
    (aliceTok : BiscuitToken) (docAId docBId : Nat) (nowRef : IO.Ref Nat) : IO Unit := do
  let roTok ← unwrapStr "attenuateDocShareReadOnly"
    (← BiscuitDocs.attenuateDocShareReadOnly pkRing aliceTok)
  let roInfo ← unwrapStr "inspect roTok" (inspectBiscuitToken pkRing roTok)
  check "offline attenuation increments blockCount to 2" (roInfo.blockCount == 2)
  let roList ← rawBearerReq port .get ["docs"] (some roTok)
  let roGet ← rawBearerReq port .get ["docs", toString docAId] (some roTok)
  let roPost ← rawBearerReq port .post ["docs"] (some roTok)
    (.json (WireCodec.encodeJson (CreateDocReq.mk (← bnd "No") (← bnd "Denied"))))
  let roLogout ← rawBearerReq port .post ["auth", "logout"] (some roTok)
  check "read-only token allows GET" (roList.status.toCode == 200 && roGet.status.toCode == 200)
  check "read-only token denies POST/logout (403)"
    (roPost.status.toCode == 403 && roLogout.status.toCode == 403 &&
     lookupHeader roLogout.headers "x-auth-error" == some "forbidden")
  let afterDenied ← rawBearerReq port .post ["docs"] (some aliceTok)
    (.json (WireCodec.encodeJson (CreateDocReq.mk (← bnd "StillAlive") (← bnd "yes"))))
  check "denied logout did not burn parent nullifier" (afterDenied.status.toCode == 201)
  let docTok ← unwrapStr "attenuateDocId" (← attenuateDocId pkRing roTok docAId)
  let rDocA ← rawBearerReq port .get ["docs", toString docAId] (some docTok)
  let rDocB ← rawBearerReq port .get ["docs", toString docBId] (some docTok)
  let rList ← rawBearerReq port .get ["docs"] (some docTok)
  let rInj ← rawBearerReq port .get ["docs", "\"); allow if true; //"] (some docTok)
  check "doc-scoped read-only allows only GET /docs/docA"
    (rDocA.status.toCode == 200 && rDocB.status.toCode == 403 && rList.status.toCode == 403)
  check "Datalog injection payload denied (403)" (rInj.status.toCode == 403)
  let expTok ← unwrapStr "attenuateDocShareExpiresAt"
    (← BiscuitDocs.attenuateDocShareExpiresAt pkRing roTok 1700000060)
  nowRef.set 1700000050
  let rBefore ← rawBearerReq port .get ["docs", toString docAId] (some expTok)
  nowRef.set 1700000061
  let rAfter ← rawBearerReq port .get ["docs", toString docAId] (some expTok)
  nowRef.set 1700000000
  check "time-bounded attenuation honors clock"
    (rBefore.status.toCode == 200 && rAfter.status.toCode == 403)
  let sealedTok ← unwrapStr "sealBiscuitToken" (← sealBiscuitToken pkRing docTok)
  let sealedInfo ← unwrapStr "inspect sealedTok" (inspectBiscuitToken pkRing sealedTok)
  let rSealed ← rawBearerReq port .get ["docs", toString docAId] (some sealedTok)
  let attSealed ← BiscuitDocs.attenuateDocShareReadOnly pkRing sealedTok
  check "sealed token accepted and rejects further attenuation"
    (sealedInfo.isSealed && rSealed.status.toCode == 200 &&
     (match attSealed with | .error _ => true | .ok _ => false))

private def verifyPublicAndAuth (port : UInt16) (c : DocShareClient)
    (expectedPk : _root_.Biscuit.Crypto.PublicKey) :
    IO (BiscuitPublicKeyRing × BiscuitToken × BiscuitToken) := do
  let healthResp ← rawBearerReq port .get ["health"] none
  check "GET /health 200 + security headers"
    (healthResp.status.toCode == 200 &&
     (lookupHeader healthResp.headers "x-content-type-options").isSome)
  let pkResp ← match ← c.publicKeys with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"publicKeys failed: {reprStr e}")
  let pkRing ← unwrapStr "ofPublicKeyRingResp" (ofPublicKeyRingResp pkResp)
  check "public-keys publishes active rootKeyId=1"
    (pkRing.activeKid == some 1 && pkRing.activeKey == expectedPk)
  check "invalid username -> invalidInput" <|
    match ← c.register ⟨← bnd "bad user", ← bnd "pw123"⟩ with
    | .ok (.error (.invalidInput _)) => true | _ => false
  check "register alice -> member" <|
    match ← c.register ⟨← bnd "alice", ← bnd "alice-pass!"⟩ with
    | .ok (.ok r) => r.userId == "alice" && r.role == .member | _ => false
  check "duplicate register -> userExists" <|
    match ← c.register ⟨← bnd "alice", ← bnd "alice-pass!"⟩ with
    | .ok (.error .userExists) => true | _ => false
  let _ ← c.register ⟨← bnd "bob", ← bnd "bob-pass!"⟩
  check "unauthenticated GET /docs -> 401"
    ((← rawBearerReq port .get ["docs"] none).status.toCode == 401)
  check "bad password -> invalidCredentials" <|
    match ← c.auth.login none ⟨← bnd "alice", ← bnd "wrong"⟩ with
    | .ok (.error .invalidCredentials, _) => true | _ => false
  let aliceTok ← match ← c.auth.login none ⟨← bnd "alice", ← bnd "alice-pass!"⟩ with
    | .ok (.ok r, t) =>
      check "login alice returns member role" (r.userId == "alice" && r.role == .member); pure t
    | .ok (.error e, _) => throw (IO.userError s!"login alice error: {reprStr e}")
    | .error e => throw (IO.userError s!"login alice transport error: {reprStr e}")
  let bobTok ← match ← c.auth.login none ⟨← bnd "bob", ← bnd "bob-pass!"⟩ with
    | .ok (.ok _, t) => pure t
    | .ok (.error e, _) => throw (IO.userError s!"login bob error: {reprStr e}")
    | .error e => throw (IO.userError s!"login bob transport error: {reprStr e}")
  let info ← unwrapStr "inspectBiscuitToken" (inspectBiscuitToken pkRing aliceTok)
  check "offline inspect sees rootKeyId=1, 1 block, unsealed, active alice"
    (info.rootKeyId == some 1 && info.blockCount == 1 && !info.isSealed &&
     info.claims.state == .active "alice" .member)
  pure (pkRing, aliceTok, bobTok)

private def verifyCrud (c : DocShareClient) (aliceTok bobTok : BiscuitToken) : IO (Nat × Nat) := do
  let docA ← match ← c.docs.create aliceTok "alice" ⟨← bnd "Spec", ← bnd "v1 body"⟩ with
    | .ok (.ok ⟨d, _⟩) => pure d
    | other => throw (IO.userError s!"create docA failed: {reprStr other}")
  let docB ← match ← c.docs.create aliceTok "alice" ⟨← bnd "Notes", ← bnd "private"⟩ with
    | .ok (.ok ⟨d, _⟩) => pure d
    | other => throw (IO.userError s!"create docB failed: {reprStr other}")
  check "created docs owner=alice version=1"
    (docA.owner == "alice" && docA.version == 1 && docB.owner == "alice")
  check "updateDoc bumps version to 2" <|
    match ← c.docs.update aliceTok "alice" docA.id ⟨← bnd "Spec", ← bnd "v2 body", 1⟩ with
    | .ok (.ok ⟨d, _⟩) => d.version == 2 && d.body == "v2 body" | _ => false
  check "stale expectedVersion returns versionConflict 2" <|
    match ← c.docs.update aliceTok "alice" docA.id ⟨← bnd "Spec", ← bnd "stale", 1⟩ with
    | .ok (.error (.versionConflict 2)) => true | _ => false
  let (bobGet, bobDel) :=
    (← c.docs.get bobTok "bob" docA.id, ← c.docs.delete bobTok docA.id)
  check "IDOR prevented across GET and DELETE"
    ((match bobGet with | .ok (.error .notFound) => true | _ => false) &&
     (match bobDel with | .ok (.error .notFound) => true | _ => false))
  let tasks ← (List.range 6).mapM fun i ↦ IO.asTask do
    match ← c.docs.create bobTok "bob" ⟨← bnd s!"Conc-{i}", ← bnd "payload"⟩ with
    | .ok (.ok _) => pure true | _ => pure false
  let mut concOk := 0
  for t in tasks do if ← IO.ofExcept t.get then concOk := concOk + 1
  let bobList ← c.docs.list bobTok "bob"
  check "6 concurrent TCP creates persist cleanly"
    (concOk == 6 && (match bobList with | .ok ⟨rows, _⟩ => rows.length == 6 | _ => false))
  pure (docA.id, docB.id)

private def verifyDelegateAndVerifier (port : UInt16) (dbPath : System.FilePath)
    (c : DocShareClient) (pkRing : BiscuitPublicKeyRing) (aliceTok : BiscuitToken)
    (docAId docBId : Nat) (wallClock : IO Nat) : IO BiscuitToken := do
  let delTok ← match ← c.auth.delegate aliceTok with
    | .ok (_, t) => pure t
    | .error e => throw (IO.userError s!"delegate failed: {reprStr e}")
  let delRo ← unwrapStr "del roTok" (← BiscuitDocs.attenuateDocShareReadOnly pkRing delTok)
  let delScoped ← unwrapStr "del docTok" (← attenuateDocId pkRing delRo docAId)
  check "delegated attenuated child works before revocation"
    ((← rawBearerReq port .get ["docs", toString docAId] (some delScoped)).status.toCode == 200)
  let vCfg : DocsVerifierConfig :=
    { http := ServerConfig.loopbackEphemeral, dbPath, publicKeyRing := pkRing
      rateLimit := { limit := 1000 }, wallClockSec := wallClock }
  withDocsVerifierServer vCfg fun vSrv ↦ do
    let vPort ← serverPort vSrv
    let vHealth ← rawBearerReq vPort .get ["health"] none
    let vFull ← rawBearerReq vPort .get ["docs", toString docBId] (some aliceTok)
    let vChildOk ← rawBearerReq vPort .get ["docs", toString docAId] (some delScoped)
    let vChildDeny ← rawBearerReq vPort .get ["docs", toString docBId] (some delScoped)
    let vNoAuth ← rawBearerReq vPort .post ["auth", "delegate"] (some aliceTok)
    check "public-key-only verifier enforces attenuated Biscuits"
      (vHealth.status.toCode == 200 && vFull.status.toCode == 200 &&
       vChildOk.status.toCode == 200 && vChildDeny.status.toCode == 403 &&
       vNoAuth.status.toCode == 404)
    let _ ← c.auth.logout delTok
    let vRevoked ← rawBearerReq vPort .get ["docs", toString docAId] (some delScoped)
    let primaryAlive ← rawBearerReq port .get ["docs", toString docAId] (some aliceTok)
    check "cascading revocation rejects child (409), primary alive"
      (vRevoked.status.toCode == 409 && primaryAlive.status.toCode == 200)
  pure delScoped

private def verifyRotationAndRateLimit (cfgA : DocShareServerConfig)
    (dbRatePath : System.FilePath) (krA : BiscuitKeyRing)
    (kpB : _root_.Biscuit.Crypto.KeyPair) (docAId docBId : Nat)
    (aliceTok scopedDelTok : BiscuitToken) : IO Unit := do
  let some krB := krA.rotate? (some 2) kpB
    | throw (IO.userError "FAIL: rotate? rejected distinct keyId 2")
  let aliceTokB ← withDocShareServer { cfgA with keyRing := krB } fun srv ↦ do
    let port ← serverPort srv
    DocShareService.withLoopbackClient (Tok := BiscuitToken) port fun c ↦ do
      let pkResp ← match ← c.publicKeys with
        | .ok r => pure r
        | .error e => throw (IO.userError s!"publicKeys after rotate: {reprStr e}")
      let pkRingB ← unwrapStr "ofPublicKeyRingRespB" (ofPublicKeyRingResp pkResp)
      let rOld ← rawBearerReq port .get ["docs", toString docAId] (some aliceTok)
      let rRevoked ← rawBearerReq port .get ["docs", toString docAId] (some scopedDelTok)
      let newTok ← match ← c.auth.delegate aliceTok with
        | .ok (_, t) => pure t
        | .error e => throw (IO.userError s!"delegate under krB failed: {reprStr e}")
      let newInfo ← unwrapStr "inspect newTok" (inspectBiscuitToken pkRingB newTok)
      check "rotated server accepts k1, keeps revocation, mints k2"
        (pkRingB.activeKid == some 2 && rOld.status.toCode == 200 &&
         rRevoked.status.toCode == 409 && newInfo.rootKeyId == some 2)
      pure newTok
  withDocShareServer { cfgA with keyRing := KeyRing.single (some 2) kpB } fun srv ↦ do
    let port ← serverPort srv
    let rK2 ← rawBearerReq port .get ["docs", toString docBId] (some aliceTokB)
    let rK1 ← rawBearerReq port .get ["docs", toString docAId] (some aliceTok)
    check "pruned server accepts k2 and rejects retired k1 (401)"
      (rK2.status.toCode == 200 && rK1.status.toCode == 401)
  let rateCfg := { cfgA with
    dbPath := dbRatePath, rateLimit := { limit := 2, windowMs := 60000 }, authRequestCost := 1 }
  withDocShareServer rateCfg fun srv ↦ do
    let port ← serverPort srv
    let _ ← rawBearerReq port .get ["auth", "public-keys"] none
    let _ ← rawBearerReq port .get ["auth", "public-keys"] none
    let r3 ← rawBearerReq port .get ["auth", "public-keys"] none
    let rH ← rawBearerReq port .get ["health"] none
    check "rate limiter returns 429 Retry-After and exempts /health"
      (r3.status.toCode == 429 && rH.status.toCode == 200 &&
       (lookupHeader r3.headers "retry-after" |>.bind String.toNat?).isSome)

private def verifyZeroSocketTestClients (tmpBase : String) : IO Unit := do
  let dbPath : System.FilePath := s!"{tmpBase}-mem.db"
  let store ← DocStore.openDb dbPath .testFast
  let kp ← genEd25519KeyPair
  let kr := KeyRing.single (some 1) kp
  let wallClock : IO Nat := pure 1700000000
  let cfg : DocShareServerConfig :=
    { dbPath, keyRing := kr, argon2Params := .testFast, wallClockSec := wallClock }
  let vcfg : DocsVerifierConfig :=
    { dbPath, publicKeyRing := kr.toPublicRing, wallClockSec := wallClock }
  let c ← DocShareService.testClient (Tok := BiscuitToken) (docShareApp store cfg)
  let vc ← DocsVerifierService.testClient (Tok := BiscuitToken) (docsVerifierApp store vcfg)
  check "testClient health" (match ← c.health with | .ok t => t.text == "ok" | _ => false)
  check "testClient register" (match ← c.register ⟨← bnd "eve", ← bnd "eve-pass!"⟩ with
    | .ok (.ok _) => true | _ => false)
  let eveTok ← match ← c.auth.login none ⟨← bnd "eve", ← bnd "eve-pass!"⟩ with
    | .ok (.ok _, t) => pure t
    | .ok (.error e, _) => throw (IO.userError s!"mem login: {reprStr e}")
    | .error e => throw (IO.userError s!"mem login: {reprStr e}")
  let doc ← match ← c.docs.create eveTok "eve" ⟨← bnd "Memo", ← bnd "in-memory"⟩ with
    | .ok (.ok ⟨d, _⟩) => pure d
    | other => throw (IO.userError s!"mem create: {reprStr other}")
  check "verifier testClient reads doc" <|
    match ← vc.docs.get eveTok "eve" doc.id with
    | .ok (.ok ⟨d, _⟩) => d.title == "Memo" | _ => false
  let delTok ← match ← c.auth.delegate eveTok with
    | .ok (_, t) => pure t
    | .error e => throw (IO.userError s!"mem delegate: {reprStr e}")
  check "testClient logout" (match ← c.auth.logout delTok with | .ok _ => true | _ => false)
  check "verifier testClient rejects revoked delegate (409)" <|
    match ← vc.docs.get delTok "eve" doc.id with
    | .error (.auth .replayed) => true | _ => false

private def verifyFullServerSuite (tmpBase : String) : IO Unit := do
  let (dbPath, dbRatePath) : System.FilePath × System.FilePath :=
    (s!"{tmpBase}.db", s!"{tmpBase}-rate.db")
  let (kpA, kpB) := (← genEd25519KeyPair, ← genEd25519KeyPair)
  let krA := KeyRing.single (some 1) kpA
  let nowRef ← IO.mkRef 1700000000
  let wallClock : IO Nat := nowRef.get
  let cfgA : DocShareServerConfig :=
    { http := ServerConfig.loopbackEphemeral, dbPath, keyRing := krA
      argon2Params := .testFast, rateLimit := { limit := 1000 }, wallClockSec := wallClock }
  let (docAId, docBId, aliceTok, scopedDelTok) ← withDocShareServer cfgA fun srv ↦ do
    let port ← serverPort srv
    DocShareService.withLoopbackClient (Tok := BiscuitToken) port fun c ↦ do
      let (pkRing, aliceTok, bobTok) ← verifyPublicAndAuth port c kpA.publicKey
      let (docAId, docBId) ← verifyCrud c aliceTok bobTok
      verifyAttenuation port pkRing aliceTok docAId docBId nowRef
      let scopedTok ← verifyDelegateAndVerifier port dbPath c pkRing aliceTok
        docAId docBId wallClock
      pure (docAId, docBId, aliceTok, scopedTok)
  verifyRotationAndRateLimit cfgA dbRatePath krA kpB docAId docBId aliceTok scopedDelTok

/-- Build the `LSpec` test suite for `BiscuitDocs`. -/
def buildSpec (tmpBase : String) : Spec :=
  describe "BiscuitDocs" do
    ioCase "runs zero-socket DocShareService and DocsVerifierService testClients"
      (verifyZeroSocketTestClients tmpBase)
    ioCase "runs full auth, CRUD, attenuation, sealing, verifier, rotation, and throttle flows"
      (verifyFullServerSuite tmpBase)
    it "emits static route table, OpenAPI 3.1.0 doc, and Mermaid graph" do
      let tbl := DocShareService.sessionApi.formatRouteTable
      let doc := DocShareService.sessionApi.toOpenApi "biscuit-docs" "0.1.0"
      let mmd := formatMermaidGraph
        [ { fromLabel := "unauth", toLabel := "active", method := .post
            path := "/auth/login", label := some "ok", usage := some .consume } ]
      shouldBe (hasSubstr tbl "/auth/delegate") true
      shouldBe (hasSubstr tbl "/docs/:id") true
      shouldBe (doc.getObjValAs? String "openapi").toOption (some "3.1.0")
      shouldBe ((doc.getObjVal? "info").bind (·.getObjValAs? String "title")).toOption
        (some "biscuit-docs")
      shouldBe (hasSubstr mmd "stateDiagram-v2") true
    BiscuitDocsTest.CliE2E.spec

end BiscuitDocsTest

/-- Run the complete `BiscuitDocs` `LSpec` suite with temporary DB cleanup. -/
def main (args : List String) : IO UInt32 := do
  let rnd ← PolyFunServer.Schema.base64UrlEncode <$> IO.getRandomBytes 8
  let tmpBase := s!"/tmp/polyfun-biscuit-docs-{rnd}"
  try LSpec.lspecMain (BiscuitDocsTest.buildSpec tmpBase) args
  finally BiscuitDocsTest.cleanupDbs tmpBase
