import BiscuitDocs
import PolyFunServer.Api.Introspect

/-!
# End-to-end live TCP + SQLite + Ed25519 Biscuit tests for BiscuitDocs

Exercises all 12 scenarios over real loopback TCP sockets and on-disk SQLite databases:
1. Public `/health`, `/auth/public-keys`, `/auth/register` (valid, duplicate 409, invalid 400).
2. Unauthenticated 401, bad password, valid login minting Ed25519 Biscuit (`rootKeyId = some 1`)
   inspected offline with only the fetched public key.
3. Full CRUD, optimistic version conflict 409, IDOR isolation, `SessionHandle` over `HttpPool`,
   and 6 concurrent TCP creates.
4. Offline read-only attenuation (`operation("read")`): allows reads, denies writes and logout
   with 403 **without burning the parent token's nullifier**.
5. Chained offline attenuation (read-only + `route_template("/docs/:id")` + `resource_id("1")`)
   and URL Datalog injection resistance.
6. Offline time-bounded attenuation (`current_time($t), $t <= deadline`) with controllable clock.
7. Cryptographic sealing (`sealBiscuitToken`): accepted by server, rejects further attenuation.
8. Delegated child token (`POST /auth/delegate` `.spawn`) + offline attenuation + cascading
   revocation (revoking child immediately rejects its attenuated token on `.borrow` calls while
   keeping Alice's primary session active).
9. Split-key public-key-only verifier microservice (`withDocsVerifierServer`) initialized ONLY
   with the public key fetched over HTTP from `GET /auth/public-keys`.
10. Zero-downtime Ed25519 `rootKeyId` rotation (`some 1` → `some 2`) across server restart and
    pruning `some 1`.
11. Rate limiting (`429 Retry-After`, `/health` exempt) and security headers.
12. Static introspection (`formatRouteTable`, `toJsonManifest`, `formatMermaidGraph`).
-/

open PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Http PolyFunServer.Auth
open PolyFunServer.Biscuit BiscuitDocs

/-- Assert a boolean condition with a diagnostic label. -/
private def check (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL: {label}")
  IO.println s!"  ok: {label}"

/-- Extract the bound TCP port of a running `Std.Http.Server`. -/
private def serverPort (srv : Std.Http.Server) : IO UInt16 :=
  match srv.localAddr with
  | some addr => pure addr.port
  | none => throw (IO.userError "FAIL: server has no bound localAddr")

/-- Check whether `needle` appears as a substring of `haystack`. -/
private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length ≥ 2

/-- Send a raw bearer request to `127.0.0.1:port` (for status/header assertions). -/
private def rawBearerReq (port : UInt16) (method : Std.Http.Method) (path : List String)
    (tok? : Option BiscuitToken) (body : HttpBody := .empty) :
    IO (HttpResponse HttpBody) := do
  let headers := match tok? with
    | some tok => [("authorization", s!"Bearer {tok.toText}")]
    | none => []
  let req : HttpRequest HttpBody := ⟨method, path, [], headers, body, none⟩
  match ← sendHttpRequest (ClientConfig.loopback port) req with
  | .ok resp => pure resp
  | .error e => throw (IO.userError s!"raw HTTP request failed: {reprStr e}")

/-- Unwrap an `Except String α` inside `IO`. -/
private def unwrapStr {α : Type} (label : String) (r : Except String α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"FAIL ({label}): {e}")

/-- Exercise offline read-only, doc-scoped, injection, time-bounded, and sealing flows. -/
private def runAttenuationTests (port : UInt16) (pkRing : BiscuitPublicKeyRing)
    (aliceTok : BiscuitToken) (d1Id d2Id : Nat) (nowRef : IO.Ref Nat) : IO Unit := do
  -- 4. Offline read-only attenuation (using ONLY public key!).
  let roTok ← unwrapStr "attenuateReadOnly" (← BiscuitDocs.attenuateReadOnly pkRing aliceTok)
  let roInfo ← unwrapStr "inspect roTok" (inspectBiscuitToken pkRing roTok)
  check "offline attenuation increments blockCount to 2" (roInfo.blockCount == 2)
  let roList ← rawBearerReq port .get ["docs"] (some roTok)
  let roGet ← rawBearerReq port .get ["docs", toString d1Id] (some roTok)
  let roPost ← rawBearerReq port .post ["docs"] (some roTok)
    (.json (HasSchema.encodeJson (CreateDocReq.mk "No" "Denied")))
  let roLogout ← rawBearerReq port .post ["auth", "logout"] (some roTok)
  check "read-only token allows GET /docs and GET /docs/:id" <|
    roList.status.toCode == 200 && roGet.status.toCode == 200
  check "read-only token denies POST /docs and POST /auth/logout with 403" <|
    roPost.status.toCode == 403 && roLogout.status.toCode == 403 &&
    lookupHeader roLogout.headers "x-auth-error" == some "forbidden"
  let afterDenied ← rawBearerReq port .post ["docs"] (some aliceTok)
    (.json (HasSchema.encodeJson (CreateDocReq.mk "StillAlive" "yes")))
  check "denied read-only logout did NOT burn parent token nullifier" <|
    afterDenied.status.toCode == 201
  -- 5. Chained offline attenuation (read-only + single docId) + injection resistance.
  let doc1Tok ← unwrapStr "attenuateDocId" (← attenuateDocId pkRing roTok d1Id)
  let rDoc1Ok ← rawBearerReq port .get ["docs", toString d1Id] (some doc1Tok)
  let rDoc2Deny ← rawBearerReq port .get ["docs", toString d2Id] (some doc1Tok)
  let rListDeny ← rawBearerReq port .get ["docs"] (some doc1Tok)
  let rInjectDeny ← rawBearerReq port .get
    ["docs", "\"); allow if true; //"] (some doc1Tok)
  check "chained doc-scoped read-only token allows only GET /docs/1" <|
    rDoc1Ok.status.toCode == 200 &&
    rDoc2Deny.status.toCode == 403 &&
    rListDeny.status.toCode == 403
  check "Datalog injection payload in URL segment denied (403)" <|
    rInjectDeny.status.toCode == 403
  -- 6. Offline time-bounded attenuation (`current_time($t), $t <= deadline`).
  let expTok ← unwrapStr "attenuateExpiresAt"
    (← BiscuitDocs.attenuateExpiresAt pkRing roTok 1700000060)
  nowRef.set 1700000050
  let rBefore ← rawBearerReq port .get ["docs", toString d1Id] (some expTok)
  nowRef.set 1700000061
  let rAfter ← rawBearerReq port .get ["docs", toString d1Id] (some expTok)
  nowRef.set 1700000000
  check "time-bounded offline attenuation allows before deadline, denies after (403)" <|
    rBefore.status.toCode == 200 && rAfter.status.toCode == 403
  -- 7. Cryptographic sealing against further attenuation.
  let sealedTok ← unwrapStr "sealBiscuitToken" (← sealBiscuitToken pkRing doc1Tok)
  let sealedInfo ← unwrapStr "inspect sealedTok" (inspectBiscuitToken pkRing sealedTok)
  let rSealedOk ← rawBearerReq port .get ["docs", toString d1Id] (some sealedTok)
  let attSealed ← BiscuitDocs.attenuateReadOnly pkRing sealedTok
  check "sealed token accepted by server and rejects further attenuation" <|
    sealedInfo.isSealed && rSealedOk.status.toCode == 200 &&
    (match attSealed with | .error _ => true | .ok _ => false)

/-- Exercise key rotation, retired-key pruning, rate limiting, and static introspection. -/
private def runRotationAndExtraTests (cfg1 : DocShareServerConfig) (dbRatePath : System.FilePath)
    (kr1 : BiscuitKeyRing) (kp2 : _root_.Biscuit.Crypto.KeyPair) (doc1Id doc2Id : Nat)
    (aliceTok scopedDelTok : BiscuitToken) : IO Unit := do
  -- 10. Zero-downtime Ed25519 rootKeyId rotation (some 1 -> some 2) across restart + pruning.
  let kr2 ← match kr1.rotate? (some 2) kp2 with
    | some r => pure r
    | none => throw (IO.userError "FAIL: rotate? rejected distinct keyId 2")
  let cfg2 : DocShareServerConfig := { cfg1 with keyRing := kr2 }
  let aliceTok2 ← withDocShareServer cfg2 fun srv ↦ do
    let port ← serverPort srv
    DocShareClient.withPooledLoopback port fun c ↦ do
      let pkResp ← match ← c.fetchPublicKeys with
        | .ok r => pure r
        | .error e => throw (IO.userError s!"fetchPublicKeys after rotate failed: {reprStr e}")
      let pkRing2 ← unwrapStr "ofPublicKeyRingResp2" (ofPublicKeyRingResp pkResp)
      let rOld ← rawBearerReq port .get ["docs", toString doc1Id] (some aliceTok)
      let rRevoked ← rawBearerReq port .get ["docs", toString doc1Id] (some scopedDelTok)
      let newTok ← match ← c.delegate aliceTok "alice" .member with
        | .ok (_, some t) => pure t
        | .ok (_, none) => throw (IO.userError "delegate under kr2 returned no token")
        | .error e => throw (IO.userError s!"delegate under kr2 failed: {reprStr e}")
      let newInfo ← unwrapStr "inspect newTok" (inspectBiscuitToken pkRing2 newTok)
      check "rotated server (k2 active, k1 retired) accepts k1, keeps revocation, mints k2" <|
        pkRing2.activeKid == some 2 &&
        rOld.status.toCode == 200 &&
        rRevoked.status.toCode == 409 &&
        newInfo.rootKeyId == some 2
      pure newTok
  -- Prune retired keyId 1 (only keyId 2 trusted).
  let krPruned := BiscuitKeyRing.single kp2 (some 2)
  let cfgPruned : DocShareServerConfig := { cfg1 with keyRing := krPruned }
  withDocShareServer cfgPruned fun srv ↦ do
    let port ← serverPort srv
    let rK2 ← rawBearerReq port .get ["docs", toString doc2Id] (some aliceTok2)
    let rK1 ← rawBearerReq port .get ["docs", toString doc1Id] (some aliceTok)
    check "pruned server accepts k2 token and rejects retired k1 token (401)" <|
      rK2.status.toCode == 200 && rK1.status.toCode == 401
  -- 11. Rate limiting (429 Retry-After, /health exempt).
  let rateCfg : DocShareServerConfig :=
    { cfg1 with
        dbPath := dbRatePath
        rateLimitPerWindow := 2
        authRequestCost := 1
        rateLimitWindowMs := 60000 }
  withDocShareServer rateCfg fun srv ↦ do
    let port ← serverPort srv
    let _ ← rawBearerReq port .get ["auth", "public-keys"] none
    let _ ← rawBearerReq port .get ["auth", "public-keys"] none
    let r3 ← rawBearerReq port .get ["auth", "public-keys"] none
    let rH ← rawBearerReq port .get ["health"] none
    check "rate limiter returns 429 with numeric Retry-After and exempts /health" <|
      r3.status.toCode == 429 &&
      (match lookupHeader r3.headers "retry-after" with
       | some v => v.toNat?.isSome
       | none => false) &&
      rH.status.toCode == 200
  -- 12. Static introspection.
  let tbl := DocShareService.sessionApi.formatRouteTable
  let manifest := DocShareService.sessionApi.toJsonManifest "biscuit-docs" "0.1.0"
  let mmd := formatMermaidGraph
    [ { fromLabel := "unauth", toLabel := "active", method := .post
        path := "/auth/login", label := some "ok", usage := some .consume } ]
  check "static introspection emits route table, JSON manifest, and Mermaid graph" <|
    hasSubstr tbl "/auth/delegate" &&
    hasSubstr tbl "/docs/:id" &&
    (manifest.getObjValAs? String "title").toOption == some "biscuit-docs" &&
    hasSubstr mmd "stateDiagram-v2"

/-- Run all BiscuitDocs end-to-end tests. -/
def main : IO UInt32 := do
  IO.println "Running BiscuitDocs live TCP + SQLite + Ed25519 Biscuit tests..."
  let tmpBase := s!"/tmp/polyfun-biscuit-docs-{(← IO.monoNanosNow)}"
  let dbPath : System.FilePath := s!"{tmpBase}.db"
  let dbRatePath : System.FilePath := s!"{tmpBase}-rate.db"
  let cleanup : IO Unit := do
    for suffix in ["", "-wal", "-shm"] do
      let p1 : System.FilePath := s!"{tmpBase}.db{suffix}"
      let p2 : System.FilePath := s!"{tmpBase}-rate.db{suffix}"
      if ← p1.pathExists then IO.FS.removeFile p1
      if ← p2.pathExists then IO.FS.removeFile p2
  try
    let kp1 ← genEd25519KeyPair
    let kp2 ← genEd25519KeyPair
    let kr1 := BiscuitKeyRing.single kp1 (some 1)
    let nowRef ← IO.mkRef 1700000000
    let wallClock : IO Nat := nowRef.get
    let cfg1 : DocShareServerConfig :=
      { http := ServerConfig.loopbackEphemeral
        dbPath := dbPath
        keyRing := kr1
        argon2Params := .testFast
        rateLimitPerWindow := 1000
        wallClockSec := wallClock }
    -- Full issuer + workspace server (keyId = 1) + split-key verifier server.
    let (doc1Id, doc2Id, aliceTok, delegateTok, readOnlyDelTok, scopedDelTok,
        fetchedPkRing) ← withDocShareServer cfg1 fun srv ↦ do
      let port ← serverPort srv
      DocShareClient.withPooledLoopback port fun c ↦ do
        -- 1. Public endpoints.
        let healthResp ← rawBearerReq port .get ["health"] none
        check "GET /health returns 200 ok + security headers" <|
          healthResp.status.toCode == 200 &&
          (lookupHeader healthResp.headers "x-content-type-options").isSome
        let pkResp ← match ← c.fetchPublicKeys with
          | .ok r => pure r
          | .error e => throw (IO.userError s!"fetchPublicKeys failed: {reprStr e}")
        let pkRing ← unwrapStr "ofPublicKeyRingResp" (ofPublicKeyRingResp pkResp)
        check "GET /auth/public-keys publishes active rootKeyId=1" <|
          pkRing.activeKid == some 1 && pkRing.activeKey == kp1.publicKey
        let regBad ← c.register ⟨"bad user", "pw123"⟩
        check "invalid username rejected with DocError.invalidInput" <|
          match regBad with
          | .ok (.error (.invalidInput _)) => true
          | _ => false
        let regAlice ← c.register ⟨"alice", "alice-pass!"⟩
        check "register alice returns 201 ok with default member role" <|
          match regAlice with
          | .ok (.ok r) => r.userId == "alice" && r.role == .member
          | _ => false
        let regDup ← c.register ⟨"alice", "alice-pass!"⟩
        check "duplicate register returns DocError.userExists" <|
          match regDup with
          | .ok (.error .userExists) => true
          | _ => false
        let _ ← c.register ⟨"bob", "bob-pass!"⟩
        -- 2. Auth & offline token inspection.
        let rUnauth ← rawBearerReq port .get ["docs"] none
        check "unauthenticated GET /docs -> 401" (rUnauth.status.toCode == 401)
        let badLogin ← c.login ⟨"alice", "wrong"⟩
        check "bad password returns invalidCredentials" <|
          match badLogin with
          | .ok (.error .invalidCredentials, _) => true
          | _ => false
        let aliceTok ← match ← c.login ⟨"alice", "alice-pass!"⟩ with
          | .ok (.ok r, some t) =>
            check "login alice returns member role" (r.userId == "alice" && r.role == .member)
            pure t
          | .ok (.error e, _) => throw (IO.userError s!"login alice error: {reprStr e}")
          | .ok (.ok _, none) => throw (IO.userError "login alice returned no token")
          | .error e => throw (IO.userError s!"login alice transport error: {reprStr e}")
        let bobTok ← match ← c.login ⟨"bob", "bob-pass!"⟩ with
          | .ok (.ok _, some t) => pure t
          | .ok (.error e, _) => throw (IO.userError s!"login bob error: {reprStr e}")
          | .ok (.ok _, none) => throw (IO.userError "login bob returned no token")
          | .error e => throw (IO.userError s!"login bob transport error: {reprStr e}")
        let info ← unwrapStr "inspectBiscuitToken" (inspectBiscuitToken pkRing aliceTok)
        check "offline inspectBiscuitToken sees rootKeyId=1, 1 block, unsealed, active alice" <|
          info.rootKeyId == some 1 && info.blockCount == 1 && !info.isSealed &&
          info.claims.state == .active "alice" .member
        -- 3. CRUD, optimistic locking, IDOR isolation, concurrent creates, SessionHandle.
        let d1 ← match ← c.createDoc aliceTok "alice" .member ⟨"Spec", "v1 body"⟩ with
          | .ok (.ok ⟨d, _⟩) => pure d
          | other => throw (IO.userError s!"create doc1 failed: {reprStr other}")
        let d2 ← match ← c.createDoc aliceTok "alice" .member ⟨"Notes", "private"⟩ with
          | .ok (.ok ⟨d, _⟩) => pure d
          | other => throw (IO.userError s!"create doc2 failed: {reprStr other}")
        check "created docs have owner=alice and version=1" <|
          d1.owner == "alice" && d1.version == 1 && d2.owner == "alice"
        let updOk ← c.updateDoc aliceTok "alice" .member d1.id ⟨"Spec", "v2 body", 1⟩
        check "updateDoc bumps version to 2" <|
          match updOk with
          | .ok (.ok ⟨d, _⟩) => d.version == 2 && d.body == "v2 body"
          | _ => false
        let updConflict ← c.updateDoc aliceTok "alice" .member d1.id ⟨"Spec", "stale", 1⟩
        check "stale expectedVersion returns versionConflict 2" <|
          match updConflict with
          | .ok (.error (.versionConflict 2)) => true
          | _ => false
        let bobGet ← c.getDoc bobTok "bob" .member d1.id
        let bobDel ← c.deleteDoc bobTok "bob" .member d1.id
        check "IDOR prevented across GET and DELETE" <|
          (match bobGet with | .ok (.error .notFound) => true | _ => false) &&
          (match bobDel with | .ok (.error .notFound) => true | _ => false)
        -- 6 concurrent TCP creates for Bob.
        let tasks ← (List.range 6).mapM fun i ↦
          IO.asTask (c.createDoc bobTok "bob" .member ⟨s!"Conc-{i}", "payload"⟩)
        let mut concOk := 0
        for t in tasks do
          if let .ok (.ok (.ok _)) := (← IO.wait t) then
            concOk := concOk + 1
        let bobList ← c.listDocs bobTok "bob" .member
        check "6 concurrent TCP creates persist cleanly under SQLite Mutex" <|
          concOk == 6 && (match bobList with | .ok ⟨rows, _⟩ => rows.length == 6 | _ => false)
        -- SessionHandle flow over HttpPool.
        let hc := c.serviceClient.session
        let hBob : SessionHandle BiscuitToken (DocSessionState.active "bob" .member) :=
          .ofToken _ bobTok
        let handleList ← (hc.docs.list hBob).run
        check "SessionHandle docs.list succeeds over HttpPool" <|
          match handleList with
          | .ok ⟨rows, _⟩ => rows.length == 6
          | .error _ => false
        -- 4–7. Offline attenuation, injection resistance, time bounds, and sealing.
        runAttenuationTests port pkRing aliceTok d1.id d2.id nowRef
        -- 8. Delegated child token (.spawn) + offline attenuation + cascading revocation.
        let delTok ← match ← c.delegate aliceTok "alice" .member with
          | .ok (_, some t) => pure t
          | .ok (_, none) => throw (IO.userError "delegate returned no token")
          | .error e => throw (IO.userError s!"delegate failed: {reprStr e}")
        let delRoTok ← unwrapStr "del roTok" (← BiscuitDocs.attenuateReadOnly pkRing delTok)
        let delScopedTok ← unwrapStr "del doc1Tok" (← attenuateDocId pkRing delRoTok d1.id)
        let rDelOk ← rawBearerReq port .get ["docs", toString d1.id] (some delScopedTok)
        check "delegated attenuated child token works before revocation"
          (rDelOk.status.toCode == 200)
        -- 9. Split-key public-key-only verifier microservice (NO secret key!).
        let vCfg : DocsVerifierConfig :=
          { http := ServerConfig.loopbackEphemeral
            dbPath := dbPath
            publicKeyRing := pkRing
            rateLimitPerWindow := 1000
            wallClockSec := wallClock }
        withDocsVerifierServer vCfg fun vSrv ↦ do
          let vPort ← serverPort vSrv
          let vHealth ← rawBearerReq vPort .get ["health"] none
          let vFull ← rawBearerReq vPort .get ["docs", toString d2.id] (some aliceTok)
          let vChildOk ← rawBearerReq vPort .get ["docs", toString d1.id] (some delScopedTok)
          let vChildDeny ← rawBearerReq vPort .get ["docs", toString d2.id] (some delScopedTok)
          let vNoAuthRoute ← rawBearerReq vPort .post ["auth", "delegate"] (some aliceTok)
          check "public-key-only verifier serves /health and enforces attenuated Biscuits" <|
            vHealth.status.toCode == 200 &&
            vFull.status.toCode == 200 &&
            vChildOk.status.toCode == 200 &&
            vChildDeny.status.toCode == 403 &&
            vNoAuthRoute.status.toCode == 404
          -- Revoke delegate token on primary server; verifier must immediately reject child!
          let _ ← c.logout delTok "alice" .member
          let vRevoked ← rawBearerReq vPort .get ["docs", toString d1.id] (some delScopedTok)
          let pPrimaryAlive ← rawBearerReq port .get ["docs", toString d1.id] (some aliceTok)
          check "cascading revocation: verifier rejects revoked child (409), primary alive" <|
            vRevoked.status.toCode == 409 &&
            pPrimaryAlive.status.toCode == 200
        pure (d1.id, d2.id, aliceTok, delTok, delRoTok, delScopedTok, pkRing)
    -- 10–12. Key rotation, retired-key pruning, rate limiting, and static introspection.
    runRotationAndExtraTests cfg1 dbRatePath kr1 kp2 doc1Id doc2Id aliceTok scopedDelTok
    let _ := (delegateTok, readOnlyDelTok, fetchedPkRing)
    IO.println "All BiscuitDocs live TCP + SQLite + Ed25519 Biscuit tests passed!"
    cleanup
    return 0
  catch e =>
    cleanup
    throw e
