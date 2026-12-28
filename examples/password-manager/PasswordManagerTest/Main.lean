import LSpec
import PasswordManager
import PasswordManagerTest.CliE2E

/-!
# Live TCP & SQLite end-to-end integration tests for `PasswordManager`

Verifies RFC 6238 TOTP vectors, registration/login/MFA anti-replay and lockout, vault CRUD with
`Int64` overflow rejection and optimistic locking, IDOR isolation, concurrent creates, lock/unlock,
single-use step-up export, logout, pooled `SessionHandle` calls, server restart with `KeyRing`
rotation and pruning, token expiration, weighted rate limiting, and live CLI subprocess E2E.
-/

namespace PasswordManagerTest

open LSpec PasswordManager PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Seal
open PolyFunServer.Http

private def expect (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"FAIL: {label}")

private def expectOk {α ε : Type} [Repr ε] (label : String) (res : Except ε α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"FAIL ({label}): unexpected error {reprStr e}")

private def expectHandleOk {α : Type} (label : String)
    (act : ExceptT VaultClientError IO α) : IO α := do
  expectOk label (← ExceptT.run act)

private def ioCase (label : String) (act : IO Unit) : Spec :=
  it label do
    match ← liftM (m := IO) act.toBaseIO with
    | .ok () => pure ()
    | .error err => fail (toString err)

private def cleanupDb (dbPath : System.FilePath) : IO Unit := do
  for suffix in ["", "-wal", "-shm"] do
    let path : System.FilePath := s!"{dbPath}{suffix}"
    try if ← path.pathExists then IO.FS.removeFile path catch _ => pure ()

private def makeTempDbPath : IO System.FilePath := do
  let tag := PolyFunServer.Schema.base64UrlEncode (← IO.getRandomBytes 8)
  pure s!"/tmp/polyfun-pm-test-{tag}.db"

private def getServerPort (srv : Std.Http.Server) : IO UInt16 :=
  match srv.localAddr with
  | some addr => pure addr.port
  | none => throw (IO.userError "FAIL: server has no bound localAddr")

private def pickBadMfaCode (mfaSecret : String) (step : Nat) : String :=
  let c0 := deriveMfaCode mfaSecret step
  let c1 := deriveMfaCode mfaSecret (step - 1)
  if c0 != "000000" && c1 != "000000" then "000000"
  else if c0 != "111111" && c1 != "111111" then "111111"
  else "222222"

private def verifyHealthAndRegister (client : VaultClient) (aliceMfaSecret : String) : IO Unit := do
  let healthTxt ← expectOk "health" (← client.health)
  expect "GET /health returns ok" (healthTxt.text == "ok")
  let regBadNul ← expectOk "register nul username"
    (← client.register ⟨"ali\x00ce", "pass!", "mfa"⟩)
  let regBadNl ← expectOk "register newline username"
    (← client.register ⟨"ali\nce", "pass!", "mfa"⟩)
  expect "invalid usernames rejected with VaultError.invalidInput"
    ((match regBadNul with | .error (.invalidInput _) => true | _ => false) &&
     (match regBadNl with | .error (.invalidInput _) => true | _ => false))
  let regA ← expectOk "register alice" (← client.register ⟨"alice", "alice-pass!", aliceMfaSecret⟩)
  expect "register alice returns ok" (regA == .ok ⟨"alice"⟩)
  let regDup ← expectOk "register duplicate alice" (← client.register ⟨"alice", "other", "other"⟩)
  expect "duplicate register returns VaultError.userExists" (regDup == .error .userExists)
  let unauthRaw ← expectOk "unauth raw"
    (← client.sendRaw ⟨.get, ["vault", "entries"], [], [], .empty, none⟩)
  expect "unauthenticated /vault/entries -> 401 + WWW-Authenticate"
    (unauthRaw.status.toCode == 401 &&
     lookupHeader unauthRaw.headers "www-authenticate" == some "Bearer")
  let unauthTyped ←
    (client.serviceClient.session.entries.list (.init KeyedToken (.active "alice"))).run
  expect "unauthenticated typed client -> AuthError.badRequest .unauthorized"
    (match unauthTyped with | .error (.auth (.badRequest .unauthorized)) => true | _ => false)
  let sessWire :=
    (bearerClientMiddleware client.bearer TokenTextCodec.keyedToken).apply client.wireHandler
  let notFoundTyped ← ExceptT.run (sessWire ⟨none, ⟨.get, ["no", "such", "route"], [], [],
    .empty, none⟩⟩)
  expect "unknown path -> AuthError.badRequest .notFound"
    (match notFoundTyped with | .ok (.error (.badRequest .notFound)) => true | _ => false)

private def verifyMfaReplayAndLockout (client : VaultClient) (mfaStep : Nat)
    (aliceCode charlieMfaSecret : String) : IO Unit := do
  let (_, mfaTokReplay?) ← expectOk "second login" (← client.login ⟨"alice", "alice-pass!"⟩)
  let some mfaTokReplay := mfaTokReplay? | throw (IO.userError "FAIL: second login")
  let (sameCodeRes, _) ← expectOk "reuse same MFA code"
    (← client.verifyMfa mfaTokReplay "alice" ⟨aliceCode⟩)
  expect "reusing same 30s MFA code -> invalidMfa" (sameCodeRes == .error .invalidMfa)
  let _ ← expectOk "register charlie"
    (← client.register ⟨"charlie", "charlie-pass!", charlieMfaSecret⟩)
  let (_, cTok0?) ← expectOk "login charlie" (← client.login ⟨"charlie", "charlie-pass!"⟩)
  let mut cTok ← match cTok0? with
    | some t => pure t | none => throw (IO.userError "FAIL: charlie login")
  let cBad := pickBadMfaCode charlieMfaSecret mfaStep
  for _ in [:maxMfaAttempts] do
    let (res, nextTok?) ← expectOk "charlie bad mfa" (← client.verifyMfa cTok "charlie" ⟨cBad⟩)
    expect "expected invalidMfa during lockout loop" (res == .error .invalidMfa)
    cTok ← match nextTok? with
      | some t => pure t | none => throw (IO.userError "FAIL: missing rotated token")
  let afterLockout ← client.verifyMfa cTok "charlie" ⟨deriveMfaCode charlieMfaSecret mfaStep⟩
  expect "exhausting MFA attempts closes session (403 forbidden)"
    (match afterLockout with | .error (.auth (.badRequest .forbidden)) => true | _ => false)

private def verifyAuthAndMfa (client : VaultClient) (mfaStep : Nat)
    (aliceMfaSecret charlieMfaSecret : String) : IO KeyedToken := do
  verifyHealthAndRegister client aliceMfaSecret
  let (badLogin, _) ← expectOk "bad login" (← client.login ⟨"alice", "wrong-pass"⟩)
  expect "bad password returns invalidCredentials" (badLogin == .error .invalidCredentials)
  let (okLogin, mfaTok?) ← expectOk "good login" (← client.login ⟨"alice", "alice-pass!"⟩)
  expect "good login returns mfaRequired=true" (okLogin == .ok ⟨"alice", true⟩)
  let some mfaTok := mfaTok? | throw (IO.userError "FAIL: login did not mint mfaPending token")
  expect "newly minted token carries active kid=k1" (mfaTok.kid == "k1")
  let tamperedTok : KeyedToken :=
    { mfaTok with tag := ByteArray.mk (mfaTok.tag.data.map (· ^^^ 0xff)) }
  expect "tampered KeyedToken -> AuthError.badToken" <|
    match ← client.listEntries tamperedTok "alice" with
    | .error (.auth (.badToken _)) => true | _ => false
  expect "GET /vault/entries in mfaPending -> 403 forbidden" <|
    match ← client.listEntries mfaTok "alice" with
    | .error (.auth (.badRequest .forbidden)) => true | _ => false
  let (badMfa, mfaTok2?) ← expectOk "bad mfa"
    (← client.verifyMfa mfaTok "alice" ⟨pickBadMfaCode aliceMfaSecret mfaStep⟩)
  expect "bad MFA returns invalidMfa" (badMfa == .error .invalidMfa)
  let some mfaTok2 := mfaTok2? | throw (IO.userError "FAIL: bad MFA did not rotate token")
  let aliceCode := deriveMfaCode aliceMfaSecret mfaStep
  expect "replaying consumed mfaPending token -> AuthError.replayed" <|
    match ← client.verifyMfa mfaTok "alice" ⟨aliceCode⟩ with
    | .error (.auth .replayed) => true | _ => false
  let (okMfa, aliceTok?) ← expectOk "valid mfa" (← client.verifyMfa mfaTok2 "alice" ⟨aliceCode⟩)
  expect "valid MFA returns active alice" (okMfa == .ok ⟨"alice"⟩)
  let some aliceTok := aliceTok? | throw (IO.userError "FAIL: MFA did not mint active token")
  verifyMfaReplayAndLockout client mfaStep aliceCode charlieMfaSecret
  pure aliceTok

private def verifyCrud (client : VaultClient) (aliceTok : KeyedToken) : IO VaultEntry := do
  let entryA ← match ← expectOk "create entry A"
      (← client.createEntry aliceTok "alice" ⟨"github", "alice@gh", "enc:secret-1"⟩) with
    | .ok ⟨e, _⟩ => pure e
    | .error err => throw (IO.userError s!"FAIL create entry A: {reprStr err}")
  expect "created entry has owner=alice, version=1"
    (entryA.owner == "alice" && entryA.version == 1 && entryA.title == "github")
  let overflowGet ← expectOk "overflow ID get"
    (← client.getEntry aliceTok "alice" ((1 <<< 64) + entryA.id))
  expect "Int64 overflow entry ID returns notFound" (overflowGet == .error .notFound)
  let entryB ← match ← expectOk "create entry B"
      (← client.createEntry aliceTok "alice" ⟨"temp-note", "alice", "enc:temp"⟩) with
    | .ok ⟨e, _⟩ => pure e
    | .error err => throw (IO.userError s!"FAIL create entry B: {reprStr err}")
  expect "listEntries returns 2 entries"
    ((← expectOk "list entries" (← client.listEntries aliceTok "alice")).val.length == 2)
  expect "getEntry returns matching entry" <|
    match ← expectOk "get entry A" (← client.getEntry aliceTok "alice" entryA.id) with
    | .ok ⟨e, _⟩ => e == entryA | _ => false
  let updOk ← expectOk "update entry A"
    (← client.updateEntry aliceTok "alice" entryA.id ⟨"github", "alice@gh", "enc:secret-2", 1⟩)
  expect "updateEntry bumps version to 2" <|
    match updOk with | .ok ⟨e, _⟩ => e.version == 2 && e.ciphertext == "enc:secret-2" | _ => false
  let updStale ← expectOk "stale update"
    (← client.updateEntry aliceTok "alice" entryA.id ⟨"github", "alice@gh", "enc:stale", 1⟩)
  expect "stale expectedVersion returns versionConflict" (updStale == .error .versionConflict)
  expect "deleteEntry removes entry B"
    ((← expectOk "delete entry B" (← client.deleteEntry aliceTok "alice" entryB.id)) == .ok ())
  pure entryA

private def verifyIdorAndConcurrency (client : VaultClient) (entryId : Nat)
    (mfaStep : Nat) (bobMfaSecret : String) : IO KeyedToken := do
  let _ ← expectOk "register bob" (← client.register ⟨"bob", "bob-pass!", bobMfaSecret⟩)
  let (_, bobMfaTok?) ← expectOk "login bob" (← client.login ⟨"bob", "bob-pass!"⟩)
  let some bobMfaTok := bobMfaTok? | throw (IO.userError "FAIL: bob login")
  let (_, bobTok?) ← expectOk "mfa bob"
    (← client.verifyMfa bobMfaTok "bob" ⟨deriveMfaCode bobMfaSecret mfaStep⟩)
  let some bobTok := bobTok? | throw (IO.userError "FAIL: bob mfa")
  let bobGet ← expectOk "bob get alice entry" (← client.getEntry bobTok "bob" entryId)
  let bobUpd ← expectOk "bob update alice entry"
    (← client.updateEntry bobTok "bob" entryId ⟨"pwn", "bob", "enc:x", 2⟩)
  let bobDel ← expectOk "bob delete alice entry" (← client.deleteEntry bobTok "bob" entryId)
  let ⟨bobEntries, _⟩ ← expectOk "bob list entries" (← client.listEntries bobTok "bob")
  expect "IDOR prevented across GET/PUT/DELETE/LIST"
    (bobGet == .error .notFound && bobUpd == .error .notFound &&
     bobDel == .error .notFound && bobEntries.isEmpty)
  let tasks ← (List.range 6).mapM fun i ↦ IO.asTask do
    let res ← client.createEntry bobTok "bob" ⟨s!"concurrent-{i}", "bob", s!"enc:c-{i}"⟩
    pure (match res with | .ok (.ok _) => true | _ => false)
  let mut allOk := true
  for t in tasks do allOk := allOk && (← IO.ofExcept t.get)
  let ⟨bobConc, _⟩ ← expectOk "bob list concurrent" (← client.listEntries bobTok "bob")
  expect "6 concurrent TCP creates persist cleanly" (allOk && bobConc.length == 6)
  pure bobTok

private def verifyLifecycleAndLogout (client : VaultClient) (aliceTok bobTok : KeyedToken) :
    IO (KeyedToken × KeyedToken) := do
  let some lockedTok ← expectOk "lock alice" (← client.lock aliceTok "alice")
    | throw (IO.userError "FAIL: lock did not return token")
  expect "replaying pre-lock token -> AuthError.replayed" <|
    match ← client.lock aliceTok "alice" with | .error (.auth .replayed) => true | _ => false
  expect "borrowing pre-lock token -> AuthError.replayed" <|
    match ← client.listEntries aliceTok "alice" with
    | .error (.auth .replayed) => true | _ => false
  expect "GET /vault/entries while locked -> 403 forbidden" <|
    match ← client.listEntries lockedTok "alice" with
    | .error (.auth (.badRequest .forbidden)) => true | _ => false
  let (unlockRes, aliceTokB?) ← expectOk "unlock alice"
    (← client.unlock lockedTok "alice" ⟨"alice-pass!"⟩)
  expect "unlock succeeds" (unlockRes == .ok ())
  let some aliceTokB := aliceTokB? | throw (IO.userError "FAIL: unlock did not return token")
  expect "POST /vault/export in active -> 403 forbidden" <|
    match ← client.exportVault aliceTokB "alice" with
    | .error (.auth (.badRequest .forbidden)) => true | _ => false
  let (stepUpRes, stepUpTok?) ← expectOk "step-up"
    (← client.stepUp aliceTokB "alice" ⟨"alice-pass!"⟩)
  expect "step-up succeeds" (stepUpRes == .ok ())
  let some stepUpTok := stepUpTok? | throw (IO.userError "FAIL: step-up did not return token")
  let (⟨exported, _⟩, aliceTokC?) ← expectOk "export vault"
    (← client.exportVault stepUpTok "alice")
  expect "export returns alice's v2 entry"
    (exported.owner == "alice" && exported.entries.length == 1 &&
     exported.entries.head?.map (·.ciphertext) == some "enc:secret-2")
  let some aliceTokC := aliceTokC? | throw (IO.userError "FAIL: export did not step down")
  expect "replaying single-use stepUp token -> AuthError.replayed" <|
    match ← client.exportVault stepUpTok "alice" with
    | .error (.auth .replayed) => true | _ => false
  let some bobClosedTok ← expectOk "logout bob" (← client.logout bobTok "bob")
    | throw (IO.userError "FAIL: logout did not return closed token")
  let bobReplay ← client.logout bobTok "bob"
  let bobBorrow ← client.listEntries bobTok "bob"
  let bobClosed ← client.listEntries bobClosedTok "bob"
  expect "logout rejects replay (409) and closed token (403)"
    ((match bobReplay with | .error (.auth .replayed) => true | _ => false) &&
     (match bobBorrow with | .error (.auth .replayed) => true | _ => false) &&
     (match bobClosed with | .error (.auth (.badRequest .forbidden)) => true | _ => false))
  pure (aliceTokC, stepUpTok)

private def verifySessionHandlePooled (client : VaultClient) (mfaStep : Nat) : IO Unit := do
  let daveMfaSecret := "dave-mfa-secret"
  let _ ← expectOk "register dave" (← client.register ⟨"dave", "dave-pass!", daveMfaSecret⟩)
  let hc := client.serviceClient.session
  let h0 : SessionHandle KeyedToken SessionState.unauth :=
    SessionHandle.init KeyedToken SessionState.unauth
  let loginRes : (r : LoginResp) ×
      SessionHandle KeyedToken (SessionState.mfaPending r.userId maxMfaAttempts) ←
    match ← expectHandleOk "handle login" (hc.auth.login h0 ⟨"dave", "dave-pass!"⟩) with
    | ⟨.ok r, h⟩ => pure ⟨r, h⟩
    | ⟨.error e, _⟩ => throw (IO.userError s!"FAIL handle login: {reprStr e}")
  let hActive : SessionHandle KeyedToken (SessionState.active loginRes.1.userId) ←
    match ← expectHandleOk "handle mfa"
        (hc.auth.mfa loginRes.2 ⟨deriveMfaCode daveMfaSecret mfaStep⟩) with
    | ⟨.ok _, h⟩ => pure h
    | ⟨.error e, _⟩ => throw (IO.userError s!"FAIL handle mfa: {reprStr e}")
  let entry ← match ← expectHandleOk "handle create"
      (hc.entries.create hActive ⟨"pooled", "dave", "enc:p"⟩) with
    | .ok ⟨e, _⟩ => pure e
    | .error err => throw (IO.userError s!"FAIL handle create: {reprStr err}")
  expect "SessionHandle delete succeeded over HttpPool" <|
    match ← expectHandleOk "handle delete" (hc.entries.delete hActive entry.id) with
    | .ok () => true | .error _ => false
  let ⟨(), hLocked⟩ ← expectHandleOk "handle lock" (hc.lifecycle.lock hActive)
  let ⟨(), _hClosed⟩ ← expectHandleOk "handle logout" (hc.auth.logout hLocked)

private def verifyRotationPruneExpiryAndThrottle (baseCfg : VaultServerConfig)
    (krB krBOnly : KeyRing) (fixedTimeSec : Nat) (savedActive savedStepUp : KeyedToken)
    (savedEntryId : Nat) : IO Unit := do
  let aliceK2Tok ← withVaultServer { baseCfg with keyRing := krB } fun srvB ↦ do
    VaultClient.withPooledLoopback (← getServerPort srvB) fun cB ↦ do
      let got ← expectOk "get entry after rotation"
        (← cB.getEntry savedActive "alice" savedEntryId)
      expect "vault entry & k1 token survive restart + rotation" <|
        match got with | .ok ⟨e, _⟩ => e.version == 2 && e.ciphertext == "enc:secret-2" | _ => false
      expect "spent nullifier survives restart + rotation (409)" <|
        match ← cB.exportVault savedStepUp "alice" with
        | .error (.auth .replayed) => true | _ => false
      let some lockedK2 ← expectOk "lock rotates k1 -> k2" (← cB.lock savedActive "alice")
        | throw (IO.userError "FAIL: lock under k2 did not mint token")
      expect "rotated transition minted kid=k2" (lockedK2.kid == "k2")
      let (unlockOk, activeK2?) ← expectOk "unlock under k2"
        (← cB.unlock lockedK2 "alice" ⟨"alice-pass!"⟩)
      expect "unlock under k2 succeeded" (unlockOk == .ok ())
      match activeK2? with
      | some t => pure t | none => throw (IO.userError "FAIL: unlock under k2 returned none")
  let prunedCfg : VaultServerConfig := { baseCfg with keyRing := krBOnly }
  withVaultServer prunedCfg fun srvPruned ↦ do
    let cPruned := VaultClient.loopback (← getServerPort srvPruned)
    expect "k2 token accepted after pruning k1" <|
      match ← expectOk "k2 read" (← cPruned.getEntry aliceK2Tok "alice" savedEntryId) with
      | .ok ⟨e, _⟩ => e.version == 2 | _ => false
    expect "pruned k1 token rejected with AuthError.badToken" <|
      match ← cPruned.getEntry savedActive "alice" savedEntryId with
      | .error (.auth (.badToken _)) => true | _ => false
  withVaultServer { prunedCfg with wallClockSec := pure (fixedTimeSec + 10_000) } fun srvExp ↦ do
    let cExp := VaultClient.loopback (← getServerPort srvExp)
    expect "expired active token -> AuthError.expired (401)" <|
      match ← cExp.getEntry aliceK2Tok "alice" savedEntryId with
      | .error (.auth .expired) => true | _ => false
  let tightCfg := { prunedCfg with
    rateLimitPerWindow := 2, authRequestCost := 2, rateLimitWindowMs := 30_000 }
  withVaultServer tightCfg fun srvTight ↦ do
    let cTight := VaultClient.loopback (← getServerPort srvTight)
    let _ ← expectOk "rl req 1" (← cTight.listEntries aliceK2Tok "alice")
    let _ ← expectOk "rl req 2" (← cTight.listEntries aliceK2Tok "alice")
    expect "3rd request returns 429 with numeric Retry-After" <|
      match ← cTight.listEntries aliceK2Tok "alice" with
      | .error (.rateLimited (some sec)) => sec.toNat?.isSome | _ => false
    let hA ← expectOk "health bypass A" (← cTight.health)
    let hB ← expectOk "health bypass B" (← cTight.health)
    expect "/health bypasses rate limiting" (hA.text == "ok" && hB.text == "ok")

private def verifyFullServerSuite (dbPath : System.FilePath) : IO Unit := do
  let secretA := "test-vault-signing-secret-v1-32b!".toUTF8
  let secretB := "test-vault-signing-secret-v2-32b!".toUTF8
  let krA := KeyRing.single "k1" secretA
  let krB := krA.rotate "k2" secretB
  let krBOnly := KeyRing.single "k2" secretB
  let fixedTimeSec : Nat := 1_700_000_000
  let mfaStep : Nat := fixedTimeSec / 30
  let baseCfg : VaultServerConfig :=
    { http := ServerConfig.loopbackEphemeral
      dbPath, keyRing := krA, argon2Params := .testFast
      tokenTtlSeconds := 3600, rateLimitPerWindow := 500
      rateLimitWindowMs := 60_000, wallClockSec := pure fixedTimeSec }
  let (savedActive, savedStepUp, savedEntryId) ← withVaultServer baseCfg fun srv ↦ do
    VaultClient.withPooledLoopback (← getServerPort srv) fun client ↦ do
      let aliceTok ← verifyAuthAndMfa client mfaStep "alice-mfa-secret" "charlie-mfa-secret"
      let entryA ← verifyCrud client aliceTok
      let bobTok ← verifyIdorAndConcurrency client entryA.id mfaStep "bob-mfa-secret"
      let (aliceTokC, stepUpTok) ← verifyLifecycleAndLogout client aliceTok bobTok
      verifySessionHandlePooled client mfaStep
      pure (aliceTokC, stepUpTok, entryA.id)
  verifyRotationPruneExpiryAndThrottle baseCfg krB krBOnly fixedTimeSec
    savedActive savedStepUp savedEntryId

/-- Build the `LSpec` test suite for `PasswordManager`. -/
def buildSpec (dbPath : System.FilePath) : Spec :=
  describe "PasswordManager" do
    it "matches RFC 6238 Appendix B SHA-256 TOTP vectors" do
      let sec32 := "12345678901234567890123456789012".toUTF8
      shouldBe (totpSha256 sec32 (59 / 30) 8) "46119246"
      shouldBe (totpSha256 sec32 (1111111109 / 30) 8) "68084774"
      shouldBe (totpSha256 sec32 (1111111111 / 30) 8) "67062674"
      shouldBe (totpSha256 sec32 (1234567890 / 30) 8) "91819424"
      shouldBe (totpSha256 sec32 (2000000000 / 30) 8) "90698825"
      shouldBe (totpSha256 sec32 (20000000000 / 30) 8) "77737706"
    ioCase "runs full auth, MFA, CRUD, IDOR, concurrency, lifecycle, rotation, and throttle flows"
      (verifyFullServerSuite dbPath)
    PasswordManagerTest.CliE2E.spec

end PasswordManagerTest

/-- Run the complete `PasswordManager` `LSpec` suite with temporary DB cleanup. -/
def main (args : List String) : IO UInt32 := do
  let dbPath ← PasswordManagerTest.makeTempDbPath
  try
    LSpec.lspecMain (PasswordManagerTest.buildSpec dbPath) args
  finally
    PasswordManagerTest.cleanupDb dbPath
