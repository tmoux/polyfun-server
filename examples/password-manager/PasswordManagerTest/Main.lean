import LSpec
import PasswordManager
import PasswordManagerTest.CliE2E

/-!
# Live TCP, in-memory `testClient`, and SQLite integration tests for `PasswordManager`

Verifies RFC 6238 TOTP vectors, zero-socket `VaultService.testClient` lifecycle, registration,
login/MFA anti-replay and lockout, vault CRUD with `Int64` overflow rejection and optimistic
locking, IDOR isolation, concurrent creates, lock/unlock, single-use step-up export, logout,
server restart with `KeyRing` rotation and pruning, token expiration, weighted rate limiting,
and live CLI subprocess E2E.
-/

namespace PasswordManagerTest

open LSpec PasswordManager PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Seal
open PolyFunServer.Http

private abbrev VaultClient : Type :=
  ServiceClient IO KeyedToken AuthClientError PublicRoutes.routes VaultRoutes.routes

private def expect (label : String) (cond : Bool) : IO Unit := do
  if !cond then throw (IO.userError s!"FAIL: {label}")

private def expectOk {α ε : Type} [Repr ε] (label : String) (res : Except ε α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"FAIL ({label}): unexpected error {reprStr e}")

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

private def verifyHealthAndRegister (port : UInt16) (client : VaultClient)
    (aliceMfaSecret : String) : IO Unit := do
  let healthTxt ← expectOk "health" (← client.pub.health)
  expect "GET /health returns ok" (healthTxt.text == "ok")
  let regBadNul ← expectOk "register nul username"
    (← client.pub.register ⟨"ali\x00ce", "pass!", "mfa"⟩)
  let regBadNl ← expectOk "register newline username"
    (← client.pub.register ⟨"ali\nce", "pass!", "mfa"⟩)
  expect "invalid usernames rejected with VaultError.invalidInput"
    ((match regBadNul with | .error (.invalidInput _) => true | _ => false) &&
     (match regBadNl with | .error (.invalidInput _) => true | _ => false))
  let regA ← expectOk "register alice"
    (← client.pub.register ⟨"alice", "alice-pass!", aliceMfaSecret⟩)
  expect "register alice returns ok" (regA == .ok ⟨"alice"⟩)
  let regDup ← expectOk "register duplicate alice"
    (← client.pub.register ⟨"alice", "other", "other"⟩)
  expect "duplicate register returns VaultError.userExists" (regDup == .error .userExists)
  let unauthRaw ← expectOk "unauth raw"
    (← sendHttpRequest (ClientConfig.loopback port)
      ⟨.get, ["vault", "entries"], [], [], .empty, none⟩)
  expect "unauthenticated /vault/entries -> 401 + WWW-Authenticate"
    (unauthRaw.status.toCode == 401 &&
     lookupHeader unauthRaw.headers "www-authenticate" == some "Bearer")
  let sessWire :=
    (bearerClientMiddleware {} TokenTextCodec.keyedToken).apply
      ((HttpClient.ofConfig (ClientConfig.loopback port)).toTypedWireHandler
        (AuthErr := AuthError String RouteError))
  let unauthTyped ← ExceptT.run (sessWire ⟨none, ⟨.get, ["vault", "entries"], [], [],
    .empty, none⟩⟩)
  expect "unauth /vault/entries -> AuthError.badRequest .unauthorized"
    (match unauthTyped with | .ok (.error (.badRequest .unauthorized)) => true | _ => false)
  let notFoundTyped ← ExceptT.run (sessWire ⟨none, ⟨.get, ["no", "such", "route"], [], [],
    .empty, none⟩⟩)
  expect "unknown path -> AuthError.badRequest .notFound"
    (match notFoundTyped with | .ok (.error (.badRequest .notFound)) => true | _ => false)

private def verifyMfaReplayAndLockout (client : VaultClient) (mfaStep : Nat)
    (aliceCode charlieMfaSecret : String) : IO Unit := do
  let (_, mfaTokReplay) ← expectOk "second login"
    (← client.session.auth.login none ⟨"alice", "alice-pass!"⟩)
  let (sameCodeRes, _) ← expectOk "reuse same MFA code"
    (← client.session.auth.mfa mfaTokReplay ⟨aliceCode⟩)
  expect "reusing same 30s MFA code -> invalidMfa" (sameCodeRes == .error .invalidMfa)
  let _ ← expectOk "register charlie"
    (← client.pub.register ⟨"charlie", "charlie-pass!", charlieMfaSecret⟩)
  let (_, cTok0) ← expectOk "login charlie"
    (← client.session.auth.login none ⟨"charlie", "charlie-pass!"⟩)
  let mut cTok := cTok0
  let cBad := pickBadMfaCode charlieMfaSecret mfaStep
  for _ in [:maxMfaAttempts] do
    let (res, nextTok) ← expectOk "charlie bad mfa" (← client.session.auth.mfa cTok ⟨cBad⟩)
    expect "expected invalidMfa during lockout loop" (res == .error .invalidMfa)
    cTok := nextTok
  let afterLockout ← client.session.auth.mfa cTok ⟨deriveMfaCode charlieMfaSecret mfaStep⟩
  expect "exhausting MFA attempts closes session (403 forbidden)"
    (match afterLockout with | .error (.auth (.badRequest .forbidden)) => true | _ => false)

private def verifyAuthAndMfa (port : UInt16) (client : VaultClient) (mfaStep : Nat)
    (aliceMfaSecret charlieMfaSecret : String) : IO KeyedToken := do
  verifyHealthAndRegister port client aliceMfaSecret
  let (badLogin, _) ← expectOk "bad login"
    (← client.session.auth.login none ⟨"alice", "wrong-pass"⟩)
  expect "bad password returns invalidCredentials" (badLogin == .error .invalidCredentials)
  let (okLogin, mfaTok) ← expectOk "good login"
    (← client.session.auth.login none ⟨"alice", "alice-pass!"⟩)
  expect "good login returns mfaRequired=true" (okLogin == .ok ⟨"alice", true⟩)
  expect "newly minted token carries active kid=k1" (mfaTok.kid == "k1")
  let tamperedTok : KeyedToken :=
    { mfaTok with tag := ByteArray.mk (mfaTok.tag.data.map (· ^^^ 0xff)) }
  expect "tampered KeyedToken -> AuthError.badToken" <|
    match ← client.session.entries.list tamperedTok "alice" with
    | .error (.auth (.badToken _)) => true | _ => false
  expect "GET /vault/entries in mfaPending -> 403 forbidden" <|
    match ← client.session.entries.list mfaTok "alice" with
    | .error (.auth (.badRequest .forbidden)) => true | _ => false
  let (badMfa, mfaTok2) ← expectOk "bad mfa"
    (← client.session.auth.mfa mfaTok ⟨pickBadMfaCode aliceMfaSecret mfaStep⟩)
  expect "bad MFA returns invalidMfa" (badMfa == .error .invalidMfa)
  let aliceCode := deriveMfaCode aliceMfaSecret mfaStep
  expect "replaying consumed mfaPending token -> AuthError.replayed" <|
    match ← client.session.auth.mfa mfaTok ⟨aliceCode⟩ with
    | .error (.auth .replayed) => true | _ => false
  let (okMfa, aliceTok) ← expectOk "valid mfa" (← client.session.auth.mfa mfaTok2 ⟨aliceCode⟩)
  expect "valid MFA returns active alice" (okMfa == .ok ⟨"alice"⟩)
  verifyMfaReplayAndLockout client mfaStep aliceCode charlieMfaSecret
  pure aliceTok

private def verifyCrud (client : VaultClient) (aliceTok : KeyedToken) : IO VaultEntry := do
  let entryA ← match ← expectOk "create entry A"
      (← client.session.entries.create aliceTok "alice" ⟨"github", "alice@gh", "enc:secret-1"⟩) with
    | .ok ⟨e, _⟩ => pure e
    | .error err => throw (IO.userError s!"FAIL create entry A: {reprStr err}")
  expect "created entry has owner=alice, version=1"
    (entryA.owner == "alice" && entryA.version == 1 && entryA.title == "github")
  let overflowGet ← expectOk "overflow ID get"
    (← client.session.entries.get aliceTok "alice" ((1 <<< 64) + entryA.id))
  expect "Int64 overflow entry ID returns notFound" (overflowGet == .error .notFound)
  let entryB ← match ← expectOk "create entry B"
      (← client.session.entries.create aliceTok "alice" ⟨"temp-note", "alice", "enc:temp"⟩) with
    | .ok ⟨e, _⟩ => pure e
    | .error err => throw (IO.userError s!"FAIL create entry B: {reprStr err}")
  expect "listEntries returns 2 entries"
    ((← expectOk "list entries" (← client.session.entries.list aliceTok "alice")).val.length == 2)
  expect "getEntry returns matching entry" <|
    match ← expectOk "get entry A" (← client.session.entries.get aliceTok "alice" entryA.id) with
    | .ok ⟨e, _⟩ => e == entryA | _ => false
  let updOk ← expectOk "update entry A"
    (← client.session.entries.update aliceTok "alice" entryA.id
      ⟨"github", "alice@gh", "enc:secret-2", 1⟩)
  expect "updateEntry bumps version to 2" <|
    match updOk with | .ok ⟨e, _⟩ => e.version == 2 && e.ciphertext == "enc:secret-2" | _ => false
  let updStale ← expectOk "stale update"
    (← client.session.entries.update aliceTok "alice" entryA.id
      ⟨"github", "alice@gh", "enc:stale", 1⟩)
  expect "stale expectedVersion returns versionConflict" (updStale == .error .versionConflict)
  expect "deleteEntry removes entry B"
    ((← expectOk "delete entry B" (← client.session.entries.delete aliceTok entryB.id)) == .ok ())
  pure entryA

private def verifyIdorAndConcurrency (client : VaultClient) (entryId : Nat)
    (mfaStep : Nat) (bobMfaSecret : String) : IO KeyedToken := do
  let _ ← expectOk "register bob" (← client.pub.register ⟨"bob", "bob-pass!", bobMfaSecret⟩)
  let (_, bobMfaTok) ← expectOk "login bob"
    (← client.session.auth.login none ⟨"bob", "bob-pass!"⟩)
  let (_, bobTok) ← expectOk "mfa bob"
    (← client.session.auth.mfa bobMfaTok ⟨deriveMfaCode bobMfaSecret mfaStep⟩)
  let bobGet ← expectOk "bob get alice entry" (← client.session.entries.get bobTok "bob" entryId)
  let bobUpd ← expectOk "bob update alice entry"
    (← client.session.entries.update bobTok "bob" entryId ⟨"pwn", "bob", "enc:x", 2⟩)
  let bobDel ← expectOk "bob delete alice entry" (← client.session.entries.delete bobTok entryId)
  let ⟨bobEntries, _⟩ ← expectOk "bob list entries" (← client.session.entries.list bobTok "bob")
  expect "IDOR prevented across GET/PUT/DELETE/LIST"
    (bobGet == .error .notFound && bobUpd == .error .notFound &&
     bobDel == .error .notFound && bobEntries.isEmpty)
  let tasks ← (List.range 6).mapM fun i ↦ IO.asTask do
    let res ← client.session.entries.create bobTok "bob"
      ⟨s!"concurrent-{i}", "bob", s!"enc:c-{i}"⟩
    pure (match res with | .ok (.ok _) => true | _ => false)
  let mut allOk := true
  for t in tasks do allOk := allOk && (← IO.ofExcept t.get)
  let ⟨bobConc, _⟩ ← expectOk "bob list concurrent" (← client.session.entries.list bobTok "bob")
  expect "6 concurrent TCP creates persist cleanly" (allOk && bobConc.length == 6)
  pure bobTok

private def verifyLifecycleAndLogout (client : VaultClient) (aliceTok bobTok : KeyedToken) :
    IO (KeyedToken × KeyedToken) := do
  let ((), lockedTok) ← expectOk "lock alice" (← client.session.lifecycle.lock aliceTok)
  expect "replaying pre-lock token -> AuthError.replayed" <|
    match ← client.session.lifecycle.lock aliceTok with
    | .error (.auth .replayed) => true | _ => false
  expect "borrowing pre-lock token -> AuthError.replayed" <|
    match ← client.session.entries.list aliceTok "alice" with
    | .error (.auth .replayed) => true | _ => false
  expect "GET /vault/entries while locked -> 403 forbidden" <|
    match ← client.session.entries.list lockedTok "alice" with
    | .error (.auth (.badRequest .forbidden)) => true | _ => false
  let (unlockRes, aliceTokB) ← expectOk "unlock alice"
    (← client.session.lifecycle.unlock lockedTok ⟨"alice-pass!"⟩)
  expect "unlock succeeds" (unlockRes == .ok ())
  expect "POST /vault/export in active -> 403 forbidden" <|
    match ← client.session.lifecycle.exportVault aliceTokB "alice" with
    | .error (.auth (.badRequest .forbidden)) => true | _ => false
  let (stepUpRes, stepUpTok) ← expectOk "step-up"
    (← client.session.lifecycle.stepUp aliceTokB ⟨"alice-pass!"⟩)
  expect "step-up succeeds" (stepUpRes == .ok ())
  let (⟨exported, _⟩, aliceTokC) ← expectOk "export vault"
    (← client.session.lifecycle.exportVault stepUpTok "alice")
  expect "export returns alice's v2 entry"
    (exported.owner == "alice" && exported.entries.length == 1 &&
     exported.entries.head?.map (·.ciphertext) == some "enc:secret-2")
  expect "replaying single-use stepUp token -> AuthError.replayed" <|
    match ← client.session.lifecycle.exportVault stepUpTok "alice" with
    | .error (.auth .replayed) => true | _ => false
  let ((), bobClosedTok) ← expectOk "logout bob" (← client.session.auth.logout bobTok)
  let bobReplay ← client.session.auth.logout bobTok
  let bobBorrow ← client.session.entries.list bobTok "bob"
  let bobClosed ← client.session.entries.list bobClosedTok "bob"
  expect "logout rejects replay (409) and closed token (403)"
    ((match bobReplay with | .error (.auth .replayed) => true | _ => false) &&
     (match bobBorrow with | .error (.auth .replayed) => true | _ => false) &&
     (match bobClosed with | .error (.auth (.badRequest .forbidden)) => true | _ => false))
  pure (aliceTokC, stepUpTok)

private def verifyRotationPruneExpiryAndThrottle (baseCfg : VaultServerConfig)
    (krB krBOnly : KeyRing) (fixedTimeSec : Nat) (savedActive savedStepUp : KeyedToken)
    (savedEntryId : Nat) : IO Unit := do
  let aliceK2Tok ← withVaultServer { baseCfg with keyRing := krB } fun srvB ↦ do
    VaultService.withLoopbackClient TokenTextCodec.keyedToken (← getServerPort srvB) fun cB ↦ do
      let got ← expectOk "get entry after rotation"
        (← cB.session.entries.get savedActive "alice" savedEntryId)
      expect "vault entry & k1 token survive restart + rotation" <|
        match got with | .ok ⟨e, _⟩ => e.version == 2 && e.ciphertext == "enc:secret-2" | _ => false
      expect "spent nullifier survives restart + rotation (409)" <|
        match ← cB.session.lifecycle.exportVault savedStepUp "alice" with
        | .error (.auth .replayed) => true | _ => false
      let ((), lockedK2) ← expectOk "lock rotates k1 -> k2"
        (← cB.session.lifecycle.lock savedActive)
      expect "rotated transition minted kid=k2" (lockedK2.kid == "k2")
      let (unlockOk, activeK2) ← expectOk "unlock under k2"
        (← cB.session.lifecycle.unlock lockedK2 ⟨"alice-pass!"⟩)
      expect "unlock under k2 succeeded" (unlockOk == .ok ())
      pure activeK2
  let prunedCfg : VaultServerConfig := { baseCfg with keyRing := krBOnly }
  withVaultServer prunedCfg fun srvPruned ↦ do
    let cPruned :=
      VaultService.loopbackClient TokenTextCodec.keyedToken (← getServerPort srvPruned)
    expect "k2 token accepted after pruning k1" <|
      match ← expectOk "k2 read"
          (← cPruned.session.entries.get aliceK2Tok "alice" savedEntryId) with
      | .ok ⟨e, _⟩ => e.version == 2 | _ => false
    expect "pruned k1 token rejected with AuthError.badToken" <|
      match ← cPruned.session.entries.get savedActive "alice" savedEntryId with
      | .error (.auth (.badToken _)) => true | _ => false
  withVaultServer { prunedCfg with wallClockSec := pure (fixedTimeSec + 10_000) } fun srvExp ↦ do
    let cExp := VaultService.loopbackClient TokenTextCodec.keyedToken (← getServerPort srvExp)
    expect "expired active token -> AuthError.expired (401)" <|
      match ← cExp.session.entries.get aliceK2Tok "alice" savedEntryId with
      | .error (.auth .expired) => true | _ => false
  let tightCfg := { prunedCfg with
    rateLimitPerWindow := 2, authRequestCost := 2, rateLimitWindowMs := 30_000 }
  withVaultServer tightCfg fun srvTight ↦ do
    let cTight := VaultService.loopbackClient TokenTextCodec.keyedToken (← getServerPort srvTight)
    let _ ← expectOk "rl req 1" (← cTight.session.entries.list aliceK2Tok "alice")
    let _ ← expectOk "rl req 2" (← cTight.session.entries.list aliceK2Tok "alice")
    expect "3rd request returns 429 with numeric Retry-After" <|
      match ← cTight.session.entries.list aliceK2Tok "alice" with
      | .error (.rateLimited (some sec)) => sec.toNat?.isSome | _ => false
    let hA ← expectOk "health bypass A" (← cTight.pub.health)
    let hB ← expectOk "health bypass B" (← cTight.pub.health)
    expect "/health bypasses rate limiting" (hA.text == "ok" && hB.text == "ok")

private def verifyZeroSocketTestClient : IO Unit := do
  let dbPath ← makeTempDbPath
  try
    let store ← VaultStore.openDb dbPath .testFast
    let fixedTimeSec : Nat := 1_700_000_000
    let cfg : VaultServerConfig :=
      { dbPath, keyRing := KeyRing.single "mem" "in-memory-test-secret-32-bytes!!".toUTF8
        argon2Params := .testFast, wallClockSec := pure fixedTimeSec }
    let c ← VaultService.testClient TokenTextCodec.keyedToken (vaultApp store cfg)
    expect "testClient health" ((← expectOk "mem health" (← c.pub.health)).text == "ok")
    let regRes ← expectOk "mem register" (← c.pub.register ⟨"eve", "eve-pass!", "eve-mfa"⟩)
    expect "mem register ok" (match regRes with | .ok _ => true | .error _ => false)
    let (_, mfaTok) ← expectOk "mem login" (← c.session.auth.login none ⟨"eve", "eve-pass!"⟩)
    let (_, activeTok) ← expectOk "mem mfa"
      (← c.session.auth.mfa mfaTok ⟨deriveMfaCode "eve-mfa" (fixedTimeSec / 30)⟩)
    let created ← expectOk "mem create"
      (← c.session.entries.create activeTok "eve" ⟨"note", "eve", "enc:mem"⟩)
    let entry ← match created with
      | .ok ⟨e, _⟩ => pure e
      | .error err => throw (IO.userError s!"FAIL mem create: {reprStr err}")
    let ((), lockedTok) ← expectOk "mem lock" (← c.session.lifecycle.lock activeTok)
    let (uRes, unlockedTok) ← expectOk "mem unlock"
      (← c.session.lifecycle.unlock lockedTok ⟨"eve-pass!"⟩)
    expect "mem unlock ok" (uRes == .ok ())
    let (sRes, stepTok) ← expectOk "mem step-up"
      (← c.session.lifecycle.stepUp unlockedTok ⟨"eve-pass!"⟩)
    expect "mem step-up ok" (sRes == .ok ())
    let (⟨ex, _⟩, afterExpTok) ← expectOk "mem export"
      (← c.session.lifecycle.exportVault stepTok "eve")
    expect "mem export contains note"
      (ex.entries.length == 1 && ex.entries.head?.map (·.id) == some entry.id)
    let _ ← expectOk "mem logout" (← c.session.auth.logout afterExpTok)
  finally
    cleanupDb dbPath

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
    let port ← getServerPort srv
    VaultService.withLoopbackClient TokenTextCodec.keyedToken port fun client ↦ do
      let aliceTok ← verifyAuthAndMfa port client mfaStep "alice-mfa-secret" "charlie-mfa-secret"
      let entryA ← verifyCrud client aliceTok
      let bobTok ← verifyIdorAndConcurrency client entryA.id mfaStep "bob-mfa-secret"
      let (aliceTokC, stepUpTok) ← verifyLifecycleAndLogout client aliceTok bobTok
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
    ioCase "runs zero-socket VaultService.testClient lifecycle" verifyZeroSocketTestClient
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
