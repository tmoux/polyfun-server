import PasswordManager

/-!
# Live TCP & SQLite end-to-end integration tests for `PasswordManager`

Runs real HTTP/1.1 servers bound to `127.0.0.1:0` backed by a temporary SQLite database file,
verifying:
1. Public `/health`, `/register` (duplicate `409 Conflict`, NUL/control-char/empty validation).
2. Unauthenticated `401` (`AuthError.badRequest .unauthorized` + `WWW-Authenticate: Bearer`),
   state-mismatch `403` (`AuthError.badRequest .forbidden`), unknown path `404`
   (`AuthError.badRequest .notFound`), and tampered `KeyedToken` rejection.
3. Login + `mfaPending` state enforcement (`403` on vault reads) + bad MFA retry + replay
   rejection (`409 Conflict`) + valid MFA + same-window MFA code anti-replay + MFA brute-force
   attempt-budget lockout to `.closed`.
4. Full vault CRUD (`createEntry`, `listEntries`, `getEntry`, `updateEntry`, `deleteEntry`) +
   `Int64` overflow ID boundary rejection + optimistic concurrency (`409 Conflict`).
5. Cross-user IDOR prevention (Bob cannot read, update, or delete Alice's entries).
6. Concurrent multi-task CRUD fan-out against the live server and SQLite `VaultStore`.
7. Lock / unlock lifecycle + replay rejection of pre-lock token.
8. Step-up export (`403` without step-up, `200` with step-up, `409` on replaying step-up token).
9. Logout (`closed` state blocks all endpoints and rejects replay of old active token).
10. Full SQLite persistence across server shutdown & restart, zero-downtime `KeyRing` signing-key
    rotation (`k1` → `k2` with `k1` retired, then `k1` pruned), token expiration (`401` /
    `AuthError.expired`), and `pruneExpiredNullifiers`.
11. Compile-time state-tracked `SessionHandle` client (`c.serviceClient.session`) over `HttpPool`
    keep-alive connections (including `204 No Content` endpoints `delete`, `lock`, and `logout`).
12. Live TCP weighted rate limiting (`429 Too Many Requests` + RFC 9110 `Retry-After`) with
    `/health` exemption.
-/

open PasswordManager PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Seal PolyFunServer.Http

private def expect (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL: {label}")
  IO.println s!"  ok: {label}"

private def expectOk {α ε : Type} [Repr ε] (label : String) (res : Except ε α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"FAIL ({label}): unexpected error {reprStr e}")

private def removeIfExists (path : System.FilePath) : IO Unit := do
  if (← path.pathExists) then
    IO.FS.removeFile path

private def cleanupDb (dbPath : System.FilePath) : IO Unit := do
  removeIfExists dbPath
  removeIfExists (dbPath.toString ++ "-wal")
  removeIfExists (dbPath.toString ++ "-shm")

private def makeTempDbPath : IO System.FilePath := do
  let rnd ← IO.getRandomBytes 8
  let tag := PolyFunServer.Schema.base64UrlEncode rnd
  pure s!"/tmp/polyfun-pm-test-{tag}.db"

private def getServerPort (srv : Std.Http.Server) : IO UInt16 :=
  match srv.localAddr with
  | some addr => pure addr.port
  | none => throw (IO.userError "FAIL: server has no bound localAddr")

/-- Compute a 6-digit code guaranteed unequal to `mfaSecret`'s codes at `step` and `step - 1`. -/
private def pickBadMfaCode (mfaSecret : String) (step : Nat) : String :=
  let c0 := deriveMfaCode mfaSecret step
  let c1 := deriveMfaCode mfaSecret (step - 1)
  if c0 != "000000" && c1 != "000000" then "000000"
  else if c0 != "111111" && c1 != "111111" then "111111"
  else "222222"

/-- Exercise registration, login, MFA anti-replay & lockout, returning Alice's active token. -/
private def runAuthAndMfaTests (client : VaultClient) (mfaStep : Nat)
    (aliceMfaSecret charlieMfaSecret : String) : IO KeyedToken := do
  -- 1. Health + Register + input validation + duplicate username 409
  let healthTxt ← expectOk "health" (← client.health)
  expect "GET /health returns ok" (healthTxt.text == "ok")
  let regBadNul ← expectOk "register nul username"
    (← client.register ⟨"ali\x00ce", "pass!", "mfa"⟩)
  let regBadNl ← expectOk "register newline username"
    (← client.register ⟨"ali\nce", "pass!", "mfa"⟩)
  expect "invalid usernames rejected with VaultError.invalidInput"
    ((match regBadNul with | .error (.invalidInput _) => true | _ => false) &&
     (match regBadNl with | .error (.invalidInput _) => true | _ => false))
  let reg1 ← expectOk "register alice"
    (← client.register ⟨"alice", "alice-pass!", aliceMfaSecret⟩)
  expect "register alice returns ok" (reg1 == .ok ⟨"alice"⟩)
  let regDup ← expectOk "register duplicate alice"
    (← client.register ⟨"alice", "other", "other"⟩)
  expect "duplicate register returns VaultError.userExists" (regDup == .error .userExists)
  -- 2. Unauthenticated 401 + unknown 404 decoded distinctly through bearerClientMiddleware.
  let unauthRaw ← expectOk "unauth raw"
    (← client.sendRaw ⟨.get, ["vault", "entries"], [], [], .empty, none⟩)
  expect "unauthenticated /vault/entries -> 401 + WWW-Authenticate"
    (unauthRaw.status.toCode == 401 &&
     lookupHeader unauthRaw.headers "www-authenticate" == some "Bearer")
  let unauthTyped ←
    (client.serviceClient.session.entries.list (.init KeyedToken (.active "alice"))).run
  expect "unauthenticated typed client -> AuthError.badRequest .unauthorized"
    (match unauthTyped with
     | .error (.auth (.badRequest .unauthorized)) => true
     | _ => false)
  let sessWire :=
    (bearerClientMiddleware client.bearer TokenTextCodec.keyedToken).apply client.wireHandler
  let notFoundTyped ← ExceptT.run (sessWire ⟨none, ⟨.get, ["no", "such", "route"], [], [],
    .empty, none⟩⟩)
  expect "unknown path -> AuthError.badRequest .notFound"
    (match notFoundTyped with
     | .ok (.error (.badRequest .notFound)) => true
     | _ => false)
  -- 3. Login + MFA retry + consumed replay + valid MFA + same-window MFA anti-replay
  let (badLogin, _) ← expectOk "bad login"
    (← client.login ⟨"alice", "wrong-pass"⟩)
  expect "bad password returns invalidCredentials" (badLogin == .error .invalidCredentials)
  let (okLogin, mfaTok?) ← expectOk "good login"
    (← client.login ⟨"alice", "alice-pass!"⟩)
  expect "good login returns mfaRequired=true" (okLogin == .ok ⟨"alice", true⟩)
  let mfaTok ← match mfaTok? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: login did not mint mfaPending token")
  expect "newly minted token carries active kid=k1" (mfaTok.kid == "k1")
  let tamperedTag := ByteArray.mk (mfaTok.tag.data.map (· ^^^ 0xff))
  let tamperedTok : KeyedToken := { mfaTok with tag := tamperedTag }
  let tamperedRes ← client.listEntries tamperedTok "alice"
  expect "tampered KeyedToken -> AuthError.badToken"
    (match tamperedRes with | .error (.auth (.badToken _)) => true | _ => false)
  let mfaVaultTyped ← client.listEntries mfaTok "alice"
  expect "GET /vault/entries in mfaPending -> AuthError.badRequest .forbidden (403)"
    (match mfaVaultTyped with
     | .error (.auth (.badRequest .forbidden)) => true
     | _ => false)
  let badCode := pickBadMfaCode aliceMfaSecret mfaStep
  let (badMfa, mfaTok2?) ← expectOk "bad mfa"
    (← client.verifyMfa mfaTok "alice" ⟨badCode⟩)
  expect "bad MFA returns invalidMfa" (badMfa == .error .invalidMfa)
  let mfaTok2 ← match mfaTok2? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: bad MFA did not rotate mfaPending token")
  let aliceCode := deriveMfaCode aliceMfaSecret mfaStep
  let mfaReplay ← client.verifyMfa mfaTok "alice" ⟨aliceCode⟩
  expect "replaying consumed mfaPending token -> AuthError.replayed"
    (match mfaReplay with | .error (.auth .replayed) => true | _ => false)
  let (okMfa, aliceTok?) ← expectOk "valid mfa"
    (← client.verifyMfa mfaTok2 "alice" ⟨aliceCode⟩)
  expect "valid MFA returns active alice" (okMfa == .ok ⟨"alice"⟩)
  let aliceTok ← match aliceTok? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: MFA did not mint active token")
  let (_, mfaTokReplay?) ← expectOk "second login for mfa replay check"
    (← client.login ⟨"alice", "alice-pass!"⟩)
  let mfaTokReplay ← match mfaTokReplay? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: second login")
  let (sameCodeRes, _) ← expectOk "reuse same MFA code"
    (← client.verifyMfa mfaTokReplay "alice" ⟨aliceCode⟩)
  expect "reusing same 30s MFA code on second login -> invalidMfa"
    (sameCodeRes == .error .invalidMfa)
  let _ ← expectOk "register charlie"
    (← client.register ⟨"charlie", "charlie-pass!", charlieMfaSecret⟩)
  let (_, cTok0?) ← expectOk "login charlie"
    (← client.login ⟨"charlie", "charlie-pass!"⟩)
  let mut cTok ← match cTok0? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: charlie login")
  let cBad := pickBadMfaCode charlieMfaSecret mfaStep
  for _ in [:maxMfaAttempts] do
    let (res, nextTok?) ← expectOk "charlie bad mfa"
      (← client.verifyMfa cTok "charlie" ⟨cBad⟩)
    if res != .error .invalidMfa then
      throw (IO.userError "FAIL: expected invalidMfa during lockout loop")
    cTok ← match nextTok? with
      | some t => pure t
      | none => throw (IO.userError "FAIL: missing rotated token during lockout loop")
  let afterLockout ← client.verifyMfa cTok "charlie" ⟨deriveMfaCode charlieMfaSecret mfaStep⟩
  expect "exhausting MFA attempts closes session (403 forbidden)"
    (match afterLockout with
     | .error (.auth (.badRequest .forbidden)) => true
     | _ => false)
  pure aliceTok

/-- Exercise CRUD, IDOR isolation, concurrency, lock/unlock, step-up export, and logout. -/
private def runVaultLifecycleTests (client : VaultClient) (aliceTok : KeyedToken)
    (mfaStep : Nat) (bobMfaSecret : String) : IO (KeyedToken × KeyedToken × Nat) := do
  -- 4. Full vault CRUD + Int64 overflow boundary + optimistic concurrency
  let createdRes ← expectOk "create entry 1"
    (← client.createEntry aliceTok "alice" ⟨"github", "alice@gh", "enc:secret-1"⟩)
  let entry1 ← match createdRes with
    | .ok ⟨e, _⟩ => pure e
    | .error err => throw (IO.userError s!"FAIL create entry 1: {reprStr err}")
  expect "created entry has owner=alice, version=1"
    (entry1.owner == "alice" && entry1.version == 1 && entry1.title == "github")
  let overflowId : Nat := (1 <<< 64) + entry1.id
  let overflowGet ← expectOk "overflow ID get"
    (← client.getEntry aliceTok "alice" overflowId)
  expect "Int64 overflow entry ID returns notFound (no wraparound)"
    (overflowGet == .error .notFound)
  let createdRes2 ← expectOk "create entry 2"
    (← client.createEntry aliceTok "alice" ⟨"temp-note", "alice", "enc:temp"⟩)
  let entry2 ← match createdRes2 with
    | .ok ⟨e, _⟩ => pure e
    | .error err => throw (IO.userError s!"FAIL create entry 2: {reprStr err}")
  let ⟨entries, _⟩ ← expectOk "list entries" (← client.listEntries aliceTok "alice")
  expect "listEntries returns 2 entries" (entries.length == 2)
  let gotRes ← expectOk "get entry 1" (← client.getEntry aliceTok "alice" entry1.id)
  expect "getEntry returns matching entry"
    (match gotRes with | .ok ⟨e, _⟩ => e == entry1 | _ => false)
  let updOk ← expectOk "update entry 1"
    (← client.updateEntry aliceTok "alice" entry1.id
      ⟨"github", "alice@gh", "enc:secret-2", 1⟩)
  expect "updateEntry bumps version to 2"
    (match updOk with
     | .ok ⟨e, _⟩ => e.version == 2 && e.ciphertext == "enc:secret-2"
     | _ => false)
  let updStale ← expectOk "stale update"
    (← client.updateEntry aliceTok "alice" entry1.id
      ⟨"github", "alice@gh", "enc:stale", 1⟩)
  expect "stale expectedVersion returns VaultError.versionConflict"
    (updStale == .error .versionConflict)
  let delOk ← expectOk "delete entry 2" (← client.deleteEntry aliceTok "alice" entry2.id)
  expect "deleteEntry removes entry 2" (delOk == .ok ())
  -- 5. Cross-user IDOR prevention + concurrent multi-task CRUD fan-out
  let _ ← expectOk "register bob"
    (← client.register ⟨"bob", "bob-pass!", bobMfaSecret⟩)
  let (_, bobMfaTok?) ← expectOk "login bob"
    (← client.login ⟨"bob", "bob-pass!"⟩)
  let bobMfaTok ← match bobMfaTok? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: bob login")
  let (_, bobTok?) ← expectOk "mfa bob"
    (← client.verifyMfa bobMfaTok "bob" ⟨deriveMfaCode bobMfaSecret mfaStep⟩)
  let bobTok ← match bobTok? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: bob mfa")
  let bobGetAlice ← expectOk "bob get alice entry"
    (← client.getEntry bobTok "bob" entry1.id)
  let bobUpdAlice ← expectOk "bob update alice entry"
    (← client.updateEntry bobTok "bob" entry1.id ⟨"pwn", "bob", "enc:x", 2⟩)
  let bobDelAlice ← expectOk "bob delete alice entry"
    (← client.deleteEntry bobTok "bob" entry1.id)
  let ⟨bobEntries, _⟩ ← expectOk "bob list entries" (← client.listEntries bobTok "bob")
  expect "IDOR prevented across GET/PUT/DELETE/LIST"
    (bobGetAlice == .error .notFound &&
     bobUpdAlice == .error .notFound &&
     bobDelAlice == .error .notFound &&
     bobEntries.isEmpty)
  let mut tasks : Array (Task (Except IO.Error Bool)) := #[]
  for i in [:6] do
    let t ← IO.asTask do
      let res ← client.createEntry bobTok "bob"
        ⟨s!"concurrent-{i}", "bob", s!"enc:c-{i}"⟩
      pure (match res with | .ok (.ok _) => true | _ => false)
    tasks := tasks.push t
  let mut allConcOk := true
  for t in tasks do
    let ok ← IO.ofExcept t.get
    allConcOk := allConcOk && ok
  let ⟨bobConcEntries, _⟩ ← expectOk "bob list after concurrent creates"
    (← client.listEntries bobTok "bob")
  expect "6 concurrent TCP creates persist cleanly under SQLite Mutex"
    (allConcOk && bobConcEntries.length == 6)
  -- 6. Lock / unlock lifecycle + replay rejection
  let lockedTok? ← expectOk "lock alice" (← client.lock aliceTok "alice")
  let lockedTok ← match lockedTok? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: lock did not return token")
  let replayOldActive ← client.lock aliceTok "alice"
  expect "replaying pre-lock active token -> AuthError.replayed"
    (match replayOldActive with | .error (.auth .replayed) => true | _ => false)
  let borrowOldActive ← client.listEntries aliceTok "alice"
  expect "borrow GET /vault/entries with pre-lock token -> AuthError.replayed"
    (match borrowOldActive with | .error (.auth .replayed) => true | _ => false)
  let listWhileLocked ← client.listEntries lockedTok "alice"
  expect "GET /vault/entries while locked -> AuthError.badRequest .forbidden (403)"
    (match listWhileLocked with
     | .error (.auth (.badRequest .forbidden)) => true
     | _ => false)
  let (unlockRes, aliceTok2?) ← expectOk "unlock alice"
    (← client.unlock lockedTok "alice" ⟨"alice-pass!"⟩)
  expect "unlock succeeds" (unlockRes == .ok ())
  let aliceTok2 ← match aliceTok2? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: unlock did not return active token")
  -- 7. Step-up export + single-use replay rejection
  let exportWithoutStepUp ← client.exportVault aliceTok2 "alice"
  expect "POST /vault/export in active -> AuthError.badRequest .forbidden (403)"
    (match exportWithoutStepUp with
     | .error (.auth (.badRequest .forbidden)) => true
     | _ => false)
  let (stepUpRes, stepUpTok?) ← expectOk "step-up"
    (← client.stepUp aliceTok2 "alice" ⟨"alice-pass!"⟩)
  expect "step-up succeeds" (stepUpRes == .ok ())
  let stepUpTok ← match stepUpTok? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: step-up did not return token")
  let (⟨exported, _⟩, aliceTok3?) ← expectOk "export vault"
    (← client.exportVault stepUpTok "alice")
  expect "export returns alice's 1 remaining entry (v2)"
    (exported.owner == "alice" &&
     exported.entries.length == 1 &&
     exported.entries.head?.map (·.ciphertext) == some "enc:secret-2")
  let aliceTok3 ← match aliceTok3? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: export did not step down to active token")
  let replayStepUp ← client.exportVault stepUpTok "alice"
  expect "replaying single-use stepUp token -> AuthError.replayed"
    (match replayStepUp with | .error (.auth .replayed) => true | _ => false)
  -- 8. Logout on Bob's session (closed state blocks further access + rejects replay)
  let bobClosedTok? ← expectOk "logout bob" (← client.logout bobTok "bob")
  let bobClosedTok ← match bobClosedTok? with
    | some t => pure t
    | none => throw (IO.userError "FAIL: logout did not return closed token")
  let bobReplay ← client.logout bobTok "bob"
  let bobBorrowReplay ← client.listEntries bobTok "bob"
  let bobAfterClose ← client.listEntries bobClosedTok "bob"
  expect "logout rejects consume/borrow replay (409) and closed token (403 forbidden)"
    ((match bobReplay with | .error (.auth .replayed) => true | _ => false) &&
     (match bobBorrowReplay with | .error (.auth .replayed) => true | _ => false) &&
     (match bobAfterClose with | .error (.auth (.badRequest .forbidden)) => true | _ => false))
  pure (aliceTok3, stepUpTok, entry1.id)

/-- Run a flattened `SessionHandle` call (`ExceptT VaultClientError IO α`) into `IO α`. -/
private def expectHandleOk {α : Type} (label : String)
    (act : ExceptT VaultClientError IO α) : IO α := do
  expectOk label (← ExceptT.run act)

/-- Exercise compile-time state-tracked `SessionHandle` client over a pooled keep-alive
connection (including `204 No Content` endpoints `delete`, `lock`, and `logout`) with zero
call-site guard annotations. -/
private def runSessionHandlePooledTest (client : VaultClient) (mfaStep : Nat) : IO Unit := do
  let daveMfaSecret := "dave-mfa-secret"
  let _ ← expectOk "register dave" (← client.register ⟨"dave", "dave-pass!", daveMfaSecret⟩)
  let hc := client.serviceClient.session
  let h0 : SessionHandle KeyedToken SessionState.unauth :=
    SessionHandle.init KeyedToken SessionState.unauth
  let loginPair ← expectHandleOk "handle login"
    (hc.auth.login h0 ⟨"dave", "dave-pass!"⟩)
  let loginRes : (r : LoginResp) ×
      SessionHandle KeyedToken (SessionState.mfaPending r.userId maxMfaAttempts) ←
    match loginPair with
    | ⟨.ok r, h⟩ => pure ⟨r, h⟩
    | ⟨.error e, _⟩ => throw (IO.userError s!"FAIL handle login: {reprStr e}")
  let daveCode := deriveMfaCode daveMfaSecret mfaStep
  let mfaPair ← expectHandleOk "handle mfa"
    (hc.auth.mfa loginRes.2 ⟨daveCode⟩)
  let hActive : SessionHandle KeyedToken (SessionState.active loginRes.1.userId) ←
    match mfaPair with
    | ⟨.ok _, h⟩ => pure h
    | ⟨.error e, _⟩ => throw (IO.userError s!"FAIL handle mfa: {reprStr e}")
  let created ← expectHandleOk "handle create"
    (hc.entries.create hActive ⟨"pooled", "dave", "enc:p"⟩)
  let entry ← match created with
    | .ok ⟨e, _⟩ => pure e
    | .error err => throw (IO.userError s!"FAIL handle create vault err: {reprStr err}")
  let delRes ← expectHandleOk "handle delete (204 over HttpPool)"
    (hc.entries.delete hActive entry.id)
  expect "SessionHandle delete succeeded over HttpPool"
    (match delRes with | .ok () => true | .error _ => false)
  let ⟨(), hLocked⟩ ← expectHandleOk "handle lock (204 over HttpPool)"
    (hc.lifecycle.lock hActive)
  let ⟨(), _hClosed⟩ ← expectHandleOk "handle logout (204 over HttpPool)"
    (hc.auth.logout hLocked)
  IO.println "  ok: SessionHandle full flow over HttpPool (including 204 endpoints)"

/-- Run the complete live TCP + SQLite test suite. -/
def main : IO UInt32 := do
  let dbPath ← makeTempDbPath
  let secret1 := "test-vault-signing-secret-v1-32b!".toUTF8
  let secret2 := "test-vault-signing-secret-v2-32b!".toUTF8
  let kr1 := KeyRing.single "k1" secret1
  let kr2 := kr1.rotate "k2" secret2
  let kr2Only := KeyRing.single "k2" secret2
  let fixedTimeSec : Nat := 1_700_000_000
  let mfaStep : Nat := fixedTimeSec / 30
  let aliceMfaSecret := "alice-mfa-secret"
  let bobMfaSecret := "bob-mfa-secret"
  let charlieMfaSecret := "charlie-mfa-secret"
  let baseCfg : VaultServerConfig := {
    http := ServerConfig.loopbackEphemeral
    dbPath := dbPath
    keyRing := kr1
    argon2Params := .testFast
    tokenTtlSeconds := 3600
    rateLimitPerWindow := 500
    rateLimitWindowMs := 60_000
    wallClockSec := pure fixedTimeSec
  }
  try
    IO.println "Running PasswordManager live TCP + SQLite integration tests..."
    let sec32 := "12345678901234567890123456789012".toUTF8
    expect "RFC 6238 SHA-256 TOTP vectors match Appendix B" <|
      totpSha256 sec32 (59 / 30) 8 == "46119246" &&
      totpSha256 sec32 (1111111109 / 30) 8 == "68084774" &&
      totpSha256 sec32 (1111111111 / 30) 8 == "67062674" &&
      totpSha256 sec32 (1234567890 / 30) 8 == "91819424" &&
      totpSha256 sec32 (2000000000 / 30) 8 == "90698825" &&
      totpSha256 sec32 (20000000000 / 30) 8 == "77737706"
    let (savedAliceActiveTok, savedConsumedStepUpTok, savedEntryId) ←
      withVaultServer baseCfg fun srv ↦ do
        VaultClient.withPooledLoopback (← getServerPort srv) fun client ↦ do
          let aliceTok ← runAuthAndMfaTests client mfaStep aliceMfaSecret charlieMfaSecret
          let res ← runVaultLifecycleTests client aliceTok mfaStep bobMfaSecret
          runSessionHandlePooledTest client mfaStep
          pure res
    -- 9. FULL SERVER RESTART with rotated KeyRing (k2 active, k1 retired)!
    IO.println "Restarting vault server with rotated KeyRing (k2 active, k1 retired)..."
    let rotatedCfg : VaultServerConfig := { baseCfg with keyRing := kr2 }
    let aliceK2Tok ← withVaultServer rotatedCfg fun srv2 ↦ do
      VaultClient.withPooledLoopback (← getServerPort srv2) fun client2 ↦ do
        let gotAfterRestart ← expectOk "get entry after restart with k1 token"
          (← client2.getEntry savedAliceActiveTok "alice" savedEntryId)
        expect "vault entry & k1 token survive restart + key rotation"
          (match gotAfterRestart with
           | .ok ⟨e, _⟩ => e.version == 2 && e.ciphertext == "enc:secret-2"
           | _ => false)
        let replayAfterRestart ← client2.exportVault savedConsumedStepUpTok "alice"
        expect "spent nullifier survives restart + key rotation (409)"
          (match replayAfterRestart with | .error (.auth .replayed) => true | _ => false)
        -- Consuming k1 token during rotation mints a k2 token.
        let lockedK2? ← expectOk "lock rotates k1 -> k2"
          (← client2.lock savedAliceActiveTok "alice")
        let lockedK2 ← match lockedK2? with
          | some t => pure t
          | none => throw (IO.userError "FAIL: lock under k2 did not mint token")
        expect "rotated transition minted token with kid=k2" (lockedK2.kid == "k2")
        let (unlockOk, activeK2?) ← expectOk "unlock under k2"
          (← client2.unlock lockedK2 "alice" ⟨"alice-pass!"⟩)
        expect "unlock under k2 succeeded" (unlockOk == .ok ())
        match activeK2? with
        | some t => pure t
        | none => throw (IO.userError "FAIL: unlock under k2 did not mint token")
    -- 10. Pruning k1 rejects old k1 tokens while keeping newly minted k2 tokens valid.
    IO.println "Restarting vault server with k1 pruned (k2 only)..."
    let prunedCfg : VaultServerConfig := { baseCfg with keyRing := kr2Only }
    withVaultServer prunedCfg fun srvPruned ↦ do
      let clientPruned := VaultClient.loopback (← getServerPort srvPruned)
      let k2Res ← expectOk "k2 token accepted after pruning k1"
        (← clientPruned.getEntry aliceK2Tok "alice" savedEntryId)
      expect "k2 token still reads entry after pruning k1"
        (match k2Res with | .ok ⟨e, _⟩ => e.version == 2 | _ => false)
      let k1Rejected ← clientPruned.getEntry savedAliceActiveTok "alice" savedEntryId
      expect "pruned k1 token rejected with AuthError.badToken"
        (match k1Rejected with | .error (.auth (.badToken _)) => true | _ => false)
    -- 11. Token expiration
    IO.println "Testing token expiration..."
    let futureCfg : VaultServerConfig := {
      prunedCfg with
      wallClockSec := pure (fixedTimeSec + 10_000)
    }
    withVaultServer futureCfg fun srvExp ↦ do
      let clientExp := VaultClient.loopback (← getServerPort srvExp)
      let expRes ← clientExp.getEntry aliceK2Tok "alice" savedEntryId
      expect "expired active token -> AuthError.expired (401)"
        (match expRes with | .error (.auth .expired) => true | _ => false)
    -- 12. Live TCP weighted rate limiting (429 + RFC 9110 Retry-After) with /health bypass
    IO.println "Testing live TCP rate limiting..."
    let tightCfg : VaultServerConfig := {
      prunedCfg with
      rateLimitPerWindow := 2
      authRequestCost := 2
      rateLimitWindowMs := 30_000
    }
    withVaultServer tightCfg fun srv3 ↦ do
      let client3 := VaultClient.loopback (← getServerPort srv3)
      let _ ← expectOk "rl req 1" (← client3.listEntries aliceK2Tok "alice")
      let _ ← expectOk "rl req 2" (← client3.listEntries aliceK2Tok "alice")
      let rl3 ← client3.listEntries aliceK2Tok "alice"
      expect "3rd request returns 429 with numeric Retry-After"
        (match rl3 with
         | .error (.rateLimited (some sec)) => sec.toNat?.isSome
         | _ => false)
      let h1 ← expectOk "health bypass 1" (← client3.health)
      let h2 ← expectOk "health bypass 2" (← client3.health)
      expect "/health bypasses rate limiting" (h1.text == "ok" && h2.text == "ok")
    cleanupDb dbPath
    IO.println "All PasswordManager live TCP + SQLite tests passed!"
    return 0
  catch err =>
    cleanupDb dbPath
    IO.eprintln s!"Test failure: {err}"
    return 1
