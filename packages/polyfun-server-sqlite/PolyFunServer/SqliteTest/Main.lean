import PolyFunServer.Sqlite

/-!
# Integration tests for `PolyFunServer.Sqlite`

Covers `:memory:` and on-disk `openDb`, `withStmt` cleanup on thrown errors, `nextTokenId`
monotonicity under concurrent `IO.asTask` callers, `nullifierHandler` `.burn`/`.check` persistence
across reopen, `Int64` overflow fail-closed semantics, `revocationCheckHandler`,
`pruneExpiredNullifiers`, and `issueHandler`.
-/

open PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Sqlite

private def expect (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL: {label}")
  IO.println s!"  ok: {label}"

private def cleanupDb (dbPath : System.FilePath) : IO Unit := do
  for suffix in ["", "-wal", "-shm"] do
    let p : System.FilePath := s!"{dbPath}{suffix}"
    if ← p.pathExists then IO.FS.removeFile p

private def testHelpersAndWithStmt : IO Unit := do
  expect "natToInt64? accepts 0 and maxValue" <|
    natToInt64? 0 == some 0 && (natToInt64? Int64.maxValue.toNatClampNeg).isSome
  expect "natToInt64? rejects overflow" <|
    (natToInt64? (Int64.maxValue.toNatClampNeg + 1)).isNone
  expect "hasNoNul detects NUL bytes" <| hasNoNul "abc" && !hasNoNul "a\x00c"
  expect "isValidIdentifier enforces bounds and printable ASCII" <|
    isValidIdentifier "alice_1" && !isValidIdentifier "" && !isValidIdentifier "a b" &&
      !isValidIdentifier "a\nb" && !isValidIdentifier "a\x00b" &&
      !isValidIdentifier (String.ofList (List.replicate 129 'x'))
  let store ← SqliteStore.openDb ":memory:"
  let threw ← store.withDb fun db ↦ do
    try
      withStmt (α := Unit) db "SELECT 1" fun stmt ↦ do
        let _ ← stmt.step
        throw (IO.userError "boom")
      pure false
    catch _ => pure true
  expect "withStmt propagates thrown error cleanly" threw

private def testPersistenceAndConcurrency (dbPath : System.FilePath) : IO Unit := do
  let overflowId := Int64.maxValue.toNatClampNeg + 1
  let store1 ← SqliteStore.openDb dbPath
  let tasks ← (List.range 8).mapM fun _ ↦ IO.asTask store1.nextTokenId
  let mut ids : List Nat := []
  for t in tasks do
    ids := (← IO.ofExcept t.get) :: ids
  let sorted := ids.mergeSort (· ≤ ·)
  expect "8 concurrent nextTokenId calls yield unique 0..7" (sorted == List.range 8)
  let rBurn1 ← store1.nullifierHandler (.burn 42 (some 100))
  let rBurn2 ← store1.nullifierHandler (.burn 42 (some 100))
  let rBurnPerm ← store1.nullifierHandler (.burn 7 none)
  let rBurnOv ← store1.nullifierHandler (.burn overflowId (some 100))
  let rChkOv ← store1.revocationCheckHandler overflowId
  expect "burn returns fresh once, spent on replay, and fails closed on overflow" <|
    rBurn1 == .fresh && rBurn2 == .spent && rBurnPerm == .fresh &&
      rBurnOv == .spent && rChkOv == .spent
  let kr := KeyRing.single "k1" "sqlite-test-signing-key-32-bytes!".toUTF8
  let sealer := Sealer.hmacKeyRing kr (ByteCodec.binary (TokenClaims String Nat Nat))
  let ih := store1.issueHandler sealer (pure ())
  let tok ← ih ("alice", some 500)
  let verified := sealer.verify tok
  expect "issueHandler allocates persistent ID 8 and seals claims" <|
    match verified with
    | .ok c => c.state == "alice" && c.id == 8 && c.exp == some 500
    | .error _ => false
  let store2 ← SqliteStore.openDb dbPath
  let chk42 ← store2.revocationCheckHandler 42
  let chk7 ← store2.revocationCheckHandler 7
  let prunedOv ← store2.pruneExpiredNullifiers overflowId
  let chk42AfterOv ← store2.revocationCheckHandler 42
  let pruned ← store2.pruneExpiredNullifiers 100
  let chk42After ← store2.revocationCheckHandler 42
  let chk7After ← store2.revocationCheckHandler 7
  let idAfter ← store2.nextTokenId
  expect "nullifiers and counter survive reopen; prune fails closed on overflow" <|
    chk42 == .spent && chk7 == .spent && prunedOv == 0 && chk42AfterOv == .spent &&
      pruned == 1 && chk42After == .fresh && chk7After == .spent && idAfter == 9

/-- Run all `PolyFunServer.Sqlite` tests. -/
def main : IO UInt32 := do
  let tag := PolyFunServer.Schema.base64UrlEncode (← IO.getRandomBytes 8)
  let dbPath : System.FilePath := s!"/tmp/polyfun-sqlite-test-{tag}.db"
  try
    IO.println "Running PolyFunServer.Sqlite tests..."
    testHelpersAndWithStmt
    testPersistenceAndConcurrency dbPath
    cleanupDb dbPath
    IO.println "All PolyFunServer.Sqlite tests passed!"
    return 0
  catch err =>
    cleanupDb dbPath
    IO.eprintln s!"Test failure: {err}"
    return 1
