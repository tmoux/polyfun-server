import LSpec
import PolyFunServer.Sqlite

/-!
# Integration tests for `PolyFunServer.Sqlite`

Covers `:memory:` and on-disk `openDb`, `withStmt` cleanup on thrown errors, `nextNullifierId`
monotonicity under concurrent `IO.asTask` callers, `nullifierHandler` `.burn`/`.check` persistence
across reopen, `Int64` overflow fail-closed semantics, `nullifierCheckHandler`,
`pruneExpiredNullifiers`, and `issueHandler`.
-/

namespace PolyFunServer.SqliteTest

open LSpec PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Sqlite

private def cleanupDb (dbPath : System.FilePath) : IO Unit := do
  for suffix in ["", "-wal", "-shm"] do
    let p : System.FilePath := s!"{dbPath}{suffix}"
    if ← p.pathExists then IO.FS.removeFile p

private def helpersAndWithStmtSpec : Spec :=
  describe "Helpers and withStmt" do
    it "checks Schema.{natToInt64?, hasNoNul, isValidTokenString} bounds" do
      shouldBe (natToInt64? 0) (some 0)
      shouldBe (natToInt64? Int64.maxValue.toNatClampNeg).isSome true
      shouldBe (natToInt64? (Int64.maxValue.toNatClampNeg + 1)).isNone true
      shouldBe (hasNoNul "abc" && !hasNoNul "a\x00c") true
      shouldBe (isValidTokenString "alice_1") true
      shouldBe (isValidTokenString "") false
      shouldBe (isValidTokenString "a b") false
      shouldBe (isValidTokenString "a\nb") false
      shouldBe (isValidTokenString "a\x00b") false
      shouldBe (isValidTokenString (String.ofList (List.replicate 129 'x'))) false
    it "propagates thrown errors cleanly through withStmt" do
      let store ← SqliteStore.openDb ":memory:"
      let threw ← store.withDb fun db ↦ do
        try
          withStmt (α := Unit) db "SELECT 1" fun stmt ↦ do
            let _ ← stmt.step
            throw (IO.userError "boom")
          pure false
        catch _ => pure true
      shouldBe threw true

private def persistenceSpec (dbPath : System.FilePath) : Spec :=
  describe "Persistence and concurrency" do
    it "allocates unique IDs concurrently, persists nullifiers, and fails closed on overflow" do
      let overflowId := Int64.maxValue.toNatClampNeg + 1
      let store1 ← SqliteStore.openDb dbPath
      let tasks ← liftM (m := IO) <| (List.range 8).mapM fun _ ↦ IO.asTask store1.nextNullifierId
      let mut ids : List Nat := []
      for t in tasks do
        ids := (← IO.ofExcept t.get) :: ids
      shouldBe (ids.mergeSort (· ≤ ·)) (List.range 8)
      shouldBe (← store1.nullifierHandler (.burn 42 (some 100))) .fresh
      shouldBe (← store1.nullifierHandler (.burn 42 (some 100))) .spent
      shouldBe (← store1.nullifierHandler (.burn 7 none)) .fresh
      shouldBe (← store1.nullifierHandler (.burn overflowId (some 100))) .spent
      shouldBe (← store1.nullifierCheckHandler overflowId) .spent
      let kr := KeyRing.single "k1" "sqlite-test-signing-key-32-bytes!".toUTF8
      let sealer := Sealer.hmacKeyRing kr (ByteCodec.binary (TokenClaims String Nat Nat))
      let tok ← store1.issueHandler sealer (pure ()) ("alice", some 500)
      shouldBe (match sealer.verify tok with
        | .ok c => c.state == "alice" && c.id == 8 && c.exp == some 500
        | .error _ => false) true
      let store2 ← SqliteStore.openDb dbPath
      shouldBe (← store2.nullifierCheckHandler 42) .spent
      shouldBe (← store2.nullifierCheckHandler 7) .spent
      shouldBe (← store2.pruneExpiredNullifiers overflowId) 0
      shouldBe (← store2.nullifierCheckHandler 42) .spent
      shouldBe (← store2.pruneExpiredNullifiers 100) 1
      shouldBe (← store2.nullifierCheckHandler 42) .fresh
      shouldBe (← store2.nullifierCheckHandler 7) .spent
      shouldBe (← store2.nextNullifierId) 9
      let ns := store2.nullifierStore
      shouldBe (← ns.nextId) 10
      shouldBe (← ns.nullifier (.burn 99 (some 200))) .fresh
      shouldBe (← ns.nullifierCheck 99) .spent
      shouldBe (← ns.pruneExpired 200) 1
      shouldBe (← ns.nullifierCheck 99) .fresh
      let tok2 ← ns.issueHandler sealer (fun _ ↦ pure ()) ("bob", some 600)
      shouldBe (match sealer.verify tok2 with
        | .ok c => c.state == "bob" && c.id == 11 && c.exp == some 600
        | .error _ => false) true

/-- `LSpec` test suite for `PolyFunServer.Sqlite`. -/
def spec (dbPath : System.FilePath) : Spec :=
  describe "PolyFunServer.Sqlite" do
    helpersAndWithStmtSpec
    persistenceSpec dbPath

end PolyFunServer.SqliteTest

/-- Run all `PolyFunServer.Sqlite` tests with temporary database cleanup. -/
def main (args : List String) : IO UInt32 := do
  let tag := PolyFunServer.Schema.base64UrlEncode (← IO.getRandomBytes 8)
  let dbPath : System.FilePath := s!"/tmp/polyfun-sqlite-test-{tag}.db"
  try
    LSpec.lspecMain (PolyFunServer.SqliteTest.spec dbPath) args
  finally
    PolyFunServer.SqliteTest.cleanupDb dbPath
