module

public import Std.Sync.Mutex
public import SQLite
public import PolyFunServer.Core
public import PolyFunServer.Seal
public import PolyFunServer.Auth

/-!
# Shared SQLite store and persistent authentication effect handlers

Provides reusable SQLite primitives protected by `Std.Mutex SQLite` with WAL journaling,
foreign-key enforcement, owner-only (`0600`) file permissions, fail-closed `Int64` and NUL-byte
guards, and exception-safe prepared-statement reset (`withStmt`):

* `natToInt64?`, `hasNoNul`, `isValidIdentifier`.
* `withStmt`: prepares a statement and always resets it in `finally`.
* `SqliteStore`: initializes `spent_nullifiers` and `token_counter`, runs serialized actions
  (`withDb`) and transactions (`withTx`), allocates monotonic token IDs (`nextTokenId`), prunes
  expired nullifiers fail-closed (`pruneExpiredNullifiers`), and implements `nullifierHandler`,
  `revocationCheckHandler`, `tokenStore`, and `issueHandler`.
-/

@[expose] public section

namespace PolyFunServer.Sqlite

open PFunctor PolyFunServer.Core PolyFunServer.Seal PolyFunServer.Auth

/-- Checked conversion from `Nat` to signed `Int64`, rejecting values `> Int64.maxValue` to
prevent silent 64-bit wraparound in SQLite integer bindings. -/
def natToInt64? (n : Nat) : Option Int64 :=
  if n ≤ Int64.maxValue.toNatClampNeg then some (Int64.ofNat n) else none

/-- Check that `s` contains no NUL (`'\x00'`) byte (which C SQLite text bindings would
truncate). -/
def hasNoNul (s : String) : Bool :=
  !s.any (· == '\x00')

/-- Validate an identifier such as a username: non-empty, bounded UTF-8 byte length, and free
of ASCII control characters or whitespace (including `'\x00'`, `'\n'`, `'\r'`). -/
def isValidIdentifier (s : String) (maxBytes : Nat := 128) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ maxBytes &&
    !s.any fun c ↦ c.toNat ≤ 0x20 || c.toNat == 0x7f

/-- Prepare `sql` against `db`, execute `act`, and always call `stmt.reset` on exit or error. -/
def withStmt {α : Type} (db : SQLite) (sql : String) (act : SQLite.Stmt → IO α) : IO α := do
  let stmt ← db.prepare sql
  try act stmt finally stmt.reset

/-- Thread-safe SQLite store managing shared connection access, token IDs, and nullifiers. -/
structure SqliteStore where
  /-- Serialized access to the underlying SQLite connection. -/
  dbMutex : Std.Mutex SQLite

namespace SqliteStore

/-- Baseline SQL DDL enabling WAL journaling, foreign keys, `spent_nullifiers`, and
`token_counter`. -/
def authSchemaSql : String :=
  "PRAGMA journal_mode = WAL;
   PRAGMA synchronous = NORMAL;
   PRAGMA foreign_keys = ON;
   CREATE TABLE IF NOT EXISTS spent_nullifiers (
     token_id INTEGER PRIMARY KEY,
     expires_at INTEGER
   );
   CREATE INDEX IF NOT EXISTS idx_spent_nullifiers_expires_at
     ON spent_nullifiers(expires_at);
   CREATE TABLE IF NOT EXISTS token_counter (
     id INTEGER PRIMARY KEY CHECK (id = 1),
     next_id INTEGER NOT NULL
   );
   INSERT OR IGNORE INTO token_counter (id, next_id) VALUES (1, 0);"

/-- Restrict an existing file to owner read/write (`0600`) permissions. -/
def restrictOwnerOnly (p : System.FilePath) : IO Unit := do
  if (← p.pathExists) then
    IO.setAccessRights p { user := { read := true, write := true } }

/-- Open (or create) a SQLite database at `path`, restrict on-disk database and WAL sidecar
files to owner-only (`0600`) permissions, and initialize `authSchemaSql` plus any
`extraSchemaSql`. -/
def openDb (path : System.FilePath) (extraSchemaSql : String := "")
    (busyTimeoutMs : Int32 := 5000) : IO SqliteStore := do
  let onDisk := path.toString != ":memory:"
  if onDisk && !(← path.pathExists) then
    IO.FS.writeFile path ""
    restrictOwnerOnly path
  let db ← SQLite.open path (busyTimeoutMs := busyTimeoutMs)
  if onDisk then
    restrictOwnerOnly path
  db.exec authSchemaSql
  if !extraSchemaSql.isEmpty then
    db.exec extraSchemaSql
  if onDisk then
    restrictOwnerOnly (path.toString ++ "-wal")
    restrictOwnerOnly (path.toString ++ "-shm")
  pure ⟨← Std.Mutex.new db⟩

/-- Run a database action under the store's mutex. -/
def withDb {α : Type} (store : SqliteStore) (act : SQLite → IO α) : IO α :=
  store.dbMutex.atomically do
    let db ← get
    liftM (act db)

/-- Run a database action inside a SQLite transaction under the store's mutex. -/
def withTx {α : Type} (store : SqliteStore) (act : SQLite → IO α)
    (mode : SQLite.TransactionMode := .immediate) : IO α :=
  store.withDb fun db ↦ db.transaction (act db) (mode := mode)

/-- Atomically allocate the next monotonic token ID from `token_counter`. -/
def nextTokenId (store : SqliteStore) : IO Nat :=
  store.withDb fun db ↦
    withStmt db
      "UPDATE token_counter SET next_id = next_id + 1
       WHERE id = 1 AND next_id < 9223372036854775807
       RETURNING next_id - 1" fun stmt ↦ do
      if (← stmt.step) then
        pure (← stmt.columnInt64 0).toNatClampNeg
      else
        throw (IO.userError "token_counter unavailable or exhausted")

/-- Delete expired rows from `spent_nullifiers` (`expires_at <= nowSec`). Fails closed
(returning `0` without deleting any rows) if `nowSec` exceeds signed `Int64` range. -/
def pruneExpiredNullifiers (store : SqliteStore) (nowSec : Nat) : IO Nat := do
  let some cutoff64 := natToInt64? nowSec
    | return 0
  store.withDb fun db ↦
    withStmt db
      "DELETE FROM spent_nullifiers WHERE expires_at IS NOT NULL AND expires_at <= ?1" fun stmt ↦ do
      stmt.bindInt64 1 cutoff64
      stmt.exec
      pure (← db.changes).toNatClampNeg

/-- Persistent SQLite `NullifierE Nat Nat` handler: `.burn` atomically inserts `tokId` into
`spent_nullifiers` and `.check` performs a read-only lookup. Fails closed (returning `.spent`)
when `tokId` exceeds signed `Int64` range; binds `NULL` if `exp?` is `none` or overflows. -/
@[simps]
def nullifierHandler (store : SqliteStore) : Handler IO (NullifierE Nat Nat) where
  toFun
    | .burn tokId exp? => do
      let some id64 := natToInt64? tokId
        | return .spent
      store.withDb fun db ↦
        withStmt db
          "INSERT OR IGNORE INTO spent_nullifiers (token_id, expires_at) VALUES (?1, ?2)"
          fun stmt ↦ do
          stmt.bindInt64 1 id64
          match exp? >>= natToInt64? with
          | some exp64 => stmt.bindInt64 2 exp64
          | none => stmt.bindNull 2
          stmt.exec
          pure (if (← db.changes) > 0 then .fresh else .spent)
    | .check tokId => do
      let some id64 := natToInt64? tokId
        | return .spent
      store.withDb fun db ↦
        withStmt db "SELECT 1 FROM spent_nullifiers WHERE token_id = ?1 LIMIT 1" fun stmt ↦ do
          stmt.bindInt64 1 id64
          pure (if (← stmt.step) then .spent else .fresh)

/-- Read-only `RevocationCheckE Nat` handler delegating to `nullifierHandler (.check tokId)`. -/
@[simps]
def revocationCheckHandler (store : SqliteStore) : Handler IO (RevocationCheckE Nat) where
  toFun tokId := store.nullifierHandler (.check tokId)

/-- Persistent SQLite `TokenStore Nat Nat` bundling nullifiers, revocation checks, token ID
allocation, and fail-closed expired nullifier pruning. -/
def tokenStore (store : SqliteStore) : TokenStore IO Nat Nat where
  nullifier := store.nullifierHandler
  revocationCheck := store.revocationCheckHandler
  nextId := store.nextTokenId
  pruneExpired := store.pruneExpiredNullifiers

/-- Persistent SQLite `IssueE S Nat Tok` handler: atomically allocates a monotonic token ID,
samples a fresh seed outside the database lock, and seals `TokenClaims`. -/
@[simps!]
def issueHandler {S Tok Seed TokErr : Type} (store : SqliteStore)
    (sealer : Sealer (TokenClaims S Nat Nat) Tok Seed TokErr) (mkSeed : IO Seed) :
    Handler IO (IssueE S Nat Tok) :=
  store.tokenStore.issueHandler sealer (fun _ ↦ mkSeed)

end SqliteStore

end PolyFunServer.Sqlite
