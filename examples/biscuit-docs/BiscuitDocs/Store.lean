import Std.Sync.Mutex
import SQLite
import PolyFunServer.Auth.Http
import BiscuitDocs.Keys

/-!
# Persistent SQLite store for BiscuitDocs

Backed by `leansqlite` (`SQLite`) protected by `Std.Mutex SQLite` with WAL journaling and
foreign-key enforcement. Persists:
* `users`: account username, role, random salt, and iterated HMAC-SHA256 password hash.
* `docs`: user-owned documents with optimistic concurrency `version`.
* `spent_nullifiers`: revoked/consumed Biscuit token IDs indexed by `expires_at`.
* `token_counter`: monotonic token ID allocator preventing ID collisions across restarts.

All SQL statements use bound parameters (`Stmt.bindText`, `Stmt.bindInt64`) with NUL-byte and
signed 64-bit integer range checks.
-/

namespace BiscuitDocs

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Auth

/-- Encode `Role` for SQLite storage. -/
def roleToText : Role → String
  | .member => "member"
  | .admin => "admin"

/-- Decode `Role` from SQLite storage. -/
def roleOfText? : String → Option Role
  | "member" => some .member
  | "admin" => some .admin
  | _ => none

/-- Thread-safe SQLite-backed store for users, documents, nullifiers, and token counters. -/
structure DocStore where
  /-- Serialized access to the SQLite connection. -/
  dbMutex : Std.Mutex SQLite

namespace DocStore

/-- SQL DDL initializing all four persistent tables and indexes. -/
def schemaSql : String :=
  "PRAGMA journal_mode = WAL;
   PRAGMA synchronous = NORMAL;
   PRAGMA foreign_keys = ON;
   CREATE TABLE IF NOT EXISTS users (
     username TEXT PRIMARY KEY,
     role TEXT NOT NULL,
     salt_b64 TEXT NOT NULL,
     hash_b64 TEXT NOT NULL
   );
   CREATE TABLE IF NOT EXISTS docs (
     id INTEGER PRIMARY KEY AUTOINCREMENT,
     owner TEXT NOT NULL,
     title TEXT NOT NULL,
     body TEXT NOT NULL,
     version INTEGER NOT NULL DEFAULT 1,
     FOREIGN KEY(owner) REFERENCES users(username) ON DELETE CASCADE
   );
   CREATE INDEX IF NOT EXISTS idx_docs_owner ON docs(owner);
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

/-- Open (or create) the SQLite database at `path`, restrict file permissions to `0600` for
on-disk files, and initialize its schema. -/
def openDb (path : System.FilePath) : IO DocStore := do
  let restrictOwnerOnly (p : System.FilePath) : IO Unit := do
    if (← p.pathExists) then
      IO.setAccessRights p { user := { read := true, write := true } }
  let db ← SQLite.open path (busyTimeoutMs := 5000)
  if path.toString != ":memory:" then
    restrictOwnerOnly path
  db.exec schemaSql
  if path.toString != ":memory:" then
    restrictOwnerOnly (path.toString ++ "-wal")
    restrictOwnerOnly (path.toString ++ "-shm")
  let dbMutex ← Std.Mutex.new db
  pure ⟨dbMutex⟩

/-- Run a database action under the store's mutex. -/
def withDb {α : Type} (store : DocStore) (act : SQLite → IO α) : IO α :=
  store.dbMutex.atomically do
    let db ← get
    liftM (act db)

/-- Validate document title and body fields. -/
private def validateDocFields (title body : String) : Except DocError Unit :=
  if !validTitle title then
    .error (.invalidInput "title must be 1..256 bytes without NUL")
  else if !validBody body then
    .error (.invalidInput "body must be at most 65536 bytes without NUL")
  else
    .ok ()

/-- Decode a 5-column `docs` row from a stepped `SQLite.Stmt`. -/
private def readDocRow (stmt : SQLite.Stmt) : IO DocRecord := do
  let id ← stmt.columnInt64 0
  let owner ← stmt.columnText 1
  let title ← stmt.columnText 2
  let body ← stmt.columnText 3
  let version ← stmt.columnInt64 4
  pure ⟨id.toNatClampNeg, owner, title, body, version.toNatClampNeg⟩

/-- Force evaluation of a dummy password verification inside `IO` so the compiler cannot
dead-code-eliminate the KDF work on missing or invalid usernames. -/
private def runDummyPasswordVerify (candidate : String) : IO Unit := do
  if verifyPasswordHash dummyPasswordSalt candidate dummyPasswordHash then
    let _ ← IO.monoNanosNow
    pure ()

/-- Register a new user account with a random salt, stretched password hash, and `.member` role. -/
def registerUser (store : DocStore) (req : RegisterReq) :
    IO (Except DocError RegisterResp) := do
  if !validUsername req.username then
    return .error (.invalidInput
      "username must be 1..128 bytes with no whitespace or control characters")
  if !validPassword req.password then
    return .error (.invalidInput "password must be 1..1024 bytes without NUL")
  let salt ← generateSalt
  let hash := derivePasswordHash salt req.password
  store.withDb fun db ↦ do
    let stmt ← db.prepare
      "INSERT OR IGNORE INTO users (username, role, salt_b64, hash_b64)
       VALUES (?1, ?2, ?3, ?4)"
    stmt.bindText 1 req.username
    stmt.bindText 2 (roleToText .member)
    stmt.bindText 3 salt
    stmt.bindText 4 hash
    stmt.exec
    if (← db.changes) == 0 then
      pure (.error .userExists)
    else
      pure (.ok ⟨req.username, .member⟩)

/-- Update an existing user's role out-of-band (never exposed as an unauthenticated HTTP route).
Returns `true` if a matching user row was updated. -/
def setUserRole (store : DocStore) (username : String) (role : Role) : IO Bool :=
  store.withDb fun db ↦ do
    let stmt ← db.prepare "UPDATE users SET role = ?1 WHERE username = ?2"
    stmt.bindText 1 (roleToText role)
    stmt.bindText 2 username
    stmt.exec
    pure ((← db.changes) > 0)

/-- Verify a user's password in constant time and return their assigned `Role` on success.
Performs a dummy hash computation when the username is missing or invalid. -/
def verifyUser (store : DocStore) (username password : String) : IO (Option Role) := do
  if !validUsername username || !validPassword password then
    runDummyPasswordVerify "invalid-input-dummy"
    return none
  let rec? ← store.withDb fun db ↦ do
    let stmt ← db.prepare
      "SELECT role, salt_b64, hash_b64 FROM users WHERE username = ?1 LIMIT 1"
    stmt.bindText 1 username
    if (← stmt.step) then
      let roleTxt ← stmt.columnText 0
      let salt ← stmt.columnText 1
      let hash ← stmt.columnText 2
      stmt.reset
      pure (some (roleTxt, salt, hash))
    else
      stmt.reset
      pure none
  match rec? with
  | none =>
    runDummyPasswordVerify password
    pure none
  | some (roleTxt, salt, hash) =>
    if verifyPasswordHash salt password hash then
      pure (roleOfText? roleTxt)
    else
      pure none

/-- List all document summaries owned by `uid`, statically proven owned by `uid`. -/
def listDocs (store : DocStore) (uid : String) : IO (OwnedDocList uid) :=
  store.withDb fun db ↦ do
    let stmt ← db.prepare
      "SELECT id, owner, title, version FROM docs WHERE owner = ?1 ORDER BY id ASC"
    stmt.bindText 1 uid
    let mut acc : List DocSummary := []
    while (← stmt.step) do
      let id ← stmt.columnInt64 0
      let owner ← stmt.columnText 1
      let title ← stmt.columnText 2
      let version ← stmt.columnInt64 3
      acc := ⟨id.toNatClampNeg, owner, title, version.toNatClampNeg⟩ :: acc
    stmt.reset
    let rows := acc.reverse
    if h : rows.all (fun d ↦ d.owner == uid) = true then
      pure ⟨rows, h⟩
    else
      throw (IO.userError s!"SQLite ownership invariant violated for user {uid}")

/-- Create a new document owned by `uid` (`version = 1`). -/
def createDoc (store : DocStore) (uid : String) (req : CreateDocReq) :
    IO (Except DocError (OwnedDoc uid)) := do
  match validateDocFields req.title req.body with
  | .error e => return .error e
  | .ok () =>
    store.withDb fun db ↦ do
      let stmt ← db.prepare
        "INSERT INTO docs (owner, title, body, version)
         VALUES (?1, ?2, ?3, 1)
         RETURNING id"
      stmt.bindText 1 uid
      stmt.bindText 2 req.title
      stmt.bindText 3 req.body
      if (← stmt.step) then
        let id64 ← stmt.columnInt64 0
        stmt.reset
        let doc : DocRecord := ⟨id64.toNatClampNeg, uid, req.title, req.body, 1⟩
        pure (.ok ⟨doc, rfl⟩)
      else
        stmt.reset
        throw (IO.userError "failed to insert document row")

/-- Fetch a single document owned by `uid` (returns `.error .notFound` on missing or foreign). -/
def getDoc (store : DocStore) (uid : String) (docId : Nat) :
    IO (Except DocError (OwnedDoc uid)) := do
  let some id64 := natToInt64? docId
    | return .error .notFound
  store.withDb fun db ↦ do
    let stmt ← db.prepare
      "SELECT id, owner, title, body, version FROM docs WHERE id = ?1 AND owner = ?2 LIMIT 1"
    stmt.bindInt64 1 id64
    stmt.bindText 2 uid
    if (← stmt.step) then
      let doc ← readDocRow stmt
      stmt.reset
      if h : doc.owner = uid then
        pure (.ok ⟨doc, h⟩)
      else
        throw (IO.userError s!"SQLite ownership invariant violated for user {uid}")
    else
      stmt.reset
      pure (.error .notFound)

/-- Update a document owned by `uid` with optimistic concurrency (`expectedVersion`). -/
def updateDoc (store : DocStore) (uid : String) (docId : Nat) (req : UpdateDocReq) :
    IO (Except DocError (OwnedDoc uid)) := do
  match validateDocFields req.title req.body with
  | .error e => return .error e
  | .ok () =>
    let some id64 := natToInt64? docId
      | return .error .notFound
    store.withDb fun db ↦ db.transaction (mode := .immediate) do
      let chkVersion : IO (Except DocError (OwnedDoc uid)) := do
        let chk ← db.prepare "SELECT version FROM docs WHERE id = ?1 AND owner = ?2 LIMIT 1"
        chk.bindInt64 1 id64
        chk.bindText 2 uid
        if (← chk.step) then
          let curVer ← chk.columnInt64 0
          chk.reset
          return .error (.versionConflict curVer.toNatClampNeg)
        else
          chk.reset
          return .error .notFound
      let some ver64 := natToInt64? req.expectedVersion
        | return ← chkVersion
      if req.expectedVersion ≥ Int64.maxValue.toNatClampNeg then
        return ← chkVersion
      let upd ← db.prepare
        "UPDATE docs
         SET title = ?1, body = ?2, version = version + 1
         WHERE id = ?3 AND owner = ?4 AND version = ?5"
      upd.bindText 1 req.title
      upd.bindText 2 req.body
      upd.bindInt64 3 id64
      upd.bindText 4 uid
      upd.bindInt64 5 ver64
      upd.exec
      if (← db.changes) == 0 then
        return ← chkVersion
      let doc : DocRecord := ⟨docId, uid, req.title, req.body, req.expectedVersion + 1⟩
      pure (.ok ⟨doc, rfl⟩)

/-- Delete a document owned by `uid` (returns `.error .notFound` on missing or foreign). -/
def deleteDoc (store : DocStore) (uid : String) (docId : Nat) :
    IO (Except DocError Unit) := do
  let some id64 := natToInt64? docId
    | return .error .notFound
  store.withDb fun db ↦ do
    let stmt ← db.prepare "DELETE FROM docs WHERE id = ?1 AND owner = ?2"
    stmt.bindInt64 1 id64
    stmt.bindText 2 uid
    stmt.exec
    if (← db.changes) == 0 then
      pure (.error .notFound)
    else
      pure (.ok ())

/-- Atomically allocate the next monotonic Biscuit token ID from `token_counter`. -/
def nextTokenId (store : DocStore) : IO Nat :=
  store.withDb fun db ↦ do
    let stmt ← db.prepare
      "UPDATE token_counter SET next_id = next_id + 1
       WHERE id = 1 AND next_id < 9223372036854775807
       RETURNING next_id - 1"
    if (← stmt.step) then
      let id64 ← stmt.columnInt64 0
      stmt.reset
      pure id64.toNatClampNeg
    else
      stmt.reset
      throw (IO.userError "token_counter unavailable or exhausted")

/-- Delete expired rows from `spent_nullifiers` (`expires_at <= nowSec`).
Skips pruning (fail-closed) if `nowSec` exceeds signed `Int64` range. -/
def pruneExpiredNullifiers (store : DocStore) (nowSec : Nat) : IO Nat := do
  let some cutoff64 := natToInt64? nowSec
    | return 0
  store.withDb fun db ↦ do
    let stmt ← db.prepare
      "DELETE FROM spent_nullifiers WHERE expires_at IS NOT NULL AND expires_at <= ?1"
    stmt.bindInt64 1 cutoff64
    stmt.exec
    pure (← db.changes).toNatClampNeg

/-- Persistent SQLite `NullifierE Nat Nat` handler supporting both `.burn` and `.isSpent`. -/
@[simps]
def nullifierHandler (store : DocStore) : Handler IO (NullifierE Nat Nat) where
  toFun
    | .burn tokId exp? => do
      let some id64 := natToInt64? tokId
        | return false
      store.withDb fun db ↦ do
        let stmt ← db.prepare
          "INSERT OR IGNORE INTO spent_nullifiers (token_id, expires_at) VALUES (?1, ?2)"
        stmt.bindInt64 1 id64
        match exp? with
        | none => stmt.bindNull 2
        | some exp =>
          match natToInt64? exp with
          | some exp64 => stmt.bindInt64 2 exp64
          | none => stmt.bindNull 2
        stmt.exec
        pure ((← db.changes) > 0)
    | .isSpent tokId => do
      let some id64 := natToInt64? tokId
        | return true
      store.withDb fun db ↦ do
        let stmt ← db.prepare
          "SELECT 1 FROM spent_nullifiers WHERE token_id = ?1 LIMIT 1"
        stmt.bindInt64 1 id64
        let spent ← stmt.step
        stmt.reset
        pure spent

/-- Read-only `NullifierE Nat Nat` handler for the public-key-only verifier microservice:
checks `.isSpent` against the shared revocation table and always rejects `.burn`. -/
@[simps]
def readOnlyNullifierHandler (store : DocStore) : Handler IO (NullifierE Nat Nat) where
  toFun
    | .burn _ _ => pure false
    | .isSpent tokId => store.nullifierHandler (.isSpent tokId)

end DocStore

end BiscuitDocs
