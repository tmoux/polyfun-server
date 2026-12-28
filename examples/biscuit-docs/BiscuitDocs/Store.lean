import PolyFunServer.Sqlite
import PolyFunServer.Crypto
import BiscuitDocs.Keys

/-!
# Persistent SQLite store for BiscuitDocs

Builds on `PolyFunServer.Sqlite.SqliteStore` for connection locking, WAL journaling, `0600` file
permissions, `spent_nullifiers`, `token_counter`, and exception-safe `withStmt` queries. Passwords
are hashed with `libsodium` Argon2id (`PolyFunServer.Crypto.Sodium`) whose PHC strings embed
per-user random salts and cost parameters.
-/

namespace BiscuitDocs

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Auth
open PolyFunServer.Crypto PolyFunServer.Sqlite

/-- Encode `Role` for SQLite storage. -/
def roleToText : Role → String
  | .member => "member"
  | .admin => "admin"

/-- Decode `Role` from SQLite storage. -/
def roleOfText? : String → Option Role
  | "member" => some .member
  | "admin" => some .admin
  | _ => none

/-- Thread-safe SQLite-backed store wrapping `SqliteStore` and Argon2id cost settings. -/
structure DocStore where
  /-- Shared SQLite connection, mutex, nullifiers, and token ID allocator. -/
  sql : SqliteStore
  /-- Argon2id cost parameters used for password hashing. -/
  argon2 : Sodium.Argon2Params
  /-- Precomputed dummy Argon2id PHC hash verified on unknown usernames. -/
  dummyHash : String

namespace DocStore

/-- Application-specific SQL DDL for `users` and `docs`. -/
def schemaSql : String :=
  "CREATE TABLE IF NOT EXISTS users (
     username TEXT PRIMARY KEY,
     role TEXT NOT NULL,
     password_hash TEXT NOT NULL
   );
   CREATE TABLE IF NOT EXISTS docs (
     id INTEGER PRIMARY KEY AUTOINCREMENT,
     owner TEXT NOT NULL,
     title TEXT NOT NULL,
     body TEXT NOT NULL,
     version INTEGER NOT NULL DEFAULT 1,
     FOREIGN KEY(owner) REFERENCES users(username) ON DELETE CASCADE
   );
   CREATE INDEX IF NOT EXISTS idx_docs_owner ON docs(owner);"

/-- Open (or create) the BiscuitDocs SQLite database at `path` with owner-only permissions. -/
def openDb (path : System.FilePath) (argon2 : Sodium.Argon2Params := .interactive) :
    IO DocStore := do
  let sql ← SqliteStore.openDb path schemaSql
  let dummyHash ← Sodium.hashPassword "polyfun-docshare-dummy-password" argon2
  pure ⟨sql, argon2, dummyHash⟩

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
  pure ⟨(← stmt.columnInt64 0).toNatClampNeg, ← stmt.columnText 1, ← stmt.columnText 2,
    ← stmt.columnText 3, (← stmt.columnInt64 4).toNatClampNeg⟩

/-- Force evaluation of a dummy Argon2id check so unknown usernames do equivalent work. -/
private def runDummyPasswordVerify (store : DocStore) (candidate : String) : IO Unit := do
  if ← Sodium.verifyPassword store.dummyHash candidate then
    let _ ← IO.monoNanosNow
    pure ()

/-- Register a new user account with an Argon2id password hash and default `.member` role. -/
def registerUser (store : DocStore) (req : RegisterReq) :
    IO (Except DocError RegisterResp) := do
  if !validUsername req.username then
    return .error (.invalidInput
      "username must be 1..128 bytes with no whitespace or control characters")
  if !validPassword req.password then
    return .error (.invalidInput "password must be 1..1024 bytes without NUL")
  let hash ← Sodium.hashPassword req.password store.argon2
  store.sql.withDb fun db ↦
    withStmt db
      "INSERT OR IGNORE INTO users (username, role, password_hash) VALUES (?1, ?2, ?3)"
      fun stmt ↦ do
        stmt.bindText 1 req.username
        stmt.bindText 2 (roleToText .member)
        stmt.bindText 3 hash
        stmt.exec
        pure (if (← db.changes) == 0 then .error .userExists else .ok ⟨req.username, .member⟩)

/-- Update an existing user's role out-of-band (never exposed as an unauthenticated HTTP route).
Returns `true` if a matching user row was updated. -/
def setUserRole (store : DocStore) (username : String) (role : Role) : IO Bool :=
  store.sql.withDb fun db ↦
    withStmt db "UPDATE users SET role = ?1 WHERE username = ?2" fun stmt ↦ do
      stmt.bindText 1 (roleToText role)
      stmt.bindText 2 username
      stmt.exec
      pure ((← db.changes) > 0)

/-- Verify a user's password via Argon2id and return their assigned `Role` on success.
Runs a dummy Argon2id verification when the username is missing or invalid. -/
def verifyUser (store : DocStore) (username password : String) : IO (Option Role) := do
  if !validUsername username || !validPassword password then
    store.runDummyPasswordVerify "invalid-input-dummy"
    return none
  let rec? ← store.sql.withDb fun db ↦
    withStmt db "SELECT role, password_hash FROM users WHERE username = ?1 LIMIT 1" fun stmt ↦ do
      stmt.bindText 1 username
      if (← stmt.step) then
        pure (some (← stmt.columnText 0, ← stmt.columnText 1))
      else
        pure none
  match rec? with
  | none =>
    store.runDummyPasswordVerify password
    pure none
  | some (roleTxt, hash) =>
    if ← Sodium.verifyPassword hash password then
      pure (roleOfText? roleTxt)
    else
      pure none

/-- List all document summaries owned by `uid`, statically proven owned by `uid`. -/
def listDocs (store : DocStore) (uid : String) : IO (OwnedDocList uid) :=
  store.sql.withDb fun db ↦
    withStmt db
      "SELECT id, owner, title, version FROM docs WHERE owner = ?1 ORDER BY id ASC" fun stmt ↦ do
      stmt.bindText 1 uid
      let mut acc : List DocSummary := []
      while (← stmt.step) do
        acc := ⟨(← stmt.columnInt64 0).toNatClampNeg, ← stmt.columnText 1, ← stmt.columnText 2,
          (← stmt.columnInt64 3).toNatClampNeg⟩ :: acc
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
    store.sql.withDb fun db ↦
      withStmt db
        "INSERT INTO docs (owner, title, body, version) VALUES (?1, ?2, ?3, 1) RETURNING id"
        fun stmt ↦ do
          stmt.bindText 1 uid
          stmt.bindText 2 req.title
          stmt.bindText 3 req.body
          if (← stmt.step) then
            let doc : DocRecord :=
              ⟨(← stmt.columnInt64 0).toNatClampNeg, uid, req.title, req.body, 1⟩
            pure (.ok ⟨doc, rfl⟩)
          else
            throw (IO.userError "failed to insert document row")

/-- Fetch a single document owned by `uid` (returns `.error .notFound` on missing or foreign). -/
def getDoc (store : DocStore) (uid : String) (docId : Nat) :
    IO (Except DocError (OwnedDoc uid)) := do
  let some id64 := natToInt64? docId
    | return .error .notFound
  store.sql.withDb fun db ↦
    withStmt db
      "SELECT id, owner, title, body, version FROM docs WHERE id = ?1 AND owner = ?2 LIMIT 1"
      fun stmt ↦ do
        stmt.bindInt64 1 id64
        stmt.bindText 2 uid
        if (← stmt.step) then
          let doc ← readDocRow stmt
          if h : doc.owner = uid then
            pure (.ok ⟨doc, h⟩)
          else
            throw (IO.userError s!"SQLite ownership invariant violated for user {uid}")
        else
          pure (.error .notFound)

/-- Look up the current version of a document owned by `uid` inside a transaction. -/
private def checkDocVersion (db : SQLite) (uid : String) (id64 : Int64) :
    IO (Except DocError (OwnedDoc uid)) :=
  withStmt db "SELECT version FROM docs WHERE id = ?1 AND owner = ?2 LIMIT 1" fun chk ↦ do
    chk.bindInt64 1 id64
    chk.bindText 2 uid
    if (← chk.step) then
      pure (.error (.versionConflict (← chk.columnInt64 0).toNatClampNeg))
    else
      pure (.error .notFound)

/-- Update a document owned by `uid` with optimistic concurrency (`expectedVersion`). -/
def updateDoc (store : DocStore) (uid : String) (docId : Nat) (req : UpdateDocReq) :
    IO (Except DocError (OwnedDoc uid)) := do
  match validateDocFields req.title req.body with
  | .error e => return .error e
  | .ok () =>
    let some id64 := natToInt64? docId
      | return .error .notFound
    store.sql.withTx fun db ↦ do
      let some ver64 := natToInt64? req.expectedVersion
        | return ← checkDocVersion db uid id64
      if req.expectedVersion ≥ Int64.maxValue.toNatClampNeg then
        return ← checkDocVersion db uid id64
      let changed ← withStmt db
        "UPDATE docs SET title = ?1, body = ?2, version = version + 1
         WHERE id = ?3 AND owner = ?4 AND version = ?5" fun upd ↦ do
          upd.bindText 1 req.title
          upd.bindText 2 req.body
          upd.bindInt64 3 id64
          upd.bindText 4 uid
          upd.bindInt64 5 ver64
          upd.exec
          db.changes
      if changed == 0 then
        return ← checkDocVersion db uid id64
      let doc : DocRecord := ⟨docId, uid, req.title, req.body, req.expectedVersion + 1⟩
      pure (.ok ⟨doc, rfl⟩)

/-- Delete a document owned by `uid` (returns `.error .notFound` on missing or foreign). -/
def deleteDoc (store : DocStore) (uid : String) (docId : Nat) :
    IO (Except DocError Unit) := do
  let some id64 := natToInt64? docId
    | return .error .notFound
  store.sql.withDb fun db ↦
    withStmt db "DELETE FROM docs WHERE id = ?1 AND owner = ?2" fun stmt ↦ do
      stmt.bindInt64 1 id64
      stmt.bindText 2 uid
      stmt.exec
      pure (if (← db.changes) == 0 then .error .notFound else .ok ())

/-- Delegate atomic monotonic Biscuit token ID allocation to `store.sql`. -/
def nextTokenId (store : DocStore) : IO Nat :=
  store.sql.nextTokenId

/-- Delegate expired nullifier pruning to `store.sql` (fail-closed on `Int64` overflow). -/
def pruneExpiredNullifiers (store : DocStore) (nowSec : Nat) : IO Nat :=
  store.sql.pruneExpiredNullifiers nowSec

/-- Delegate persistent `NullifierE Nat Nat` handling to `store.sql`. -/
def nullifierHandler (store : DocStore) : Handler IO (NullifierE Nat Nat) :=
  store.sql.nullifierHandler

/-- Delegate read-only `RevocationCheckE Nat` handling to `store.sql`. -/
def revocationCheckHandler (store : DocStore) : Handler IO (RevocationCheckE Nat) :=
  store.sql.revocationCheckHandler

end DocStore

end BiscuitDocs
