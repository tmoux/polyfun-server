module

public import PolyFunServer.Sqlite
public import PasswordManager.Crypto

/-!
# Persistent SQLite store for the password manager

Builds on `PolyFunServer.Sqlite.SqliteStore` for connection locking, WAL mode, `0600` file
permissions, `spent_nullifiers`, `token_counter`, and exception-safe `withStmt` queries. Passwords
are hashed with `libsodium` Argon2id (`PolyFunServer.Crypto.Sodium`) whose PHC strings embed
per-user random salts and cost parameters.
-/

@[expose] public section

namespace PasswordManager

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Auth PolyFunServer.Crypto PolyFunServer.Sqlite

/-- Stored user credential record. -/
structure UserRecord where
  /-- Account username. -/
  username : String
  /-- Argon2id PHC password hash string (embeds salt and cost parameters). -/
  passwordHash : String
  /-- Shared MFA secret used for RFC 6238 TOTP-SHA256 verification. -/
  mfaSecret : String
  deriving Repr

/-- Persistent vault store wrapping shared `SqliteStore` and Argon2id cost settings. -/
structure VaultStore where
  /-- Shared SQLite connection, mutex, nullifiers, and token ID allocator. -/
  sql : SqliteStore
  /-- Argon2id cost parameters used for password hashing. -/
  argon2 : Sodium.Argon2Params
  /-- Precomputed dummy Argon2id PHC hash verified on unknown usernames. -/
  dummyHash : String

namespace VaultStore

/-- Application-specific SQL DDL (`users` and `vault_entries`). -/
def schemaSql : String :=
  "CREATE TABLE IF NOT EXISTS users (
     username TEXT PRIMARY KEY,
     password_hash TEXT NOT NULL,
     mfa_secret TEXT NOT NULL,
     last_mfa_step INTEGER
   );
   CREATE TABLE IF NOT EXISTS vault_entries (
     id INTEGER PRIMARY KEY AUTOINCREMENT,
     owner TEXT NOT NULL,
     title TEXT NOT NULL,
     username TEXT NOT NULL,
     ciphertext TEXT NOT NULL,
     version INTEGER NOT NULL DEFAULT 1,
     FOREIGN KEY(owner) REFERENCES users(username) ON DELETE CASCADE
   );
   CREATE INDEX IF NOT EXISTS idx_vault_entries_owner ON vault_entries(owner);"

/-- Open (or create) the vault SQLite database at `path` with owner-only (`0600`) permissions. -/
def openDb (path : System.FilePath) (argon2 : Sodium.Argon2Params := .interactive) :
    IO VaultStore := do
  let sql ← SqliteStore.openDb path schemaSql
  let dummyHash ← Sodium.hashPassword "polyfun-pm-dummy-password" argon2
  pure ⟨sql, argon2, dummyHash⟩

/-- Decode a 6-column `vault_entries` row from a stepped `SQLite.Stmt`. -/
def readEntryRow (stmt : SQLite.Stmt) : IO VaultEntry := do
  pure ⟨(← stmt.columnInt64 0).toNatClampNeg, ← stmt.columnText 1, ← stmt.columnText 2,
    ← stmt.columnText 3, ← stmt.columnText 4, (← stmt.columnInt64 5).toNatClampNeg⟩

/-- Validate vault entry fields against emptiness, NUL bytes, and size limits. -/
def validateEntryFields (title username ciphertext : String) : Except VaultError Unit :=
  if title.isEmpty || title.utf8ByteSize > maxFieldBytes || !hasNoNul title then
    .error (.invalidInput "title must be 1..512 bytes without NUL")
  else if username.utf8ByteSize > maxFieldBytes || !hasNoNul username then
    .error (.invalidInput "entry username must be at most 512 bytes without NUL")
  else if ciphertext.utf8ByteSize > maxCiphertextBytes || !hasNoNul ciphertext then
    .error (.invalidInput "ciphertext must be at most 65536 bytes without NUL")
  else
    .ok ()

/-- Register a new user with an Argon2id password hash. -/
def registerUser (store : VaultStore) (req : RegisterReq) :
    IO (Except VaultError RegisterResp) := do
  if !isValidIdentifier req.username maxUsernameBytes then
    return .error (.invalidInput
      "username must be 1..128 bytes with no whitespace or control characters")
  if req.masterPassword.isEmpty || req.masterPassword.utf8ByteSize > maxPasswordBytes ||
      !hasNoNul req.masterPassword then
    return .error (.invalidInput "masterPassword must be 1..1024 bytes without NUL")
  if req.mfaSecret.isEmpty || req.mfaSecret.utf8ByteSize > maxFieldBytes ||
      !hasNoNul req.mfaSecret then
    return .error (.invalidInput "mfaSecret must be 1..512 bytes without NUL")
  let hash ← Sodium.hashPassword req.masterPassword store.argon2
  store.sql.withDb fun db ↦
    withStmt db
      "INSERT OR IGNORE INTO users (username, password_hash, mfa_secret) VALUES (?1, ?2, ?3)"
      fun stmt ↦ do
      stmt.bindText 1 req.username
      stmt.bindText 2 hash
      stmt.bindText 3 req.mfaSecret
      stmt.exec
      pure (if (← db.changes) == 0 then .error .userExists else .ok ⟨req.username⟩)

/-- Look up a user record by username. -/
def findUser (store : VaultStore) (username : String) : IO (Option UserRecord) := do
  if !isValidIdentifier username maxUsernameBytes then
    return none
  store.sql.withDb fun db ↦
    withStmt db
      "SELECT username, password_hash, mfa_secret FROM users WHERE username = ?1" fun stmt ↦ do
      stmt.bindText 1 username
      if (← stmt.step) then
        let u ← stmt.columnText 0
        let hash ← stmt.columnText 1
        let mfa ← stmt.columnText 2
        pure (if u == username then some ⟨u, hash, mfa⟩ else none)
      else
        pure none

/-- Verify a user's master password via Argon2id (verifying `dummyHash` on unknown users). -/
def verifyUserPassword (store : VaultStore) (username password : String) : IO Bool := do
  if password.isEmpty || password.utf8ByteSize > maxPasswordBytes || !hasNoNul password then
    return false
  match ← store.findUser username with
  | none =>
    if ← Sodium.verifyPassword store.dummyHash password then
      let _ ← IO.monoNanosNow
      pure ()
    pure false
  | some rec =>
    Sodium.verifyPassword rec.passwordHash password

/-- Verify an RFC 6238 TOTP code at `timeStep` and atomically advance `last_mfa_step`. -/
def verifyUserMfa (store : VaultStore) (username code : String) (timeStep : Nat) : IO Bool := do
  if !hasNoNul code then
    return false
  match ← store.findUser username with
  | none => pure false
  | some rec =>
    let some matchedStep := verifyMfaCodeStep rec.mfaSecret code timeStep
      | return false
    let some step64 := natToInt64? matchedStep
      | return false
    store.sql.withDb fun db ↦
      withStmt db
        "UPDATE users SET last_mfa_step = ?1
         WHERE username = ?2 AND (last_mfa_step IS NULL OR last_mfa_step < ?1)" fun stmt ↦ do
        stmt.bindInt64 1 step64
        stmt.bindText 2 username
        stmt.exec
        pure ((← db.changes) == 1)

/-- List all vault entries owned by `uid`, statically proven to belong to `uid`. -/
def listEntries (store : VaultStore) (uid : String) : IO (OwnedEntries uid) :=
  store.sql.withDb fun db ↦
    withStmt db
      "SELECT id, owner, title, username, ciphertext, version
       FROM vault_entries WHERE owner = ?1 ORDER BY id ASC" fun stmt ↦ do
      stmt.bindText 1 uid
      let mut rev : List VaultEntry := []
      while (← stmt.step) do
        rev := (← readEntryRow stmt) :: rev
      let entries := rev.reverse
      if h : ∀ e ∈ entries, e.owner = uid then pure ⟨entries, h⟩
      else throw (IO.userError s!"SQLite ownership invariant violated for user {uid}")

/-- Create a new vault entry owned by `uid` (initial version `1`). -/
def createEntry (store : VaultStore) (uid : String) (req : CreateEntryReq) :
    IO (Except VaultError (OwnedEntry uid)) := do
  match validateEntryFields req.title req.username req.ciphertext with
  | .error e => return .error e
  | .ok () =>
    store.sql.withTx fun db ↦
      withStmt db
        "INSERT INTO vault_entries (owner, title, username, ciphertext, version)
         VALUES (?1, ?2, ?3, ?4, 1)" fun stmt ↦ do
        stmt.bindText 1 uid
        stmt.bindText 2 req.title
        stmt.bindText 3 req.username
        stmt.bindText 4 req.ciphertext
        stmt.exec
        let entry : VaultEntry :=
          ⟨(← db.lastInsertRowId).toNatClampNeg, uid, req.title, req.username, req.ciphertext, 1⟩
        pure (.ok ⟨entry, rfl⟩)

/-- Fetch a single vault entry owned by `uid` by `entryId`. -/
def getEntry (store : VaultStore) (uid : String) (entryId : Nat) :
    IO (Except VaultError (OwnedEntry uid)) := do
  let some id64 := natToInt64? entryId
    | return .error .notFound
  store.sql.withDb fun db ↦
    withStmt db
      "SELECT id, owner, title, username, ciphertext, version
       FROM vault_entries WHERE id = ?1 AND owner = ?2" fun stmt ↦ do
      stmt.bindInt64 1 id64
      stmt.bindText 2 uid
      if (← stmt.step) then
        let entry ← readEntryRow stmt
        if h : entry.owner = uid then pure (.ok ⟨entry, h⟩)
        else throw (IO.userError s!"SQLite ownership invariant violated for user {uid}")
      else
        pure (.error .notFound)

/-- Update a vault entry owned by `uid` with optimistic concurrency (`expectedVersion`). -/
def updateEntry (store : VaultStore) (uid : String) (entryId : Nat) (req : UpdateEntryReq) :
    IO (Except VaultError (OwnedEntry uid)) := do
  match validateEntryFields req.title req.username req.ciphertext with
  | .error e => return .error e
  | .ok () =>
    let some id64 := natToInt64? entryId | return .error .notFound
    let some ver64 := natToInt64? req.expectedVersion | return .error .versionConflict
    if req.expectedVersion ≥ Int64.maxValue.toNatClampNeg then
      return .error .versionConflict
    store.sql.withTx fun db ↦ do
      let changed ← withStmt db
        "UPDATE vault_entries
         SET title = ?1, username = ?2, ciphertext = ?3, version = version + 1
         WHERE id = ?4 AND owner = ?5 AND version = ?6" fun upd ↦ do
          upd.bindText 1 req.title
          upd.bindText 2 req.username
          upd.bindText 3 req.ciphertext
          upd.bindInt64 4 id64
          upd.bindText 5 uid
          upd.bindInt64 6 ver64
          upd.exec
          db.changes
      if changed == 0 then
        let existsRow ← withStmt db
          "SELECT 1 FROM vault_entries WHERE id = ?1 AND owner = ?2" fun chk ↦ do
            chk.bindInt64 1 id64; chk.bindText 2 uid; chk.step
        return .error (if existsRow then .versionConflict else .notFound)
      let entry : VaultEntry :=
        ⟨entryId, uid, req.title, req.username, req.ciphertext, req.expectedVersion + 1⟩
      pure (.ok ⟨entry, rfl⟩)

/-- Delete a vault entry owned by `uid`. -/
def deleteEntry (store : VaultStore) (uid : String) (entryId : Nat) :
    IO (Except VaultError Unit) := do
  let some id64 := natToInt64? entryId
    | return .error .notFound
  store.sql.withDb fun db ↦
    withStmt db "DELETE FROM vault_entries WHERE id = ?1 AND owner = ?2" fun stmt ↦ do
      stmt.bindInt64 1 id64
      stmt.bindText 2 uid
      stmt.exec
      pure (if (← db.changes) == 0 then .error .notFound else .ok ())

/-- Export all entries owned by `uid`, statically proven to belong to `uid`. -/
def exportVault (store : VaultStore) (uid : String) : IO (OwnedExport uid) := do
  let ⟨entries, hOwned⟩ ← store.listEntries uid
  pure ⟨⟨uid, entries⟩, rfl, hOwned⟩

/-- Delegate expired nullifier pruning to `store.sql` (fail-closed on `Int64` overflow). -/
def pruneExpiredNullifiers (store : VaultStore) (nowSec : Nat) : IO Nat :=
  store.sql.pruneExpiredNullifiers nowSec

/-- Delegate `NullifierE Nat Nat` handling to `store.sql`. -/
def nullifierHandler (store : VaultStore) : Handler IO (NullifierE Nat Nat) :=
  store.sql.nullifierHandler

/-- Delegate `IssueE SessionState Nat KeyedToken` handling to `store.sql`. -/
def issueHandler (store : VaultStore)
    (sealer : Sealer (TokenClaims SessionState Nat Nat) KeyedToken Unit (SealError DecodeError)) :
    Handler IO (IssueE SessionState Nat KeyedToken) :=
  store.sql.issueHandler sealer (pure ())

end VaultStore

end PasswordManager
