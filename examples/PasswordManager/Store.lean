module

public import Std.Sync.Mutex
public import SQLite
public import PolyFunServer.Auth.Http
public import PasswordManager.Crypto

/-!
# Persistent SQLite store for the password manager

Backed by `leansqlite` (`SQLite`) protected by a `Std.Mutex SQLite` with WAL journaling and
foreign-key enforcement. Persists:
* `users`: salted password hashes, MFA secrets, and `last_mfa_step` anti-replay cursor.
* `vault_entries`: user-owned encrypted entries with optimistic concurrency `version`.
* `spent_nullifiers`: consumed session token IDs indexed by `expires_at` (replay protection
  survives server restarts, with `pruneExpiredNullifiers` for bounded growth).
* `token_counter`: monotonic token ID allocator (prevents ID collisions across restarts).

All SQL queries use bound parameters (`Stmt.bindText`, `Stmt.bindInt64`) — never string
interpolation of untrusted input. Inputs are validated against NUL bytes (which C
`sqlite3_bind_text` would truncate) and checked against signed 64-bit integer bounds.
-/

@[expose] public section

namespace PasswordManager

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth

/-- Stored user credential record. -/
structure UserRecord where
  /-- Account username. -/
  username : String
  /-- Per-user random salt (base64url). -/
  passwordSalt : String
  /-- Stretched HMAC-SHA256 password hash (base64url). -/
  passwordHash : String
  /-- Shared MFA secret. -/
  mfaSecret : String
  deriving Repr

/-- Checked conversion from `Nat` to signed `Int64`, rejecting values `> Int64.maxValue` to
prevent silent 64-bit wraparound in SQLite integer bindings. -/
def natToInt64? (n : Nat) : Option Int64 :=
  if n ≤ Int64.maxValue.toNatClampNeg then some (Int64.ofNat n) else none

/-- Check that `s` contains no NUL (`'\x00'`) byte (which C SQLite text bindings would
truncate). -/
def hasNoNul (s : String) : Bool :=
  !s.any (· == '\x00')

/-- Validate an account username: non-empty, bounded length, and free of ASCII control characters
or whitespace (including `'\x00'`, `'\n'`, `'\r'`). -/
def isValidUsername (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ maxUsernameBytes &&
    !s.any fun c ↦ c.toNat ≤ 0x20 || c.toNat == 0x7f

/-- Thread-safe SQLite-backed store for vault users, entries, nullifiers, and token IDs. -/
structure VaultStore where
  /-- Serialized access to the SQLite connection. -/
  dbMutex : Std.Mutex SQLite

namespace VaultStore

/-- SQL DDL initializing all four persistent tables and indexes. -/
def schemaSql : String :=
  "PRAGMA journal_mode = WAL;
   PRAGMA synchronous = NORMAL;
   PRAGMA foreign_keys = ON;
   CREATE TABLE IF NOT EXISTS users (
     username TEXT PRIMARY KEY,
     password_salt TEXT NOT NULL,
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
   CREATE INDEX IF NOT EXISTS idx_vault_entries_owner ON vault_entries(owner);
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

/-- Open (or create) the SQLite database at `path`, restrict database and WAL sidecar file
permissions to owner-only (`0600`) for on-disk files, and initialize its schema. -/
def openDb (path : System.FilePath) : IO VaultStore := do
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
def withDb {α : Type} (store : VaultStore) (act : SQLite → IO α) : IO α :=
  store.dbMutex.atomically do
    let db ← get
    liftM (act db)

/-- Decode a 6-column `vault_entries` row from a stepped `SQLite.Stmt`. -/
def readEntryRow (stmt : SQLite.Stmt) : IO VaultEntry := do
  let id ← stmt.columnInt64 0
  let owner ← stmt.columnText 1
  let title ← stmt.columnText 2
  let username ← stmt.columnText 3
  let ciphertext ← stmt.columnText 4
  let version ← stmt.columnInt64 5
  pure ⟨id.toNatClampNeg, owner, title, username, ciphertext, version.toNatClampNeg⟩

/-- Register a new user with a random salt and stretched password hash. Returns
`.error .userExists` if `username` is already taken. -/
def registerUser (store : VaultStore) (req : RegisterReq) :
    IO (Except VaultError RegisterResp) := do
  if !isValidUsername req.username then
    return .error (.invalidInput
      "username must be 1..128 bytes with no whitespace or control characters")
  if req.masterPassword.isEmpty || req.masterPassword.utf8ByteSize > maxPasswordBytes ||
      !hasNoNul req.masterPassword then
    return .error (.invalidInput "masterPassword must be 1..1024 bytes without NUL")
  if req.mfaSecret.isEmpty || req.mfaSecret.utf8ByteSize > maxFieldBytes ||
      !hasNoNul req.mfaSecret then
    return .error (.invalidInput "mfaSecret must be 1..512 bytes without NUL")
  let salt ← generateSalt
  let hash := derivePasswordHash salt req.masterPassword
  store.withDb fun db ↦ do
    let stmt ← db.prepare
      "INSERT OR IGNORE INTO users (username, password_salt, password_hash, mfa_secret)
       VALUES (?1, ?2, ?3, ?4)"
    stmt.bindText 1 req.username
    stmt.bindText 2 salt
    stmt.bindText 3 hash
    stmt.bindText 4 req.mfaSecret
    stmt.exec
    if (← db.changes) == 0 then
      pure (.error .userExists)
    else
      pure (.ok ⟨req.username⟩)

/-- Look up a user record by username (validating input and exact stored username match). -/
def findUser (store : VaultStore) (username : String) : IO (Option UserRecord) := do
  if !isValidUsername username then
    return none
  store.withDb fun db ↦ do
    let stmt ← db.prepare
      "SELECT username, password_salt, password_hash, mfa_secret FROM users WHERE username = ?1"
    stmt.bindText 1 username
    if (← stmt.step) then
      let u ← stmt.columnText 0
      let salt ← stmt.columnText 1
      let hash ← stmt.columnText 2
      let mfa ← stmt.columnText 3
      stmt.reset
      if u == username then pure (some ⟨u, salt, hash, mfa⟩) else pure none
    else
      stmt.reset
      pure none

/-- Verify a user's master password against their stored salted hash. Executes a dummy KDF pass
on unknown usernames to reduce user-enumeration timing leakage. -/
def verifyUserPassword (store : VaultStore) (username password : String) : IO Bool := do
  if password.isEmpty || password.utf8ByteSize > maxPasswordBytes || !hasNoNul password then
    return false
  match ← store.findUser username with
  | none =>
    if verifyPasswordHash dummyPasswordSalt password dummyPasswordHash then
      let _ ← IO.monoNanosNow
      pure ()
    pure false
  | some rec =>
    pure (verifyPasswordHash rec.passwordSalt password rec.passwordHash)

/-- Verify a user's MFA code at `timeStep` and atomically advance `last_mfa_step` so the same
30-second MFA code cannot be replayed across multiple logins. -/
def verifyUserMfa (store : VaultStore) (username code : String) (timeStep : Nat) : IO Bool := do
  if !hasNoNul code then
    return false
  match ← store.findUser username with
  | none => pure false
  | some rec =>
    match verifyMfaCodeStep rec.mfaSecret code timeStep with
    | none => pure false
    | some matchedStep =>
      match natToInt64? matchedStep with
      | none => pure false
      | some step64 =>
        store.withDb fun db ↦ do
          let stmt ← db.prepare
            "UPDATE users SET last_mfa_step = ?1
             WHERE username = ?2 AND (last_mfa_step IS NULL OR last_mfa_step < ?1)"
          stmt.bindInt64 1 step64
          stmt.bindText 2 username
          stmt.exec
          pure ((← db.changes) == 1)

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

/-- List all vault entries owned by `uid`, returning a statically proven `OwnedEntries uid`. -/
def listEntries (store : VaultStore) (uid : String) : IO (OwnedEntries uid) :=
  store.withDb fun db ↦ do
    let stmt ← db.prepare
      "SELECT id, owner, title, username, ciphertext, version
       FROM vault_entries WHERE owner = ?1 ORDER BY id ASC"
    stmt.bindText 1 uid
    let mut rev : List VaultEntry := []
    while (← stmt.step) do
      let entry ← readEntryRow stmt
      rev := entry :: rev
    stmt.reset
    let entries := rev.reverse
    if h : ∀ e ∈ entries, e.owner = uid then
      pure ⟨entries, h⟩
    else
      throw (IO.userError s!"SQLite ownership invariant violated for user {uid}")

/-- Create a new vault entry owned by `uid` (initial version `1`). -/
def createEntry (store : VaultStore) (uid : String) (req : CreateEntryReq) :
    IO (Except VaultError (OwnedEntry uid)) := do
  match validateEntryFields req.title req.username req.ciphertext with
  | .error e => return .error e
  | .ok () =>
    store.withDb fun db ↦ db.transaction (mode := .immediate) do
      let stmt ← db.prepare
        "INSERT INTO vault_entries (owner, title, username, ciphertext, version)
         VALUES (?1, ?2, ?3, ?4, 1)"
      stmt.bindText 1 uid
      stmt.bindText 2 req.title
      stmt.bindText 3 req.username
      stmt.bindText 4 req.ciphertext
      stmt.exec
      let rowId ← db.lastInsertRowId
      let entry : VaultEntry :=
        ⟨rowId.toNatClampNeg, uid, req.title, req.username, req.ciphertext, 1⟩
      pure (.ok ⟨entry, rfl⟩)

/-- Fetch a single vault entry owned by `uid` by `entryId`. Returns `.error .notFound` if
missing, out of `Int64` range, or owned by another user. -/
def getEntry (store : VaultStore) (uid : String) (entryId : Nat) :
    IO (Except VaultError (OwnedEntry uid)) := do
  let some id64 := natToInt64? entryId
    | return .error .notFound
  store.withDb fun db ↦ do
    let stmt ← db.prepare
      "SELECT id, owner, title, username, ciphertext, version
       FROM vault_entries WHERE id = ?1 AND owner = ?2"
    stmt.bindInt64 1 id64
    stmt.bindText 2 uid
    if (← stmt.step) then
      let entry ← readEntryRow stmt
      stmt.reset
      if h : entry.owner = uid then
        pure (.ok ⟨entry, h⟩)
      else
        throw (IO.userError s!"SQLite ownership invariant violated for user {uid}")
    else
      stmt.reset
      pure (.error .notFound)

/-- Update a vault entry owned by `uid` with optimistic concurrency (`expectedVersion`).
Executes a single `UPDATE` on the happy path; only queries row existence on zero changes to
distinguish `.notFound` (`404`) from `.versionConflict` (`409`). -/
def updateEntry (store : VaultStore) (uid : String) (entryId : Nat) (req : UpdateEntryReq) :
    IO (Except VaultError (OwnedEntry uid)) := do
  match validateEntryFields req.title req.username req.ciphertext with
  | .error e => return .error e
  | .ok () =>
    let some id64 := natToInt64? entryId
      | return .error .notFound
    let some ver64 := natToInt64? req.expectedVersion
      | return .error .versionConflict
    if req.expectedVersion ≥ Int64.maxValue.toNatClampNeg then
      return .error .versionConflict
    store.withDb fun db ↦ db.transaction (mode := .immediate) do
      let upd ← db.prepare
        "UPDATE vault_entries
         SET title = ?1, username = ?2, ciphertext = ?3, version = version + 1
         WHERE id = ?4 AND owner = ?5 AND version = ?6"
      upd.bindText 1 req.title
      upd.bindText 2 req.username
      upd.bindText 3 req.ciphertext
      upd.bindInt64 4 id64
      upd.bindText 5 uid
      upd.bindInt64 6 ver64
      upd.exec
      if (← db.changes) == 0 then
        let chk ← db.prepare "SELECT 1 FROM vault_entries WHERE id = ?1 AND owner = ?2"
        chk.bindInt64 1 id64
        chk.bindText 2 uid
        let existsRow ← chk.step
        chk.reset
        if existsRow then return .error .versionConflict else return .error .notFound
      let entry : VaultEntry :=
        ⟨entryId, uid, req.title, req.username, req.ciphertext, req.expectedVersion + 1⟩
      pure (.ok ⟨entry, rfl⟩)

/-- Delete a vault entry owned by `uid`. Returns `.error .notFound` if missing, out of `Int64`
range, or owned by another user. -/
def deleteEntry (store : VaultStore) (uid : String) (entryId : Nat) :
    IO (Except VaultError Unit) := do
  let some id64 := natToInt64? entryId
    | return .error .notFound
  store.withDb fun db ↦ do
    let stmt ← db.prepare "DELETE FROM vault_entries WHERE id = ?1 AND owner = ?2"
    stmt.bindInt64 1 id64
    stmt.bindText 2 uid
    stmt.exec
    if (← db.changes) == 0 then
      pure (.error .notFound)
    else
      pure (.ok ())

/-- Export all entries owned by `uid`, statically proven to belong to `uid`. -/
def exportVault (store : VaultStore) (uid : String) : IO (OwnedExport uid) := do
  let ⟨entries, hOwned⟩ ← store.listEntries uid
  pure ⟨⟨uid, entries⟩, rfl, hOwned⟩

/-- Delete expired rows from `spent_nullifiers` (`expires_at ≤ nowSec`, matching
`TokenClaims.expired`), returning the number of pruned rows. -/
def pruneExpiredNullifiers (store : VaultStore) (nowSec : Nat) : IO Nat := do
  let some cutoff64 := natToInt64? nowSec
    | return 0
  store.withDb fun db ↦ do
    let stmt ← db.prepare
      "DELETE FROM spent_nullifiers WHERE expires_at IS NOT NULL AND expires_at <= ?1"
    stmt.bindInt64 1 cutoff64
    stmt.exec
    pure (← db.changes).toNatClampNeg

/-! ## Persistent `PolyFunServer.Auth` infrastructure handlers -/

/-- Persistent SQLite `NullifierE Nat Nat` handler: `.burn` atomically records consumed token IDs
in `spent_nullifiers` so replay protection survives full server restarts; `.check` performs a
read-only revocation query for `.borrow`/`.spawn` calls. -/
@[simps]
def nullifierHandler (store : VaultStore) : Handler IO (NullifierE Nat Nat) where
  toFun
    | .burn tokId exp? => do
      let some id64 := natToInt64? tokId
        | return .spent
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
        pure (if (← db.changes) > 0 then .fresh else .spent)
    | .check tokId => do
      let some id64 := natToInt64? tokId
        | return .spent
      store.withDb fun db ↦ do
        let stmt ← db.prepare
          "SELECT 1 FROM spent_nullifiers WHERE token_id = ?1 LIMIT 1"
        stmt.bindInt64 1 id64
        let spent ← stmt.step
        stmt.reset
        pure (if spent then .spent else .fresh)

/-- Persistent SQLite `IssueE SessionState Nat KeyedToken` handler: atomically reserves a
monotonic token ID from `token_counter` via a single `UPDATE ... RETURNING` statement, releases
the database lock, and seals the claims with `sealer`. -/
@[simps]
def issueHandler (store : VaultStore)
    (sealer : Sealer (TokenClaims SessionState Nat Nat) KeyedToken Unit (SealError DecodeError)) :
    Handler IO (IssueE SessionState Nat KeyedToken) where
  toFun q := do
    let (state, exp?) := q
    let tokId ← store.withDb fun db ↦ do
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
    pure (sealer.mint ⟨state, tokId, exp?⟩ ())

end VaultStore

end PasswordManager
