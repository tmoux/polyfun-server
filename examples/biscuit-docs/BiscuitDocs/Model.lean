import PolyFunServer.Schema
import PolyFunServer.Api

/-!
# Domain model, session states, and ownership-refined responses for BiscuitDocs

Defines the wire schemas, typed error taxonomy, `DocSessionState` (with derived `StateGuards`),
and ownership-refined subtypes (`OwnedDoc`, `OwnedDocList`) that statically prevent IDOR bugs
across every document endpoint.
-/

namespace BiscuitDocs

open PolyFunServer.Schema PolyFunServer.Api

/-! ## Roles and session states -/

/-- Workspace account role embedded in signed Biscuit session claims. -/
inductive Role where
  /-- Standard workspace member. -/
  | member
  /-- Workspace administrator. -/
  | admin
  deriving DecidableEq, Repr, Inhabited, HasSchema, LawfulHasSchema

/-- Server session states encoded inside authority block 0 of every Biscuit token. -/
inductive DocSessionState where
  /-- Unauthenticated caller (only `/auth/login` is reachable). -/
  | unauth
  /-- Authenticated session belonging to `userId` with `role`. -/
  | active (userId : String) (role : Role)
  /-- Terminated session (no further endpoints are reachable). -/
  | closed
  deriving DecidableEq, Repr, Inhabited, HasSchema, LawfulHasSchema, StateGuards

/-! ## Input bounds and validation helpers -/

/-- Maximum username byte length. -/
def maxUsernameBytes : Nat := 128

/-- Maximum password byte length. -/
def maxPasswordBytes : Nat := 1024

/-- Maximum document title byte length. -/
def maxTitleBytes : Nat := 256

/-- Maximum document body byte length. -/
def maxBodyBytes : Nat := 65536

/-- Checked conversion from `Nat` to signed `Int64`. -/
def natToInt64? (n : Nat) : Option Int64 :=
  if n ≤ Int64.maxValue.toNatClampNeg then some (Int64.ofNat n) else none

/-- Check that `s` contains no NUL byte (which C SQLite bindings would truncate). -/
def hasNoNul (s : String) : Bool :=
  !s.any (· == '\x00')

/-- Validate a username: non-empty, bounded length, no control chars or whitespace. -/
def validUsername (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ maxUsernameBytes &&
    !s.any fun c ↦ c.toNat ≤ 0x20 || c.toNat == 0x7f

/-- Validate a password: non-empty, bounded length, no NUL bytes. -/
def validPassword (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ maxPasswordBytes && hasNoNul s

/-- Validate a document title: non-empty, bounded length, no NUL bytes. -/
def validTitle (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ maxTitleBytes && hasNoNul s

/-- Validate a document body: bounded length, no NUL bytes. -/
def validBody (s : String) : Bool :=
  s.utf8ByteSize ≤ maxBodyBytes && hasNoNul s

/-! ## Domain errors and HTTP status mapping -/

/-- Typed domain errors returned by BiscuitDocs endpoints. -/
inductive DocError where
  /-- Request field failed validation. -/
  | invalidInput (reason : String)
  /-- Attempted to register an already-existing username. -/
  | userExists
  /-- Username/password verification failed. -/
  | invalidCredentials
  /-- Requested document does not exist or is not owned by the caller. -/
  | notFound
  /-- Optimistic concurrency mismatch during document update. -/
  | versionConflict (currentVersion : Nat)
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

instance : HttpErrorCodec DocError where
  toStatus
    | .invalidInput _ => .badRequest
    | .userExists => .conflict
    | .invalidCredentials => .unauthorized
    | .notFound => .notFound
    | .versionConflict _ => .conflict

instance : LawfulHttpErrorCodec DocError where
  status_nonSuccess e := by cases e <;> rfl

/-! ## Wire request and response records -/

/-- A single Ed25519 root public key entry published by `GET /auth/public-keys`. -/
structure PublicKeyEntry where
  /-- Optional numeric Biscuit `rootKeyId`. -/
  keyId : Option Nat
  /-- Base64url-encoded 32-byte Ed25519 public key. -/
  publicKeyB64 : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Response body for `GET /auth/public-keys` containing the active and retired public keys. -/
structure PublicKeyRingResp where
  /-- Currently active signing public key. -/
  active : PublicKeyEntry
  /-- Retired public keys still accepted during verification. -/
  retired : List PublicKeyEntry
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Request body for `POST /auth/register`. Accounts are always created with `.member` role;
administrator elevation must be performed out-of-band (e.g., via `DocStore.setUserRole`). -/
structure RegisterReq where
  /-- Desired unique username. -/
  username : String
  /-- Account password. -/
  password : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Response body for `POST /auth/register`. -/
structure RegisterResp where
  /-- Newly registered username. -/
  userId : String
  /-- Assigned role. -/
  role : Role
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Request body for `POST /auth/login`. -/
structure LoginReq where
  /-- Account username. -/
  username : String
  /-- Account password. -/
  password : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Response body for `POST /auth/login`. -/
structure LoginResp where
  /-- Authenticated username. -/
  userId : String
  /-- Authenticated role. -/
  role : Role
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Response body for `POST /auth/delegate` (`.spawn` minting a revocable child token). -/
structure DelegateResp where
  /-- Account owning the delegated child token. -/
  userId : String
  /-- Role carried by the delegated child token. -/
  role : Role
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Summary metadata returned by `GET /docs`. -/
structure DocSummary where
  /-- Unique document ID. -/
  id : Nat
  /-- Owning username. -/
  owner : String
  /-- Document title. -/
  title : String
  /-- Optimistic concurrency version number. -/
  version : Nat
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Full workspace document record. -/
structure DocRecord where
  /-- Unique document ID. -/
  id : Nat
  /-- Owning username. -/
  owner : String
  /-- Document title. -/
  title : String
  /-- Document text body. -/
  body : String
  /-- Optimistic concurrency version number (starts at `1`). -/
  version : Nat
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Request body for `POST /docs`. -/
structure CreateDocReq where
  /-- Document title. -/
  title : String
  /-- Initial document text body. -/
  body : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Request body for `PUT /docs/:id`. -/
structure UpdateDocReq where
  /-- Updated document title. -/
  title : String
  /-- Updated document text body. -/
  body : String
  /-- Expected current version for optimistic concurrency control. -/
  expectedVersion : Nat
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-! ## Ownership-refined dependent response subtypes -/

/-- A `DocRecord` statically proven to belong to `uid`. -/
abbrev OwnedDoc (uid : String) : Type :=
  { d : DocRecord // d.owner = uid }

/-- A list of `DocSummary` entries statically proven to all belong to `uid`. -/
abbrev OwnedDocList (uid : String) : Type :=
  { ds : List DocSummary // ds.all (fun d ↦ d.owner == uid) = true }

end BiscuitDocs
