module

public import PolyFunServer.Api

/-!
# Password manager domain model, session state, and typed codecs

Defines:
* `SessionState`: finite-state authentication & privilege lifecycle (`unauth → mfaPending uid →
  active uid ↔ locked uid / stepUp uid → closed`), with derived `HasSchema`, `LawfulHasSchema`,
  and per-constructor `StateGuards`.
* Request/response DTOs with derived kernel-verified `HasSchema` and `LawfulHasSchema` instances.
* Ownership-refined dependent response types (`OwnedEntry`, `OwnedEntries`, `OwnedExport`)
  enforcing tenant isolation at the type level (automatically bridged to the wire via `WireRep`).
* `VaultError` with a `LawfulHttpErrorCodec` mapping domain errors to non-2xx HTTP statuses.
-/

@[expose] public section

namespace PasswordManager

open PolyFunServer.Schema PolyFunServer.Api

/-- Maximum number of MFA verification attempts before the session is automatically closed. -/
def maxMfaAttempts : Nat := 5

/-- Explicit session state carried inside tamper-evident tokens. -/
inductive SessionState where
  /-- Unauthenticated visitor; may call `/auth/login`. -/
  | unauth
  /-- Password verified for `userId`; awaiting MFA code on `/auth/mfa` with `attemptsLeft`
  remaining tries (closing the session when exhausted). -/
  | mfaPending (userId : String) (attemptsLeft : Nat)
  /-- Fully authenticated vault session for `userId`. -/
  | active (userId : String)
  /-- Locked session for `userId`; vault operations blocked until `/vault/unlock`. -/
  | locked (userId : String)
  /-- Single-use elevated session authorized for `/vault/export`. -/
  | stepUp (userId : String)
  /-- Logged-out terminal session state. -/
  | closed
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema, StateGuards

/-- Registration payload for creating a new vault account. -/
structure RegisterReq where
  /-- Unique username. -/
  username : String
  /-- Master password (hashed with per-user salt before storage). -/
  masterPassword : String
  /-- Shared MFA secret used to derive 6-digit verification codes. -/
  mfaSecret : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Response returned upon successful user registration. -/
structure RegisterResp where
  /-- Newly registered username. -/
  userId : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Login credentials submitted to `/auth/login`. -/
structure LoginReq where
  /-- Account username. -/
  username : String
  /-- Master password. -/
  masterPassword : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Response returned upon successful password verification (advances to `mfaPending`). -/
structure LoginResp where
  /-- Verified account username. -/
  userId : String
  /-- Whether an MFA verification step is required next. -/
  mfaRequired : Bool
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- MFA verification request submitted to `/auth/mfa`. -/
structure MfaReq where
  /-- 6-digit MFA code derived from the user's shared secret. -/
  code : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Response returned upon successful MFA verification. -/
structure MfaResp where
  /-- Authenticated username. -/
  userId : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Password re-authentication payload for `/vault/unlock` and `/vault/step-up`. -/
structure UnlockReq where
  /-- Master password for re-verification. -/
  masterPassword : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Stored vault credential entry (client-encrypted ciphertext with optimistic concurrency
version). -/
structure VaultEntry where
  /-- Database-assigned unique entry ID. -/
  id : Nat
  /-- Owner username (must match the authenticated session's `userId`). -/
  owner : String
  /-- Human-readable label (e.g. `"github.com"`). -/
  title : String
  /-- Login identifier stored for this entry. -/
  username : String
  /-- Client-encrypted secret blob (opaque to the server). -/
  ciphertext : String
  /-- Optimistic concurrency version incremented on each update. -/
  version : Nat
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Payload for creating a new vault entry (`POST /vault/entries`). -/
structure CreateEntryReq where
  /-- Entry title. -/
  title : String
  /-- Account username for this entry. -/
  username : String
  /-- Client-encrypted secret ciphertext. -/
  ciphertext : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Payload for updating a vault entry with optimistic concurrency (`PUT /vault/entries/:id`). -/
structure UpdateEntryReq where
  /-- Updated entry title. -/
  title : String
  /-- Updated account username. -/
  username : String
  /-- Updated client-encrypted ciphertext. -/
  ciphertext : String
  /-- Expected current version; mismatch returns `409 Conflict` (`VaultError.versionConflict`). -/
  expectedVersion : Nat
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Full vault export payload returned by the step-up `/vault/export` endpoint. -/
structure ExportResp where
  /-- Owner of the exported vault. -/
  owner : String
  /-- All vault entries belonging to `owner`. -/
  entries : List VaultEntry
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-! ## Ownership-refined dependent response types -/

/-- A `VaultEntry` statically proven to belong to `uid`. -/
abbrev OwnedEntry (uid : String) : Type :=
  { e : VaultEntry // e.owner = uid }

/-- A list of `VaultEntry` values statically proven to all belong to `uid`. -/
abbrev OwnedEntries (uid : String) : Type :=
  { es : List VaultEntry // ∀ e ∈ es, e.owner = uid }

/-- A vault export statically proven to belong to `uid` (both header and every entry). -/
abbrev OwnedExport (uid : String) : Type :=
  { ex : ExportResp // ex.owner = uid ∧ ∀ e ∈ ex.entries, e.owner = uid }

/-! ## Typed domain errors -/

/-- Domain errors returned by password manager endpoints. -/
inductive VaultError where
  /-- Username is already registered (`409 Conflict`). -/
  | userExists
  /-- Username or master password is invalid (`401 Unauthorized`). -/
  | invalidCredentials
  /-- MFA verification code is invalid (`401 Unauthorized`). -/
  | invalidMfa
  /-- Requested vault entry does not exist for this user (`404 Not Found`). -/
  | notFound
  /-- Optimistic concurrency `expectedVersion` did not match (`409 Conflict`). -/
  | versionConflict
  /-- Request field failed domain validation (`400 Bad Request`). -/
  | invalidInput (detail : String)
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

namespace VaultError

instance : HttpErrorCodec VaultError where
  toStatus
    | .userExists => .conflict
    | .invalidCredentials => .unauthorized
    | .invalidMfa => .unauthorized
    | .notFound => .notFound
    | .versionConflict => .conflict
    | .invalidInput _ => .badRequest

instance : LawfulHttpErrorCodec VaultError where
  status_nonSuccess
    | .userExists | .invalidCredentials | .invalidMfa | .notFound
    | .versionConflict | .invalidInput _ => rfl

end VaultError

end PasswordManager
