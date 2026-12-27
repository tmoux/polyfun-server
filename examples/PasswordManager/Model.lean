module

public import PolyFunServer.Api

/-!
# Password manager domain model, session state, and typed codecs

Defines:
* `SessionState`: finite-state authentication & privilege lifecycle (`unauth → mfaPending uid →
  active uid ↔ locked uid / stepUp uid → closed`).
* Request/response DTOs with kernel-verified `LawfulHasSchema` instances.
* Ownership-refined dependent response types (`OwnedEntry`, `OwnedEntries`, `OwnedExport`)
  enforcing tenant isolation at the type level.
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
  deriving DecidableEq, Repr

namespace SessionState

/-- Wire sum encoding of `SessionState`. -/
def toWire : SessionState → Unit ⊕ (String × Nat) ⊕ String ⊕ String ⊕ String ⊕ Unit
  | .unauth => .inl ()
  | .mfaPending u n => .inr (.inl (u, n))
  | .active u => .inr (.inr (.inl u))
  | .locked u => .inr (.inr (.inr (.inl u)))
  | .stepUp u => .inr (.inr (.inr (.inr (.inl u))))
  | .closed => .inr (.inr (.inr (.inr (.inr ()))))

/-- Wire sum decoding of `SessionState`. -/
def ofWire : Unit ⊕ (String × Nat) ⊕ String ⊕ String ⊕ String ⊕ Unit → SessionState
  | .inl () => .unauth
  | .inr (.inl (u, n)) => .mfaPending u n
  | .inr (.inr (.inl u)) => .active u
  | .inr (.inr (.inr (.inl u))) => .locked u
  | .inr (.inr (.inr (.inr (.inl u)))) => .stepUp u
  | .inr (.inr (.inr (.inr (.inr ())))) => .closed

instance : HasSchema SessionState :=
  HasSchema.ofRetraction toWire ofWire

instance : LawfulHasSchema SessionState :=
  LawfulHasSchema.ofRetraction toWire ofWire fun
    | .unauth | .mfaPending _ _ | .active _ | .locked _ | .stepUp _ | .closed => rfl

end SessionState

/-- Registration payload for creating a new vault account. -/
structure RegisterReq where
  /-- Unique username. -/
  username : String
  /-- Master password (hashed with per-user salt before storage). -/
  masterPassword : String
  /-- Shared MFA secret used to derive 6-digit verification codes. -/
  mfaSecret : String
  deriving DecidableEq, Repr

instance : HasSchema RegisterReq :=
  HasSchema.ofRetraction
    (fun r : RegisterReq ↦ (r.username, r.masterPassword, r.mfaSecret))
    (fun (u, p, m) ↦ ⟨u, p, m⟩)

instance : LawfulHasSchema RegisterReq :=
  LawfulHasSchema.ofRetraction
    (fun r : RegisterReq ↦ (r.username, r.masterPassword, r.mfaSecret))
    (fun (u, p, m) ↦ ⟨u, p, m⟩)
    (fun ⟨_, _, _⟩ ↦ rfl)

/-- Response returned upon successful user registration. -/
structure RegisterResp where
  /-- Newly registered username. -/
  userId : String
  deriving DecidableEq, Repr

instance : HasSchema RegisterResp :=
  HasSchema.ofRetraction (fun r : RegisterResp ↦ r.userId) RegisterResp.mk

instance : LawfulHasSchema RegisterResp :=
  LawfulHasSchema.ofRetraction (fun r : RegisterResp ↦ r.userId) RegisterResp.mk
    (fun ⟨_⟩ ↦ rfl)

/-- Login credentials submitted to `/auth/login`. -/
structure LoginReq where
  /-- Account username. -/
  username : String
  /-- Master password. -/
  masterPassword : String
  deriving DecidableEq, Repr

instance : HasSchema LoginReq :=
  HasSchema.ofRetraction (fun r : LoginReq ↦ (r.username, r.masterPassword))
    (fun (u, p) ↦ ⟨u, p⟩)

instance : LawfulHasSchema LoginReq :=
  LawfulHasSchema.ofRetraction (fun r : LoginReq ↦ (r.username, r.masterPassword))
    (fun (u, p) ↦ ⟨u, p⟩)
    (fun ⟨_, _⟩ ↦ rfl)

/-- Response returned upon successful password verification (advances to `mfaPending`). -/
structure LoginResp where
  /-- Verified account username. -/
  userId : String
  /-- Whether an MFA verification step is required next. -/
  mfaRequired : Bool
  deriving DecidableEq, Repr

instance : HasSchema LoginResp :=
  HasSchema.ofRetraction (fun r : LoginResp ↦ (r.userId, r.mfaRequired))
    (fun (u, m) ↦ ⟨u, m⟩)

instance : LawfulHasSchema LoginResp :=
  LawfulHasSchema.ofRetraction (fun r : LoginResp ↦ (r.userId, r.mfaRequired))
    (fun (u, m) ↦ ⟨u, m⟩)
    (fun ⟨_, _⟩ ↦ rfl)

/-- MFA verification request submitted to `/auth/mfa`. -/
structure MfaReq where
  /-- 6-digit MFA code derived from the user's shared secret. -/
  code : String
  deriving DecidableEq, Repr

instance : HasSchema MfaReq :=
  HasSchema.ofRetraction (fun r : MfaReq ↦ r.code) MfaReq.mk

instance : LawfulHasSchema MfaReq :=
  LawfulHasSchema.ofRetraction (fun r : MfaReq ↦ r.code) MfaReq.mk (fun ⟨_⟩ ↦ rfl)

/-- Response returned upon successful MFA verification. -/
structure MfaResp where
  /-- Authenticated username. -/
  userId : String
  deriving DecidableEq, Repr

instance : HasSchema MfaResp :=
  HasSchema.ofRetraction (fun r : MfaResp ↦ r.userId) MfaResp.mk

instance : LawfulHasSchema MfaResp :=
  LawfulHasSchema.ofRetraction (fun r : MfaResp ↦ r.userId) MfaResp.mk (fun ⟨_⟩ ↦ rfl)

/-- Password re-authentication payload for `/vault/unlock` and `/vault/step-up`. -/
structure UnlockReq where
  /-- Master password for re-verification. -/
  masterPassword : String
  deriving DecidableEq, Repr

instance : HasSchema UnlockReq :=
  HasSchema.ofRetraction (fun r : UnlockReq ↦ r.masterPassword) UnlockReq.mk

instance : LawfulHasSchema UnlockReq :=
  LawfulHasSchema.ofRetraction (fun r : UnlockReq ↦ r.masterPassword) UnlockReq.mk (fun ⟨_⟩ ↦ rfl)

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
  deriving DecidableEq, Repr

instance : HasSchema VaultEntry :=
  HasSchema.ofRetraction
    (fun e : VaultEntry ↦ (e.id, e.owner, e.title, e.username, e.ciphertext, e.version))
    (fun (id, o, t, u, c, v) ↦ ⟨id, o, t, u, c, v⟩)

instance : LawfulHasSchema VaultEntry :=
  LawfulHasSchema.ofRetraction
    (fun e : VaultEntry ↦ (e.id, e.owner, e.title, e.username, e.ciphertext, e.version))
    (fun (id, o, t, u, c, v) ↦ ⟨id, o, t, u, c, v⟩)
    (fun ⟨_, _, _, _, _, _⟩ ↦ rfl)

/-- Payload for creating a new vault entry (`POST /vault/entries`). -/
structure CreateEntryReq where
  /-- Entry title. -/
  title : String
  /-- Account username for this entry. -/
  username : String
  /-- Client-encrypted secret ciphertext. -/
  ciphertext : String
  deriving DecidableEq, Repr

instance : HasSchema CreateEntryReq :=
  HasSchema.ofRetraction
    (fun r : CreateEntryReq ↦ (r.title, r.username, r.ciphertext))
    (fun (t, u, c) ↦ ⟨t, u, c⟩)

instance : LawfulHasSchema CreateEntryReq :=
  LawfulHasSchema.ofRetraction
    (fun r : CreateEntryReq ↦ (r.title, r.username, r.ciphertext))
    (fun (t, u, c) ↦ ⟨t, u, c⟩)
    (fun ⟨_, _, _⟩ ↦ rfl)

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
  deriving DecidableEq, Repr

instance : HasSchema UpdateEntryReq :=
  HasSchema.ofRetraction
    (fun r : UpdateEntryReq ↦ (r.title, r.username, r.ciphertext, r.expectedVersion))
    (fun (t, u, c, v) ↦ ⟨t, u, c, v⟩)

instance : LawfulHasSchema UpdateEntryReq :=
  LawfulHasSchema.ofRetraction
    (fun r : UpdateEntryReq ↦ (r.title, r.username, r.ciphertext, r.expectedVersion))
    (fun (t, u, c, v) ↦ ⟨t, u, c, v⟩)
    (fun ⟨_, _, _, _⟩ ↦ rfl)

/-- Full vault export payload returned by the step-up `/vault/export` endpoint. -/
structure ExportResp where
  /-- Owner of the exported vault. -/
  owner : String
  /-- All vault entries belonging to `owner`. -/
  entries : List VaultEntry
  deriving DecidableEq, Repr

instance : HasSchema ExportResp :=
  HasSchema.ofRetraction (fun r : ExportResp ↦ (r.owner, r.entries))
    (fun (o, es) ↦ ⟨o, es⟩)

instance : LawfulHasSchema ExportResp :=
  LawfulHasSchema.ofRetraction (fun r : ExportResp ↦ (r.owner, r.entries))
    (fun (o, es) ↦ ⟨o, es⟩)
    (fun ⟨_, _⟩ ↦ rfl)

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

/-- Validate and construct an `OwnedEntry uid` from a raw `VaultEntry`. -/
def decodeOwnedEntry (uid : String) (e : VaultEntry) : Except DecodeError (OwnedEntry uid) :=
  if h : e.owner = uid then
    .ok ⟨e, h⟩
  else
    .error (.parseError "OwnedEntry" s!"owner mismatch: expected {uid}")

@[simp] theorem decodeOwnedEntry_val (uid : String) (e : OwnedEntry uid) :
    decodeOwnedEntry uid e.val = .ok e := by
  simp [decodeOwnedEntry, e.property]

/-- Validate and construct an `OwnedEntries uid` from a raw `List VaultEntry`. -/
def decodeOwnedEntries (uid : String) : (es : List VaultEntry) →
    Except DecodeError (OwnedEntries uid)
  | [] => .ok ⟨[], by intro _ h; cases h⟩
  | e :: rest =>
    if h : e.owner = uid then
      match decodeOwnedEntries uid rest with
      | .ok ⟨rs, hrs⟩ =>
        .ok ⟨e :: rs, by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact h
          · exact hrs x hmem⟩
      | .error err => .error err
    else
      .error (.parseError "OwnedEntries" s!"owner mismatch: expected {uid}")

private theorem decodeOwnedEntries_aux (uid : String) :
    ∀ (es : List VaultEntry) (h : ∀ e ∈ es, e.owner = uid),
      decodeOwnedEntries uid es = .ok ⟨es, h⟩
  | [], _ => rfl
  | e :: rest, h => by
    have he : e.owner = uid := h e List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.owner = uid := fun x hx ↦ h x (List.mem_cons_of_mem e hx)
    simp [decodeOwnedEntries, he, decodeOwnedEntries_aux uid rest hrest]

@[simp] theorem decodeOwnedEntries_val (uid : String) (es : OwnedEntries uid) :
    decodeOwnedEntries uid es.val = .ok es :=
  decodeOwnedEntries_aux uid es.val es.property

/-- Any `OwnedEntries` decoded from `es` has underlying list equal to `es`. -/
theorem decodeOwnedEntries_ok_val (uid : String) :
    ∀ {es : List VaultEntry} {r : OwnedEntries uid},
      decodeOwnedEntries uid es = .ok r → r.val = es
  | [], _, h => by cases h; rfl
  | e :: rest, _, h => by
    unfold decodeOwnedEntries at h
    split at h
    · cases hrest : decodeOwnedEntries uid rest with
      | error _ => simp [hrest] at h
      | ok rs =>
        simp only [hrest, Except.ok.injEq] at h
        subst h
        exact congrArg (e :: ·) (decodeOwnedEntries_ok_val uid hrest)
    · cases h

/-- Validate and construct an `OwnedExport uid` from a raw `ExportResp`. -/
def decodeOwnedExport (uid : String) (ex : ExportResp) : Except DecodeError (OwnedExport uid) :=
  if ho : ex.owner = uid then
    match h : decodeOwnedEntries uid ex.entries with
    | .ok ⟨_, hes⟩ => .ok ⟨ex, ho, decodeOwnedEntries_ok_val uid h ▸ hes⟩
    | .error err => .error err
  else
    .error (.parseError "OwnedExport" s!"owner mismatch: expected {uid}")

@[simp] theorem decodeOwnedExport_val (uid : String) (ex : OwnedExport uid) :
    decodeOwnedExport uid ex.val = .ok ex := by
  rcases ex with ⟨⟨o, es⟩, ho, hes⟩
  dsimp only at ho hes
  simp only [decodeOwnedExport, ho, ↓reduceDIte]
  split
  · rfl
  · rename_i heq
    rw [decodeOwnedEntries_aux uid es hes] at heq
    cases heq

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
  deriving DecidableEq, Repr

namespace VaultError

/-- Wire sum encoding of `VaultError`. -/
def toWire : VaultError → Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ String
  | .userExists => .inl ()
  | .invalidCredentials => .inr (.inl ())
  | .invalidMfa => .inr (.inr (.inl ()))
  | .notFound => .inr (.inr (.inr (.inl ())))
  | .versionConflict => .inr (.inr (.inr (.inr (.inl ()))))
  | .invalidInput d => .inr (.inr (.inr (.inr (.inr d))))

/-- Wire sum decoding of `VaultError`. -/
def ofWire : Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ String → VaultError
  | .inl () => .userExists
  | .inr (.inl ()) => .invalidCredentials
  | .inr (.inr (.inl ())) => .invalidMfa
  | .inr (.inr (.inr (.inl ()))) => .notFound
  | .inr (.inr (.inr (.inr (.inl ())))) => .versionConflict
  | .inr (.inr (.inr (.inr (.inr d)))) => .invalidInput d

instance : HasSchema VaultError :=
  HasSchema.ofRetraction toWire ofWire

instance : LawfulHasSchema VaultError :=
  LawfulHasSchema.ofRetraction toWire ofWire fun
    | .userExists | .invalidCredentials | .invalidMfa | .notFound
    | .versionConflict | .invalidInput _ => rfl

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
