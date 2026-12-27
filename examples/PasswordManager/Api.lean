module

public import PolyFunServer.Auth.Http
public import PasswordManager.Model

/-!
# Typed HTTP API specifications for the password manager

Defines two composable `ApiSpec`s:
* `publicApi : ApiSpec PUnit PUnit`: stateless public endpoints (`GET /health`, `POST /register`).
* `vaultApi : ApiSpec SessionState SessionState`: stateful authenticated session protocol with
  explicit `.consume` transitions (login, MFA, lock, unlock, step-up, export, logout), `.borrow`
  vault CRUD endpoints, and ownership-refined dependent response types (`OwnedEntry`,
  `OwnedEntries`, `OwnedExport`).
-/

@[expose] public section

namespace PasswordManager

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation

/-! ## State guards for `SessionState` -/

/-- Guard matching only `.unauth`. -/
abbrev guardUnauth : StateGuard SessionState :=
  StateGuard.when (· == .unauth)

/-- Prism guard extracting `(userId, attemptsLeft)` in `.mfaPending userId attemptsLeft`. -/
abbrev guardMfa : StateGuard SessionState :=
  StateGuard.ofPrism fun | .mfaPending u n => some (u, n) | _ => none

/-- Prism guard extracting `userId` in `.active userId`. -/
abbrev guardActive : StateGuard SessionState :=
  StateGuard.ofPrism fun | .active u => some u | _ => none

/-- Prism guard extracting `userId` in `.locked userId`. -/
abbrev guardLocked : StateGuard SessionState :=
  StateGuard.ofPrism fun | .locked u => some u | _ => none

/-- Prism guard extracting `userId` in `.stepUp userId`. -/
abbrev guardStepUp : StateGuard SessionState :=
  StateGuard.ofPrism fun | .stepUp u => some u | _ => none

/-- Prism guard matching any authenticated session state (`.active`, `.locked`, `.stepUp`). -/
abbrev guardAuthed : StateGuard SessionState :=
  StateGuard.ofPrism fun
    | .active u | .locked u | .stepUp u => some u
    | _ => none

/-! ## Public stateless API -/

/-- `GET /health` returning `200 OK` plain text. -/
abbrev healthEp : Endpoint PUnit PUnit :=
  "health" :> Get (S := PUnit) PlainText

/-- `POST /register` creating a new user account (`201 Created` or `VaultError`). -/
abbrev registerEp : Endpoint PUnit PUnit :=
  "register" :> ReqBody RegisterReq :> PostCreated (S := PUnit) (Except VaultError RegisterResp)

/-- Combined public stateless API. -/
abbrev publicApi : ApiSpec PUnit PUnit :=
  healthEp :<|> registerEp

/-! ## Stateful vault session API -/

/-- `POST /auth/login` (in `.unauth`, `.consume`): advances to `.mfaPending resp.userId
`maxMfaAttempts` on success, or stays in `.unauth` on `VaultError`. -/
abbrev loginEp : Endpoint SessionState SessionState :=
  Transition .post [RoutePart.lit "auth", RoutePart.lit "login", ReqBody LoginReq]
    .ok (Except VaultError LoginResp) .consume
    (fun _ _ resp ↦
      match resp with
      | .ok r => .mfaPending r.userId maxMfaAttempts
      | .error _ => .unauth)
    guardUnauth

/-- `POST /auth/mfa` (in `.mfaPending uid attemptsLeft`, `.consume`): advances to `.active uid`
(taking `uid` from the verified session state) on success, decrements `attemptsLeft` on
`VaultError`, and transitions to `.closed` once attempts are exhausted. -/
abbrev mfaEp : Endpoint SessionState SessionState :=
  Transition .post [RoutePart.lit "auth", RoutePart.lit "mfa", ReqBody MfaReq]
    .ok (Except VaultError MfaResp) .consume
    (fun s _ resp ↦
      match resp, s with
      | .ok _, .mfaPending u _ => .active u
      | .error _, .mfaPending u (n + 1) => if n == 0 then .closed else .mfaPending u n
      | _, _ => .closed)
    guardMfa

/-- `GET /vault/entries` (in `.active uid`, `.borrow`): lists entries statically proven to
belong to `uid`. -/
abbrev listEntriesEp : Endpoint SessionState SessionState where
  guard := guardActive
  parts := [RoutePart.lit "vault", RoutePart.lit "entries"]
  method := .get
  status := .ok
  RawResp := List VaultEntry
  respCodec := inferInstance
  Resp uid _ := OwnedEntries uid
  encodeResp r := r.val
  decodeResp := decodeOwnedEntries _
  usage _ _ := .borrow
  next s _ _ _ _ := s

/-- Helper lifting `decodeOwnedEntry` through `Except VaultError`. -/
def decodeExceptOwnedEntry (uid : String) :
    Except VaultError VaultEntry → Except DecodeError (Except VaultError (OwnedEntry uid))
  | .error e => .ok (.error e)
  | .ok raw => (decodeOwnedEntry uid raw).map .ok

@[simp] theorem decodeExceptOwnedEntry_encode (uid : String)
    (r : Except VaultError (OwnedEntry uid)) :
    decodeExceptOwnedEntry uid (r.map Subtype.val) = .ok r := by
  cases r with
  | error e => rfl
  | ok e => simp [decodeExceptOwnedEntry, Except.map]

/-- `POST /vault/entries` (in `.active uid`, `.borrow`): creates a vault entry proven to
belong to `uid`. -/
abbrev createEntryEp : Endpoint SessionState SessionState where
  guard := guardActive
  parts := [RoutePart.lit "vault", RoutePart.lit "entries", ReqBody CreateEntryReq]
  method := .post
  status := .created
  RawResp := Except VaultError VaultEntry
  respCodec := inferInstance
  Resp uid _ := Except VaultError (OwnedEntry uid)
  encodeResp r := r.map Subtype.val
  decodeResp := decodeExceptOwnedEntry _
  usage _ _ := .borrow
  next s _ _ _ _ := s

/-- `GET /vault/entries/:id` (in `.active uid`, `.borrow`): reads a single vault entry proven
to belong to `uid`. -/
abbrev getEntryEp : Endpoint SessionState SessionState where
  guard := guardActive
  parts := [RoutePart.lit "vault", RoutePart.lit "entries", Capture "id" Nat]
  method := .get
  status := .ok
  RawResp := Except VaultError VaultEntry
  respCodec := inferInstance
  Resp uid _ := Except VaultError (OwnedEntry uid)
  encodeResp r := r.map Subtype.val
  decodeResp := decodeExceptOwnedEntry _
  usage _ _ := .borrow
  next s _ _ _ _ := s

/-- `PUT /vault/entries/:id` (in `.active uid`, `.borrow`): updates a vault entry with
optimistic concurrency, returning the updated entry proven to belong to `uid`. -/
abbrev updateEntryEp : Endpoint SessionState SessionState where
  guard := guardActive
  parts := [RoutePart.lit "vault", RoutePart.lit "entries", Capture "id" Nat,
    ReqBody UpdateEntryReq]
  method := .put
  status := .ok
  RawResp := Except VaultError VaultEntry
  respCodec := inferInstance
  Resp uid _ := Except VaultError (OwnedEntry uid)
  encodeResp r := r.map Subtype.val
  decodeResp := decodeExceptOwnedEntry _
  usage _ _ := .borrow
  next s _ _ _ _ := s

/-- `DELETE /vault/entries/:id` (in `.active uid`, `.borrow`): deletes an owned entry. -/
abbrev deleteEntryEp : Endpoint SessionState SessionState :=
  "vault" :> "entries" :> Capture "id" Nat :>
    DeleteNoContent (Except VaultError Unit) guardActive

/-- `POST /vault/lock` (in `.active uid`, `.consume`): locks the vault session. -/
abbrev lockEp : Endpoint SessionState SessionState :=
  Transition .post [RoutePart.lit "vault", RoutePart.lit "lock"]
    .noContent Unit .consume
    (fun s _ _ ↦ match s with | .active u => .locked u | other => other)
    guardActive

/-- `POST /vault/unlock` (in `.locked uid`, `.consume`): re-verifies master password and
returns to `.active uid` on success (staying `.locked uid` on `VaultError`). -/
abbrev unlockEp : Endpoint SessionState SessionState :=
  Transition .post [RoutePart.lit "vault", RoutePart.lit "unlock", ReqBody UnlockReq]
    .noContent (Except VaultError Unit) .consume
    (fun s _ resp ↦ match resp, s with | .ok (), .locked u => .active u | _, other => other)
    guardLocked

/-- `POST /vault/step-up` (in `.active uid`, `.consume`): re-verifies master password and
mints a single-use `.stepUp uid` token authorized for `/vault/export`. -/
abbrev stepUpEp : Endpoint SessionState SessionState :=
  Transition .post [RoutePart.lit "vault", RoutePart.lit "step-up", ReqBody UnlockReq]
    .noContent (Except VaultError Unit) .consume
    (fun s _ resp ↦ match resp, s with | .ok (), .active u => .stepUp u | _, other => other)
    guardActive

/-- `POST /vault/export` (in `.stepUp uid`, `.consume`): exports the entire vault proven to
belong to `uid`, consuming the single-use `.stepUp uid` token and stepping back down to
`.active uid`. -/
abbrev exportVaultEp : Endpoint SessionState SessionState where
  guard := guardStepUp
  parts := [RoutePart.lit "vault", RoutePart.lit "export"]
  method := .post
  status := .ok
  RawResp := ExportResp
  respCodec := inferInstance
  Resp uid _ := OwnedExport uid
  encodeResp r := r.val
  decodeResp := decodeOwnedExport _
  usage _ _ := .consume
  next _ c _ _ _ := .active c

/-- `POST /auth/logout` (in any authenticated state, `.consume`): consumes the session token
and transitions to `.closed`. -/
abbrev logoutEp : Endpoint SessionState SessionState :=
  Transition .post [RoutePart.lit "auth", RoutePart.lit "logout"]
    .noContent Unit .consume
    (fun _ _ _ ↦ .closed)
    guardAuthed

/-- Complete stateful password-manager session `ApiSpec`. -/
abbrev vaultApi : ApiSpec SessionState SessionState :=
  loginEp :<|>
  mfaEp :<|>
  listEntriesEp :<|>
  createEntryEp :<|>
  getEntryEp :<|>
  updateEntryEp :<|>
  deleteEntryEp :<|>
  lockEp :<|>
  unlockEp :<|>
  stepUpEp :<|>
  exportVaultEp :<|>
  logoutEp

end PasswordManager
