module

public import PolyFunServer.Auth.Http
public import PasswordManager.Model

/-!
# Typed HTTP API specifications for the password manager

Defines composable, named `ApiGroup` route records and their compiled `ApiSpec` values:
* `PublicRoutes` / `publicApi : ApiSpec`: stateless public endpoints (`GET /health`,
  `POST /register`).
* `AuthRoutes`: login, MFA verification, and logout under `/auth`.
* `EntriesRoutes`: vault CRUD endpoints scoped to `.active uid` under `/vault/entries`, returning
  ownership-refined `OwnedEntry` / `OwnedEntries` responses.
* `VaultLifecycleRoutes`: session lock/unlock and single-use step-up export under `/vault`.
* `VaultRoutes` / `vaultApi : ApiSpec SessionState`: top-level named route group combining
  `AuthRoutes`, `EntriesRoutes`, and `VaultLifecycleRoutes` with flat field projections on both
  server handlers and derived clients.
-/

@[expose] public section

namespace PasswordManager

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation

/-! ## Composite state preview -/

/-- Preview matching any authenticated session state (`.active`, `.locked`, `.stepUp`),
extracting the authenticated `userId`. -/
abbrev authedPreview : SessionState → Option String :=
  prism% | .active u | .locked u | .stepUp u => u

/-! ## Public stateless API -/

/-- `GET /health` returning `200 OK` plain text. -/
abbrev healthEp : Endpoint :=
  "health" :> Get PlainText

/-- `POST /register` creating a new user account (`201 Created` or `VaultError`). -/
abbrev registerEp : Endpoint :=
  "register" :> Body RegisterReq :> Post (Created (Except VaultError RegisterResp))

/-- Named public stateless route group. -/
structure PublicRoutes where
  /-- `GET /health` liveness check. -/
  health : Endpoint := healthEp
  /-- `POST /register` account creation. -/
  register : Endpoint := registerEp
  deriving ApiGroup

/-- Default public route-group instance. -/
abbrev publicRoutes : PublicRoutes := {}

/-- Combined public stateless `ApiSpec`. -/
abbrev publicApi : ApiSpec :=
  HasApiSpec.toApiSpec publicRoutes

/-! ## Authentication sub-API (`/auth/*`) -/

/-- `POST /auth/login` (in `.unauth`, `.consume`): advances to `.mfaPending resp.userId
`maxMfaAttempts` on success, or stays in `.unauth` on `VaultError`. -/
abbrev loginEp : ApiSpec SessionState :=
  ApiSpec.whenStay SessionState.unauthPred (.ep <|
    "login" :> Body LoginReq :> Post (Except VaultError LoginResp)
      |>.consumeOnOk? fun _ r ↦ .mfaPending r.userId maxMfaAttempts)

/-- `POST /auth/mfa` (in `.mfaPending uid attemptsLeft`, `.consume`): advances to `.active uid`
(taking `uid` from the verified session state) on success, decrements `attemptsLeft` on
`VaultError`, and transitions to `.closed` once attempts are exhausted. -/
abbrev mfaEp : ApiSpec SessionState :=
  ApiSpec.guard SessionState.mfaPendingPreview (.ep <|
    "mfa" :> Body MfaReq :> Post (Except VaultError MfaResp)
      |>.consume fun (u, n) resp ↦
        match resp with
        | .ok _ => .active u
        | .error _ => if n ≤ 1 then .closed else .mfaPending u (n - 1))

/-- `POST /auth/logout` (in any authenticated state, `.consume`): consumes the session token
and transitions to `.closed`. -/
abbrev logoutEp : ApiSpec SessionState :=
  ApiSpec.guard authedPreview (.ep <|
    "logout" :> Post (NoContent)
      |>.consume fun _ _ ↦ .closed)

/-- Named authentication and session-termination route group. -/
structure AuthRoutes where
  /-- `POST /auth/login`. -/
  login : ApiSpec SessionState := loginEp
  /-- `POST /auth/mfa`. -/
  mfa : ApiSpec SessionState := mfaEp
  /-- `POST /auth/logout`. -/
  logout : ApiSpec SessionState := logoutEp
  deriving ApiGroup

/-! ## Vault entries CRUD sub-API (`/vault/entries/*`) -/

/-- `GET /vault/entries` (in `.active uid`, `.borrow`): lists entries statically proven to
belong to `uid`. -/
abbrev listEntriesEp : Endpoint String :=
  Get OwnedEntries

/-- `POST /vault/entries` (in `.active uid`, `.borrow`): creates a vault entry proven to
belong to `uid`. -/
abbrev createEntryEp : Endpoint String :=
  Body CreateEntryReq :> Post (Created (fun uid ↦ Except VaultError (OwnedEntry uid)))

/-- `GET /vault/entries/:id` (in `.active uid`, `.borrow`): reads a single vault entry proven
to belong to `uid`. -/
abbrev getEntryEp : Endpoint String :=
  Capture "id" Nat :> Get (fun uid ↦ Except VaultError (OwnedEntry uid))

/-- `PUT /vault/entries/:id` (in `.active uid`, `.borrow`): updates a vault entry with
optimistic concurrency, returning the updated entry proven to belong to `uid`. -/
abbrev updateEntryEp : Endpoint String :=
  Capture "id" Nat :> Body UpdateEntryReq :> Put (fun uid ↦ Except VaultError (OwnedEntry uid))

/-- `DELETE /vault/entries/:id` (in `.active uid`, `.borrow`): deletes an owned entry. -/
abbrev deleteEntryEp : Endpoint String :=
  Capture "id" Nat :> Delete (NoContent (Except VaultError Unit))

/-- Named vault-entry CRUD route group written directly over the authenticated `userId`. -/
structure EntriesRoutes where
  /-- `GET /vault/entries`. -/
  list : Endpoint String := listEntriesEp
  /-- `POST /vault/entries`. -/
  create : Endpoint String := createEntryEp
  /-- `GET /vault/entries/:id`. -/
  get : Endpoint String := getEntryEp
  /-- `PUT /vault/entries/:id`. -/
  update : Endpoint String := updateEntryEp
  /-- `DELETE /vault/entries/:id`. -/
  delete : Endpoint String := deleteEntryEp
  deriving ApiGroup

/-! ## Vault lifecycle sub-API (`/vault/{lock,unlock,step-up,export}`) -/

/-- `POST /vault/lock` (in `.active uid`, `.consume`): locks the vault session. -/
abbrev lockEp : ApiSpec SessionState :=
  ApiSpec.guard SessionState.activePreview (.ep <|
    "lock" :> Post (NoContent)
      |>.consume fun uid _ ↦ .locked uid)

/-- `POST /vault/unlock` (in `.locked uid`, `.consume`): re-verifies master password and
returns to `.active uid` on success (staying `.locked uid` on `VaultError`). -/
abbrev unlockEp : ApiSpec SessionState :=
  ApiSpec.guardStay SessionState.lockedPreview (.ep <|
    "unlock" :> Body UnlockReq :> Post (NoContent (Except VaultError Unit))
      |>.consumeOnOk? fun uid _ ↦ .active uid)

/-- `POST /vault/step-up` (in `.active uid`, `.consume`): re-verifies master password and
mints a single-use `.stepUp uid` token authorized for `/vault/export`. -/
abbrev stepUpEp : ApiSpec SessionState :=
  ApiSpec.guardStay SessionState.activePreview (.ep <|
    "step-up" :> Body UnlockReq :> Post (NoContent (Except VaultError Unit))
      |>.consumeOnOk? fun uid _ ↦ .stepUp uid)

/-- `POST /vault/export` (in `.stepUp uid`, `.consume`): exports the entire vault proven to
belong to `uid`, consuming the single-use `.stepUp uid` token and stepping back down to
`.active uid`. -/
abbrev exportVaultEp : ApiSpec SessionState :=
  ApiSpec.guard SessionState.stepUpPreview (.ep <|
    "export" :> Post OwnedExport
      |>.consume fun uid _ ↦ .active uid)

/-- Named session lock/unlock and step-up export route group. -/
structure VaultLifecycleRoutes where
  /-- `POST /vault/lock`. -/
  lock : ApiSpec SessionState := lockEp
  /-- `POST /vault/unlock`. -/
  unlock : ApiSpec SessionState := unlockEp
  /-- `POST /vault/step-up`. -/
  stepUp : ApiSpec SessionState := stepUpEp
  /-- `POST /vault/export`. -/
  exportVault : ApiSpec SessionState := exportVaultEp
  deriving ApiGroup

/-! ## Complete stateful vault API -/

/-- Complete named password-manager session route group. -/
structure VaultRoutes where
  /-- Authentication endpoints mounted under `/auth`. -/
  auth : PrefixedPath AuthRoutes := ⟨["auth"], {}⟩
  /-- Vault CRUD endpoints scoped to `.active uid` and mounted under `/vault/entries`. -/
  entries : PrefixedPath (FocusedBorrow String SessionState EntriesRoutes) :=
    ⟨["vault", "entries"], ⟨SessionState.activePreview, {}⟩⟩
  /-- Session lock/unlock and step-up export endpoints mounted under `/vault`. -/
  lifecycle : PrefixedPath VaultLifecycleRoutes := ⟨["vault"], {}⟩
  deriving ApiGroup

/-- Default stateful vault route-group instance. -/
abbrev vaultRoutes : VaultRoutes := {}

/-- Complete stateful password-manager session `ApiSpec`. -/
abbrev vaultApi : ApiSpec SessionState :=
  HasApiSpec.toApiSpec vaultRoutes

end PasswordManager
