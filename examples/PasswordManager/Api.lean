module

public import PolyFunServer.Auth.Http
public import PasswordManager.Model

/-!
# Typed HTTP API specifications for the password manager

Defines composable, modular `ApiSpec` definitions:
* `publicApi : ApiSpec`: stateless public endpoints (`GET /health`, `POST /register`).
* `authApi : ApiSpec SessionState`: login, MFA verification, and logout under `/auth`.
* `entriesApi : ApiSpec SessionState`: vault CRUD endpoints scoped to `.active uid` under
  `/vault/entries`, returning ownership-refined `OwnedEntry` / `OwnedEntries` responses.
* `vaultLifecycleApi : ApiSpec SessionState`: session lock/unlock and single-use step-up export
  under `/vault`.
* `vaultApi : ApiSpec SessionState`: top-level composition `authApi :<|> entriesApi :<|>
  vaultLifecycleApi`.
-/

@[expose] public section

namespace PasswordManager

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation

/-! ## Composite state guard -/

/-- Guard matching any authenticated session state (`.active`, `.locked`, `.stepUp`),
extracting the authenticated `userId`. -/
abbrev authedGuard : StateGuard SessionState :=
  prism% | .active u | .locked u | .stepUp u => u

/-! ## Public stateless API -/

/-- `GET /health` returning `200 OK` plain text. -/
abbrev healthEp : Endpoint :=
  "health" :> Get PlainText

/-- `POST /register` creating a new user account (`201 Created` or `VaultError`). -/
abbrev registerEp : Endpoint :=
  "register" :> ReqBody RegisterReq :> PostCreated (Except VaultError RegisterResp)

/-- Combined public stateless API. -/
abbrev publicApi : ApiSpec :=
  healthEp :<|> registerEp

/-! ## Authentication sub-API (`/auth/*`) -/

/-- `POST /auth/login` (in `.unauth`, `.consume`): advances to `.mfaPending resp.userId
`maxMfaAttempts` on success, or stays in `.unauth` on `VaultError`. -/
abbrev loginEp : Endpoint SessionState :=
  "login" :> ReqBody LoginReq :> Post (Except VaultError LoginResp) SessionState.unauthGuard
    |>.consumeOnOk fun _ r ↦ .mfaPending r.userId maxMfaAttempts

/-- `POST /auth/mfa` (in `.mfaPending uid attemptsLeft`, `.consume`): advances to `.active uid`
(taking `uid` from the verified session state) on success, decrements `attemptsLeft` on
`VaultError`, and transitions to `.closed` once attempts are exhausted. -/
abbrev mfaEp : Endpoint SessionState :=
  "mfa" :> ReqBody MfaReq :> Post (Except VaultError MfaResp) SessionState.mfaPendingGuard
    |>.consume fun (u, n) resp ↦
      match resp with
      | .ok _ => .active u
      | .error _ => if n ≤ 1 then .closed else .mfaPending u (n - 1)

/-- `POST /auth/logout` (in any authenticated state, `.consume`): consumes the session token
and transitions to `.closed`. -/
abbrev logoutEp : Endpoint SessionState :=
  "logout" :> PostNoContent Unit authedGuard
    |>.consume fun _ _ ↦ .closed

/-- Authentication and session-termination sub-API mounted under `/auth`. -/
abbrev authApi : ApiSpec SessionState :=
  "auth" :> (loginEp :<|> mfaEp :<|> logoutEp)

/-! ## Vault entries CRUD sub-API (`/vault/entries/*`) -/

/-- `GET /vault/entries` (in `.active uid`, `.borrow`): lists entries statically proven to
belong to `uid`. -/
abbrev listEntriesEp : Endpoint String :=
  GetDep (StateGuard.id String) OwnedEntries

/-- `POST /vault/entries` (in `.active uid`, `.borrow`): creates a vault entry proven to
belong to `uid`. -/
abbrev createEntryEp : Endpoint String :=
  ReqBody CreateEntryReq :>
    PostCreatedDep (StateGuard.id String) (fun uid ↦ Except VaultError (OwnedEntry uid))

/-- `GET /vault/entries/:id` (in `.active uid`, `.borrow`): reads a single vault entry proven
to belong to `uid`. -/
abbrev getEntryEp : Endpoint String :=
  Capture "id" Nat :>
    GetDep (StateGuard.id String) (fun uid ↦ Except VaultError (OwnedEntry uid))

/-- `PUT /vault/entries/:id` (in `.active uid`, `.borrow`): updates a vault entry with
optimistic concurrency, returning the updated entry proven to belong to `uid`. -/
abbrev updateEntryEp : Endpoint String :=
  Capture "id" Nat :> ReqBody UpdateEntryReq :>
    PutDep (StateGuard.id String) (fun uid ↦ Except VaultError (OwnedEntry uid))

/-- `DELETE /vault/entries/:id` (in `.active uid`, `.borrow`): deletes an owned entry. -/
abbrev deleteEntryEp : Endpoint String :=
  Capture "id" Nat :> DeleteNoContent (Except VaultError Unit) (StateGuard.id String)

/-- Vault entries CRUD sub-API scoped to `.active uid` and mounted under `/vault/entries`. -/
abbrev entriesApi : ApiSpec SessionState :=
  "vault" :> "entries" :>
    ApiSpec.guardBorrow SessionState.activeGuard
      (listEntriesEp :<|> createEntryEp :<|> getEntryEp :<|> updateEntryEp :<|> deleteEntryEp)

/-! ## Vault lifecycle sub-API (`/vault/{lock,unlock,step-up,export}`) -/

/-- `POST /vault/lock` (in `.active uid`, `.consume`): locks the vault session. -/
abbrev lockEp : Endpoint SessionState :=
  "lock" :> PostNoContent Unit SessionState.activeGuard
    |>.consume fun uid _ ↦ .locked uid

/-- `POST /vault/unlock` (in `.locked uid`, `.consume`): re-verifies master password and
returns to `.active uid` on success (staying `.locked uid` on `VaultError`). -/
abbrev unlockEp : Endpoint SessionState :=
  "unlock" :> ReqBody UnlockReq :> PostNoContent (Except VaultError Unit) SessionState.lockedGuard
    |>.consumeOnOk fun uid _ ↦ .active uid

/-- `POST /vault/step-up` (in `.active uid`, `.consume`): re-verifies master password and
mints a single-use `.stepUp uid` token authorized for `/vault/export`. -/
abbrev stepUpEp : Endpoint SessionState :=
  "step-up" :> ReqBody UnlockReq :> PostNoContent (Except VaultError Unit) SessionState.activeGuard
    |>.consumeOnOk fun uid _ ↦ .stepUp uid

/-- `POST /vault/export` (in `.stepUp uid`, `.consume`): exports the entire vault proven to
belong to `uid`, consuming the single-use `.stepUp uid` token and stepping back down to
`.active uid`. -/
abbrev exportVaultEp : Endpoint SessionState :=
  "export" :> PostDep SessionState.stepUpGuard OwnedExport
    |>.consume fun uid _ ↦ .active uid

/-- Session lock/unlock and step-up export sub-API mounted under `/vault`. -/
abbrev vaultLifecycleApi : ApiSpec SessionState :=
  "vault" :> (lockEp :<|> unlockEp :<|> stepUpEp :<|> exportVaultEp)

/-! ## Complete stateful vault API -/

/-- Complete stateful password-manager session `ApiSpec`. -/
abbrev vaultApi : ApiSpec SessionState :=
  authApi :<|> entriesApi :<|> vaultLifecycleApi

end PasswordManager
