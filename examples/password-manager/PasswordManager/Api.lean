module

public import PolyFunServer.Auth.Http
public import PasswordManager.Model

/-!
# Declarative API specification for the password manager

Declares the public and stateful route groups with `routes` and bundles them into the
kernel-verified `service VaultService` (discharging lawfulness, well-formedness, borrow-safety,
and public/session disjointness automatically).
-/

@[expose] public section

namespace PasswordManager

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

/-- Preview matching any authenticated session state, extracting the authenticated `userId`. -/
abbrev authedPreview : SessionState → Option String :=
  prism% | .active u | .locked u | .stepUp u => u

/-- Stateless public endpoints (`GET /health`, `POST /register`). -/
routes PublicRoutes where
  /-- `GET /health` liveness check. -/
  health : GET "health" => PlainText
  /-- `POST /register` account creation (`201 Created` or `VaultError`). -/
  register : POST "register" [Body RegisterReq] => Created (Except VaultError RegisterResp)

/-- Authentication and session-termination endpoints mounted under `/auth`. -/
routes AuthRoutes (SessionState) where
  /-- `POST /auth/login` (in `.unauth`, `.consumeOnOk?`). -/
  login : POST "login" [Body LoginReq] => Except VaultError LoginResp
    | when SessionState.unauthPred
    | consumeOnOk? fun _ r ↦ .mfaPending r.userId maxMfaAttempts
  /-- `POST /auth/mfa` (in `.mfaPending uid attemptsLeft`, `.consume`). -/
  mfa : POST "mfa" [Body MfaReq] => Except VaultError MfaResp
    | guard SessionState.mfaPendingPreview
    | consume fun (u, n) resp ↦
        match resp with
        | .ok _ => .active u
        | .error _ => if n ≤ 1 then .closed else .mfaPending u (n - 1)
  /-- `POST /auth/logout` (in any authenticated state, `.consume`). -/
  logout : POST "logout" => NoContent
    | guard authedPreview
    | consume fun _ _ ↦ .closed

/-- Vault entry CRUD endpoints written directly over the authenticated `userId`. -/
routes EntriesRoutes (String) where
  /-- `GET /vault/entries`. -/
  list : GET => OwnedEntries
  /-- `POST /vault/entries`. -/
  create : POST [Body CreateEntryReq] => Created (fun uid ↦ Except VaultError (OwnedEntry uid))
  /-- `GET /vault/entries/:id`. -/
  get : GET :id : Nat => fun uid ↦ Except VaultError (OwnedEntry uid)
  /-- `PUT /vault/entries/:id`. -/
  update : PUT :id : Nat [Body UpdateEntryReq] => fun uid ↦ Except VaultError (OwnedEntry uid)
  /-- `DELETE /vault/entries/:id`. -/
  delete : DELETE :id : Nat => NoContent (Except VaultError Unit)

/-- Session lock/unlock and single-use step-up export endpoints mounted under `/vault`. -/
routes VaultLifecycleRoutes (SessionState) where
  /-- `POST /vault/lock` (in `.active uid`, `.consume`). -/
  lock : POST "lock" => NoContent
    | guard SessionState.activePreview
    | consume fun uid _ ↦ .locked uid
  /-- `POST /vault/unlock` (in `.locked uid`, `.consumeOnOk?`). -/
  unlock : POST "unlock" [Body UnlockReq] => NoContent (Except VaultError Unit)
    | guard SessionState.lockedPreview
    | consumeOnOk? fun uid _ ↦ .active uid
  /-- `POST /vault/step-up` (in `.active uid`, `.consumeOnOk?`). -/
  stepUp : POST "step-up" [Body UnlockReq] => NoContent (Except VaultError Unit)
    | guard SessionState.activePreview
    | consumeOnOk? fun uid _ ↦ .stepUp uid
  /-- `POST /vault/export` (in `.stepUp uid`, `.consume`). -/
  exportVault : POST "export" => OwnedExport
    | guard SessionState.stepUpPreview
    | consume fun uid _ ↦ .active uid

/-- Complete stateful password-manager session route group. -/
routes VaultRoutes (SessionState) where
  /-- Authentication endpoints mounted under `/auth`. -/
  mount auth at "auth" => AuthRoutes
  /-- Vault CRUD endpoints scoped to `.active uid` under `/vault/entries`. -/
  mount entries at "vault" / "entries" | borrow SessionState.activePreview => EntriesRoutes
  /-- Session lock/unlock and step-up export endpoints mounted under `/vault`. -/
  mount lifecycle at "vault" => VaultLifecycleRoutes

/-- Verified dual-API password manager service (all routing and codec proofs discharged). -/
service VaultService (SessionState, .unauth) where
  | public  := PublicRoutes.routes
  | session := VaultRoutes.routes

end PasswordManager
