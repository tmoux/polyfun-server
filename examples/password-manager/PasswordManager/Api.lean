module

public import PolyFunServer.Auth.Http
public import PasswordManager.Model

/-! # Declarative API specification for the password manager -/

@[expose] public section

namespace PasswordManager

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

/-- Preview matching any authenticated session state, extracting the `userId`. -/
abbrev authedPreview : SessionState → Option String :=
  prism% | .active u | .locked u | .stepUp u => u

/-- Stateless public endpoints (`GET /health`, `POST /register`). -/
routes PublicRoutes where
  health : GET "health" => PlainText
  register : POST "register" [Body RegisterReq] => Created (Except VaultError RegisterResp)

/-- Authentication and session-termination endpoints mounted under `/auth`. -/
routes AuthRoutes (SessionState) where
  login : POST "login" [Body LoginReq] => Except VaultError LoginResp
    | when SessionState.unauthPred
    | consumeOnOk? fun _ r ↦ .mfaPending r.userId maxMfaAttempts
  mfa : POST "mfa" [Body MfaReq] => Except VaultError MfaResp
    | guard SessionState.mfaPendingPreview
    | consume fun (u, n) r ↦ match r with
        | .ok _ => .active u
        | .error _ => if n ≤ 1 then .closed else .mfaPending u (n - 1)
  logout : POST "logout" => NoContent
    | guard authedPreview
    | consume fun _ _ ↦ .closed

/-- Vault entry CRUD endpoints written directly over the authenticated `userId`. -/
routes EntriesRoutes (String) where
  list : GET => OwnedEntries
  create : POST [Body CreateEntryReq] => fun uid ↦ Created (Except VaultError (OwnedEntry uid))
  get : GET :id : Nat => fun uid ↦ Except VaultError (OwnedEntry uid)
  update : PUT :id : Nat [Body UpdateEntryReq] => fun uid ↦ Except VaultError (OwnedEntry uid)
  delete : DELETE :id : Nat => NoContent (Except VaultError Unit)

/-- Session lock/unlock and single-use step-up export endpoints mounted under `/vault`. -/
routes VaultLifecycleRoutes (SessionState) where
  lock : POST "lock" => NoContent
    | guard SessionState.activePreview
    | consume fun uid _ ↦ .locked uid
  unlock : POST "unlock" [Body UnlockReq] => NoContent (Except VaultError Unit)
    | guard SessionState.lockedPreview
    | consumeOnOk? fun uid _ ↦ .active uid
  stepUp : POST "step-up" [Body UnlockReq] => NoContent (Except VaultError Unit)
    | guard SessionState.activePreview
    | consumeOnOk? fun uid _ ↦ .stepUp uid
  exportVault : POST "export" => OwnedExport
    | guard SessionState.stepUpPreview
    | consume fun uid _ ↦ .active uid

/-- Complete stateful password-manager session route group. -/
routes VaultRoutes (SessionState) where
  mount auth at "auth" => AuthRoutes
  mount entries at "vault/entries" | borrow SessionState.activePreview => EntriesRoutes
  mount lifecycle at "vault" => VaultLifecycleRoutes

/-- Verified dual-API password manager service. -/
service VaultService (SessionState, .unauth) where
  | public  := PublicRoutes.routes
  | session := VaultRoutes.routes

end PasswordManager
