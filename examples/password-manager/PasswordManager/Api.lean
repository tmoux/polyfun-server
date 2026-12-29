module

public import PolyFunServer.Auth.Http
public import PasswordManager.Model

/-! # Declarative API specification for the password manager -/

@[expose] public section

namespace PasswordManager

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

/-- Stateless public endpoints (`GET /health`, `POST /register`). -/
routes PublicRoutes where
  health : GET "health" => PlainText
    | noRateLimit
  register : POST "register" [Body RegisterReq] => Created (Except VaultError RegisterResp)
    | tag "auth"

/-- Authentication and session-termination endpoints mounted under `/auth`. -/
routes AuthRoutes (SessionState) where
  login : POST "login" [Body LoginReq] => Except VaultError LoginResp
    | tag "auth"
    | when .unauth
    | consumeOnOk fun _ r ↦ .mfaPending r.userId maxMfaAttempts
  mfa : POST "mfa" [Body MfaReq] => Except VaultError MfaResp
    | tag "auth"
    | when .mfaPending u n => (u, n)
    | consume fun (u, n) r ↦ match r with
        | .ok _ => .active u
        | .error _ => if n ≤ 1 then .closed else .mfaPending u (n - 1)
  logout : POST "logout" => NoContent
    | when .active u | .locked u | .stepUp u => u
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
    | when .active u => u
    | consume fun uid _ ↦ .locked uid
  unlock : POST "unlock" [Body UnlockReq] => NoContent (Except VaultError Unit)
    | tag "auth"
    | when .locked u => u
    | consumeOnOk fun uid _ ↦ .active uid
  stepUp : POST "step-up" [Body UnlockReq] => NoContent (Except VaultError Unit)
    | tag "auth"
    | when .active u => u
    | consumeOnOk fun uid _ ↦ .stepUp uid
  exportVault : POST "export" => OwnedExport
    | when .stepUp u => u
    | consume fun uid _ ↦ .active uid

/-- Complete stateful password-manager session route group. -/
routes VaultRoutes (SessionState) where
  mount auth at "auth" => AuthRoutes
  mount entries at "vault/entries" | borrow (prism% | .active u => u) => EntriesRoutes
  mount lifecycle at "vault" => VaultLifecycleRoutes

/-- Verified dual-API password manager service. -/
service VaultService (SessionState, .unauth) where
  | public  := PublicRoutes.routes
  | session := VaultRoutes.routes

end PasswordManager
