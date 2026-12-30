module

public import PolyFunServer.Auth.Http
public import PasswordManager.Model

/-! # Declarative API specification for the password manager -/

@[expose] public section
namespace PasswordManager
open PolyFunServer.Schema PolyFunServer.Api
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

/-- Vault entry CRUD endpoints written directly over the authenticated `userId`. -/
routes EntriesRoutes (String) where
  list : GET => OwnedEntries
  create : POST [Body CreateEntryReq] => fun uid ↦ Except VaultError (Created (OwnedEntry uid))
  get : GET :id : Nat => fun uid ↦ Except VaultError (OwnedEntry uid)
  update : PUT :id : Nat [Body UpdateEntryReq] => fun uid ↦ Except VaultError (OwnedEntry uid)
  delete : DELETE :id : Nat => Except VaultError NoContent
/-- Verified dual-API password manager service. -/
service VaultService (SessionState, .unauth) where
  public health : GET "health" => PlainText | noRateLimit
  public register : POST "register" [Body RegisterReq] => Except VaultError (Created RegisterResp)
    | tag "auth"
  group auth at "auth" where
    login : POST "login" [Body LoginReq] => Except VaultError LoginResp
      | tag "auth" | when .unauth | consumeOnOk fun r ↦ .mfaPending r.userId maxMfaAttempts
    mfa : POST "mfa" [Body MfaReq] => Except VaultError MfaResp
      | tag "auth" | when .mfaPending u n => (u, n)
      | consume fun (u, n) r ↦ match r with
          | .ok _ => .active u
          | .error _ => if n ≤ 1 then .closed else .mfaPending u (n - 1)
    logout : POST "logout" => NoContent
      | when .active _ | .locked _ | .stepUp _ | consume .closed
  mount entries at "vault/entries" | when .active u => u => EntriesRoutes
  group lifecycle at "vault" where
    lock : POST "lock" => NoContent
      | when .active u => u | consume fun uid _ ↦ .locked uid
    unlock : POST "unlock" [Body UnlockReq] => Except VaultError NoContent
      | tag "auth" | when .locked u => u | consumeOnOk fun uid _ ↦ .active uid
    stepUp : POST "step-up" [Body UnlockReq] => Except VaultError NoContent
      | tag "auth" | when .active u => u | consumeOnOk fun uid _ ↦ .stepUp uid
    exportVault : POST "export" => OwnedExport
      | when .stepUp u => u | consume fun uid _ ↦ .active uid

end PasswordManager
