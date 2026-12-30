import PolyFunServer.Auth.Http
import BiscuitDocs.Model

/-! # Declarative API specifications for BiscuitDocs -/
namespace BiscuitDocs
open PolyFunServer.Schema PolyFunServer.Api
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

/-- Document CRUD endpoints over the authenticated `userId` (strictly `.borrow`). -/
routes DocsRoutes (String) where
  list : GET => OwnedDocList
  create : POST [Body CreateDocReq] => fun uid ↦ Except DocError (Created (OwnedDoc uid))
  get : GET :id : Nat => fun uid ↦ Except DocError (OwnedDoc uid)
  update : PUT :id : Nat [Body UpdateDocReq] => fun uid ↦ Except DocError (OwnedDoc uid)
  delete : DELETE :id : Nat => Except DocError NoContent

/-- Verified full BiscuitDocs issuer and workspace service. -/
service DocShareService (DocSessionState, .unauth) where
  public health : GET "health" => PlainText | noRateLimit
  public publicKeys : GET "auth/public-keys" => PublicKeyRingResp
  public register : POST "auth/register" [Body RegisterReq] =>
      Except DocError (Created RegisterResp)
    | tag "auth"
  group auth at "auth" where
    login : POST "login" [Body LoginReq] => Except DocError LoginResp
      | tag "auth" | when .unauth | consumeOnOk fun r ↦ .active r.userId r.role
    delegate : POST "delegate" => DelegateResp
      | when .active u r => (u, r) | spawn fun (uid, role) _ ↦ .active uid role
    logout : POST "logout" => NoContent
      | when .active _ _ | consume .closed
  mount docs at "docs" | when .active u _ => u => DocsRoutes

/-- Verified public-key-only verifier microservice (`/docs/*` only). -/
service DocsVerifierService (DocSessionState, .unauth) where
  public health : GET "health" => PlainText | noRateLimit
  mount docs at "docs" | when .active u _ => u => DocsRoutes

end BiscuitDocs
