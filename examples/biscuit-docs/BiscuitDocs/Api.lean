import PolyFunServer.Auth.Http
import BiscuitDocs.Model

/-! # Declarative API specifications for BiscuitDocs -/

namespace BiscuitDocs

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

/-- Preview matching any authenticated session state (`.active uid role`). -/
abbrev activeCtxPreview : DocSessionState → Option (String × Role) :=
  DocSessionState.activePreview

/-- Preview matching any authenticated session state, extracting only `userId`. -/
abbrev activeUserPreview : DocSessionState → Option String :=
  prism% | .active u _ => u

/-- Public stateless routes for the full BiscuitDocs server. -/
routes PublicRoutes where
  health : GET "health" => PlainText
  publicKeys : GET "auth/public-keys" => PublicKeyRingResp
  register : POST "auth/register" [Body RegisterReq] => Created (Except DocError RegisterResp)

/-- Public stateless routes for the public-key-only verifier microservice. -/
routes VerifierPublicRoutes where
  health : GET "health" => PlainText

/-- Authentication and delegation endpoints mounted under `/auth`. -/
routes AuthRoutes (DocSessionState) where
  login : POST "login" [Body LoginReq] => Except DocError LoginResp
    | when DocSessionState.unauthPred
    | consumeOnOk? fun _ r ↦ .active r.userId r.role
  delegate : POST "delegate" => DelegateResp
    | guard activeCtxPreview
    | spawn fun (uid, role) _ ↦ .active uid role
  logout : POST "logout" => NoContent
    | guard activeCtxPreview
    | consume fun _ _ ↦ .closed

/-- Document CRUD endpoints over the authenticated `userId` (strictly `.borrow`). -/
routes DocsRoutes (String) where
  list : GET => OwnedDocList
  create : POST [Body CreateDocReq] => fun uid ↦ Created (Except DocError (OwnedDoc uid))
  get : GET :id : Nat => fun uid ↦ Except DocError (OwnedDoc uid)
  update : PUT :id : Nat [Body UpdateDocReq] => fun uid ↦ Except DocError (OwnedDoc uid)
  delete : DELETE :id : Nat => NoContent (Except DocError Unit)

/-- Complete stateful route group for the full BiscuitDocs server. -/
routes DocShareRoutes (DocSessionState) where
  mount auth at "auth" => AuthRoutes
  mount docs at "docs" | borrow activeUserPreview => DocsRoutes

/-- Complete stateful route group for the public-key-only verifier microservice. -/
routes DocsVerifierRoutes (DocSessionState) where
  mount docs at "docs" | borrow activeUserPreview => DocsRoutes

/-- Verified full BiscuitDocs issuer and workspace service. -/
service DocShareService (DocSessionState, .unauth) where
  | public  := PublicRoutes.routes
  | session := DocShareRoutes.routes

/-- Verified public-key-only verifier microservice (`/docs/*` only). -/
service DocsVerifierService (DocSessionState, .unauth) where
  | public  := VerifierPublicRoutes.routes
  | session := DocsVerifierRoutes.routes

end BiscuitDocs
