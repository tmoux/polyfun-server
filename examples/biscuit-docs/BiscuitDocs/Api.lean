import PolyFunServer.Auth.Http
import BiscuitDocs.Model

/-!
# Declarative API specifications for BiscuitDocs

Declares both the full workspace service (`DocShareService`) and the public-key-only verifier
microservice (`DocsVerifierService`) via `routes` and `service`, automatically discharging
codec lawfulness, well-formedness, borrow-safety, and public/session disjointness.
-/

namespace BiscuitDocs

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

/-- Preview matching any authenticated session state (`.active uid role`). -/
abbrev activeCtxPreview : DocSessionState → Option (String × Role) :=
  DocSessionState.activePreview

/-- Public stateless routes for the full BiscuitDocs server. -/
routes PublicRoutes where
  /-- `GET /health` liveness check. -/
  health : GET "health" => PlainText
  /-- `GET /auth/public-keys` public verification key ring. -/
  publicKeys : GET "auth" / "public-keys" => PublicKeyRingResp
  /-- `POST /auth/register` account creation. -/
  register : POST "auth" / "register" [Body RegisterReq] => Created (Except DocError RegisterResp)

/-- Public stateless routes for the public-key-only verifier microservice. -/
routes VerifierPublicRoutes where
  /-- `GET /health` liveness check. -/
  health : GET "health" => PlainText

/-- Authentication and delegation endpoints mounted under `/auth`. -/
routes AuthRoutes (DocSessionState) where
  /-- `POST /auth/login` (`.consumeOnOk?`). -/
  login : POST "login" [Body LoginReq] => Except DocError LoginResp
    | when DocSessionState.unauthPred
    | consumeOnOk? fun _ r ↦ .active r.userId r.role
  /-- `POST /auth/delegate` (`.spawn`) minting an independent revocable child Biscuit. -/
  delegate : POST "delegate" => (fun (_ : String × Role) ↦ DelegateResp)
    | guard activeCtxPreview
    | spawn fun (uid, role) _ ↦ .active uid role
  /-- `POST /auth/logout` (`.consume`) burning the session token nullifier. -/
  logout : POST "logout" => NoContent
    | guard activeCtxPreview
    | consume fun _ _ ↦ .closed

/-- Document CRUD endpoints written directly over `(userId, role)` (strictly `.borrow`). -/
routes DocsRoutes (String × Role) where
  /-- `GET /docs`. -/
  list : GET => (fun ctx : String × Role ↦ OwnedDocList ctx.1)
  /-- `POST /docs` (`201 Created`). -/
  create : POST [Body CreateDocReq] =>
    Created (fun ctx : String × Role ↦ Except DocError (OwnedDoc ctx.1))
  /-- `GET /docs/:id`. -/
  get : GET :id : Nat => (fun ctx : String × Role ↦ Except DocError (OwnedDoc ctx.1))
  /-- `PUT /docs/:id`. -/
  update : PUT :id : Nat [Body UpdateDocReq] =>
    (fun ctx : String × Role ↦ Except DocError (OwnedDoc ctx.1))
  /-- `DELETE /docs/:id` (`204 No Content`). -/
  delete : DELETE :id : Nat => NoContent (Except DocError Unit)

/-- Complete stateful route group for the full BiscuitDocs server. -/
routes DocShareRoutes (DocSessionState) where
  /-- Authentication and delegation endpoints mounted under `/auth`. -/
  mount auth at "auth" => AuthRoutes
  /-- Document CRUD endpoints scoped to `.active uid role` under `/docs`. -/
  mount docs at "docs" | borrow activeCtxPreview => DocsRoutes

/-- Complete stateful route group for the public-key-only verifier microservice. -/
routes DocsVerifierRoutes (DocSessionState) where
  /-- Document CRUD endpoints scoped to `.active uid role` under `/docs`. -/
  mount docs at "docs" | borrow activeCtxPreview => DocsRoutes

/-- Verified full BiscuitDocs issuer and workspace service. -/
service DocShareService (DocSessionState, .unauth) where
  | public  := PublicRoutes.routes
  | session := DocShareRoutes.routes

/-- Verified public-key-only verifier microservice (`/docs/*` only). -/
service DocsVerifierService (DocSessionState, .unauth) where
  | public  := VerifierPublicRoutes.routes
  | session := DocsVerifierRoutes.routes

/-- Every endpoint on `DocsVerifierService` is `.borrow`, statically eliminating `IssueE` and
`NullifierOp.burn` via `Auth.compileVerifier`. -/
theorem docsVerifierService_allBorrow : DocsVerifierService.protocol.AllBorrow :=
  DocsVerifierService.sessionApi.toProtocol_allBorrow .unauth
    (by dsimp only [DocsVerifierService]; decide) DocsVerifierService.sessionBorrowSafe

end BiscuitDocs
