import PolyFunServer.Auth.Http
import BiscuitDocs.Model

/-!
# Typed HTTP API specifications for BiscuitDocs

Defines composable, named `ApiGroup` route records:
* `PublicRoutes` / `publicApi`: stateless `GET /health`, `GET /auth/public-keys`,
  and `POST /auth/register`.
* `VerifierPublicRoutes` / `verifierPublicApi`: stateless `GET /health` for the
  public-key-only verifier microservice.
* `AuthRoutes`: `/auth/login` (`.consumeOnOk`), `/auth/delegate` (`.spawn`), and
  `/auth/logout` (`.consume`).
* `DocsRoutes`: `/docs` CRUD written directly over `(userId, role)` with strictly `.borrow`
  usage and ownership-refined `OwnedDoc` / `OwnedDocList` responses.
* `DocShareRoutes` / `docShareApi`: full issuer + document workspace API.
* `DocsVerifierRoutes` / `docsVerifierApi`: document-only API mounted on the
  public-key-only verifier microservice (zero `.spawn`/`.consume` endpoints).
-/

namespace BiscuitDocs

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation

/-! ## Composite guards -/

/-- Guard matching any authenticated session state (`.active uid role`), returning `(uid, role)`. -/
abbrev activeCtxGuard : StateGuard DocSessionState :=
  DocSessionState.activeGuard

/-! ## Public stateless APIs -/

/-- `GET /health` returning `200 OK` plain text. -/
abbrev healthEp : Endpoint :=
  "health" :> Get PlainText

/-- `GET /auth/public-keys` publishing active and retired Ed25519 root public keys. -/
abbrev publicKeysEp : Endpoint :=
  "auth" :> "public-keys" :> Get PublicKeyRingResp

/-- `POST /auth/register` creating a new workspace account (`201 Created` or `DocError`). -/
abbrev registerEp : Endpoint :=
  "auth" :> "register" :> ReqBody RegisterReq :> PostCreated (Except DocError RegisterResp)

/-- Named public route group for the full BiscuitDocs server. -/
structure PublicRoutes where
  /-- `GET /health` liveness check. -/
  health : Endpoint := healthEp
  /-- `GET /auth/public-keys` public verification key ring. -/
  publicKeys : Endpoint := publicKeysEp
  /-- `POST /auth/register` account creation. -/
  register : Endpoint := registerEp
  deriving ApiGroup

/-- Default public route-group instance. -/
def publicRoutes : PublicRoutes := {}

/-- Combined public stateless `ApiSpec` for the full server. -/
abbrev publicApi : ApiSpec :=
  HasApiSpec.toApiSpec publicRoutes

/-- Named public route group for the public-key-only verifier microservice. -/
structure VerifierPublicRoutes where
  /-- `GET /health` liveness check. -/
  health : Endpoint := healthEp
  deriving ApiGroup

/-- Default verifier public route-group instance. -/
def verifierPublicRoutes : VerifierPublicRoutes := {}

/-- Combined public stateless `ApiSpec` for the verifier microservice. -/
abbrev verifierPublicApi : ApiSpec :=
  HasApiSpec.toApiSpec verifierPublicRoutes

/-! ## Authentication sub-API (`/auth/*`) -/

/-- `POST /auth/login` (in `.unauth`, `.consumeOnOk`): authenticates credentials and mints a
root-signed Ed25519 Biscuit token carrying `.active r.userId r.role`. -/
abbrev loginEp : Endpoint DocSessionState :=
  "login" :> ReqBody LoginReq :> Post (Except DocError LoginResp) DocSessionState.unauthGuard
    |>.consumeOnOk fun _ r ↦ .active r.userId r.role

/-- `POST /auth/delegate` (in `.active uid role`, `.spawn`): mints an independent, revocable
child Biscuit token with the same `(uid, role)` without invalidating the caller's session.
Clients can attenuate the returned child token offline (e.g. read-only, single-doc, expiring)
and revoke it later without terminating their primary session. -/
abbrev delegateEp : Endpoint DocSessionState :=
  "delegate" :> PostDep activeCtxGuard (fun _ ↦ DelegateResp)
    |>.spawn fun (uid, role) _ ↦ .active uid role

/-- `POST /auth/logout` (in `.active uid role`, `.consume`): burns the session token nullifier
and transitions to `.closed`. -/
abbrev logoutEp : Endpoint DocSessionState :=
  "logout" :> PostNoContent Unit activeCtxGuard
    |>.consume fun _ _ ↦ .closed

/-- Named authentication and delegation route group mounted under `/auth`. -/
structure AuthRoutes where
  /-- `POST /auth/login`. -/
  login : Endpoint DocSessionState := loginEp
  /-- `POST /auth/delegate`. -/
  delegate : Endpoint DocSessionState := delegateEp
  /-- `POST /auth/logout`. -/
  logout : Endpoint DocSessionState := logoutEp
  deriving ApiGroup

/-! ## Document CRUD sub-API (`/docs/*`) -/

/-- `GET /docs` (`.borrow`): lists document summaries statically proven owned by `ctx.1`. -/
abbrev listDocsEp : Endpoint (String × Role) :=
  GetDep (StateGuard.id (String × Role)) (fun ctx ↦ OwnedDocList ctx.1)

/-- `POST /docs` (`201 Created`, `.borrow`): creates a document owned by `ctx.1`. -/
abbrev createDocEp : Endpoint (String × Role) :=
  ReqBody CreateDocReq :>
    PostCreatedDep (StateGuard.id (String × Role)) (fun ctx ↦ Except DocError (OwnedDoc ctx.1))

/-- `GET /docs/:id` (`.borrow`): fetches a single document owned by `ctx.1`. -/
abbrev getDocEp : Endpoint (String × Role) :=
  Capture "id" Nat :>
    GetDep (StateGuard.id (String × Role)) (fun ctx ↦ Except DocError (OwnedDoc ctx.1))

/-- `PUT /docs/:id` (`.borrow`): updates a document owned by `ctx.1` with optimistic locking. -/
abbrev updateDocEp : Endpoint (String × Role) :=
  Capture "id" Nat :> ReqBody UpdateDocReq :>
    PutDep (StateGuard.id (String × Role)) (fun ctx ↦ Except DocError (OwnedDoc ctx.1))

/-- `DELETE /docs/:id` (`204 No Content`, `.borrow`): deletes a document owned by `ctx.1`. -/
abbrev deleteDocEp : Endpoint (String × Role) :=
  Capture "id" Nat :> DeleteNoContent (Except DocError Unit) (StateGuard.id (String × Role))

/-- Named document CRUD route group written over `(userId, role)`. -/
structure DocsRoutes where
  /-- `GET /docs`. -/
  list : Endpoint (String × Role) := listDocsEp
  /-- `POST /docs`. -/
  create : Endpoint (String × Role) := createDocEp
  /-- `GET /docs/:id`. -/
  get : Endpoint (String × Role) := getDocEp
  /-- `PUT /docs/:id`. -/
  update : Endpoint (String × Role) := updateDocEp
  /-- `DELETE /docs/:id`. -/
  delete : Endpoint (String × Role) := deleteDocEp
  deriving ApiGroup

/-! ## Complete workspace & verifier APIs -/

/-- Complete named route group for the full BiscuitDocs server. -/
structure DocShareRoutes where
  /-- Authentication and delegation endpoints mounted under `/auth`. -/
  auth : PrefixedPath AuthRoutes := ⟨["auth"], {}⟩
  /-- Document CRUD endpoints scoped to `.active uid role` under `/docs`. -/
  docs : PrefixedPath
      (Focused (String × Role) (String × Role) DocSessionState DocSessionState DocsRoutes) :=
    ⟨["docs"], Focused.guardBorrow activeCtxGuard {}⟩
  deriving ApiGroup

/-- Default full workspace route-group instance. -/
def docShareRoutes : DocShareRoutes := {}

/-- Complete stateful `ApiSpec` for the full BiscuitDocs server. -/
abbrev docShareApi : ApiSpec DocSessionState :=
  HasApiSpec.toApiSpec docShareRoutes

/-- Named route group for the public-key-only verifier microservice (`/docs/*` only). -/
structure DocsVerifierRoutes where
  /-- Document CRUD endpoints scoped to `.active uid role` under `/docs`. -/
  docs : PrefixedPath
      (Focused (String × Role) (String × Role) DocSessionState DocSessionState DocsRoutes) :=
    ⟨["docs"], Focused.guardBorrow activeCtxGuard {}⟩
  deriving ApiGroup

/-- Default verifier route-group instance. -/
def docsVerifierRoutes : DocsVerifierRoutes := {}

/-- Complete stateful `ApiSpec` for the public-key-only verifier microservice. -/
abbrev docsVerifierApi : ApiSpec DocSessionState :=
  HasApiSpec.toApiSpec docsVerifierRoutes

end BiscuitDocs
