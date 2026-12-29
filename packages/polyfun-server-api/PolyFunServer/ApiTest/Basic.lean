import LSpec
import PolyFunServer.Api

/-!
# Tests for `PolyFunServer.Api`

Exercises the typed HTTP API specification DSL, unified request/response codecs,
stateless and stateful routing, `httpServer` / `httpServerExcept` / `httpClient`,
curried client generation, first-class `ApiSpec.{prefixPath,focusOptic,focus,focusBorrow}`,
`Endpoint.refine`, `deriving StateGuards` / `ApiGroup`, and kernel-verified soundness theorems.
-/

namespace PolyFunServer.ApiTest.Basic

open LSpec PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
open scoped PolyFunServer.Api.Notation

/-! ## Domain types with lawful schemas -/

/-- Sample item returned by the stateless test API. -/
structure Item where
  /-- Item identifier. -/
  id : Nat
  /-- Item title. -/
  title : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Request payload for creating a new item. -/
structure CreateItem where
  /-- New item title. -/
  title : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Typed domain error for fallible endpoints. -/
inductive ItemErr where
  /-- Requested item does not exist. -/
  | notFound
  /-- Conflicting item or credentials. -/
  | conflict
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

instance : ErrorStatus ItemErr where
  toStatus
    | .notFound => .notFound
    | .conflict => .conflict

private inductive MissingStatusErr where
  | oops
  deriving HasSchema

/-- error: failed to synthesize instance of type class
  HttpResponseCodec Std.Http.Status.ok (Except MissingStatusErr String) -/
#guard_msgs (substring := true) in
example : HttpResponseCodec .ok (Except MissingStatusErr String) := inferInstance

/-! ## Stateless API specification -/

/-- `GET /health` returning plain text. -/
abbrev healthEp : Endpoint :=
  "health" :> Get PlainText

/-- `GET /items?limit=<Nat>&verbose` returning JSON list. -/
abbrev listItemsEp : Endpoint :=
  "items" :> Query "limit" (Option Nat) :> Query "verbose" Bool :> Get (List Item)

/-- `GET /items/:id` with optional header, typed response header, and fallible body. -/
abbrev getItemEp : Endpoint :=
  "items" :> Capture "id" Nat :> Header "x-trace" (Option String) :>
    Get (WithHeader "x-item-id" Nat (Except ItemErr Item))

/-- `POST /items` with required API key header and JSON body returning `201 Created`. -/
abbrev createItemEp : Endpoint :=
  "items" :> Header "x-api-key" String :> Body CreateItem :>
    Post (Created (Except ItemErr Item))

/-- `DELETE /items/:id` returning `204 No Content`. -/
abbrev deleteItemEp : Endpoint :=
  "items" :> Capture "id" Nat :> Delete (NoContent)

/-- Combined stateless test API. -/
abbrev statelessApi : ApiSpec :=
  healthEp :<|> listItemsEp :<|> getItemEp :<|> createItemEp :<|> deleteItemEp

theorem statelessApi_lawful : statelessApi.Lawful := by api_lawful

theorem statelessApi_wf : statelessApi.WellFormedAt PUnit.unit = true := by
  decide

/-! ## Stateless handler & client round-trip -/

/-- Sample pure handler implementation for `statelessApi`. -/
def statelessHandlers : statelessApi.ServerT Id :=
  ⟨⟨"ok"⟩,
   fun limit verbose ↦
     let n := limit.getD (if verbose then 2 else 1)
     pure (if n == 0 then [] else [⟨1, "alpha"⟩]),
   fun id _trace ↦
     if id == 1 then pure ⟨id, .ok ⟨1, "alpha"⟩⟩
     else pure ⟨id, .error .notFound⟩,
   fun apiKey body ↦
     if apiKey == "secret" then pure (.ok ⟨42, body.title⟩)
     else pure (.error .conflict),
   fun _id ↦ pure ()⟩

/-- Stateless HTTP wire handler compiled via trie-backed `httpServer`. -/
def statelessHttpHandler : Handler Id (HttpWire HttpBody) :=
  (httpServer statelessApi).apply statelessHandlers.toPFunctorHandler

/-- Curried client generated from `statelessApi` and wired directly to `statelessHttpHandler`. -/
def statelessClient : statelessApi.ClientT Id ClientError :=
  statelessApi.toClient ((httpClient statelessApi).apply statelessHttpHandler)

-- Verify curried client calls round-trip through the full HTTP wire layer.
private def isOkEq {α : Type} [DecidableEq α] (r : Except ClientError α) (expected : α) : Bool :=
  match r with
  | .ok v => decide (v = expected)
  | .error _ => false

-- Codec edge cases: wrong content-type on `PlainText`, wrong status code on `Except E α`.
example :
    (HttpResponseCodec.decodeResp (status := .ok) (resp := PlainText)
      ⟨.ok, [], .raw "application/octet-stream" ByteArray.empty⟩).isOk = false := rfl

example :
    (HttpResponseCodec.decodeResp (status := .ok) (resp := Except ItemErr Item)
      ⟨.conflict, [], .json (HasSchema.encodeJson ItemErr.notFound)⟩).isOk = false := rfl

-- Additional route parts (`RawBody`, required `Query`), `ApiSpec.prefixPath`, and `:<|>`.
/-- Raw binary upload with required query parameter. -/
abbrev uploadEp : Endpoint PUnit PUnit :=
  "upload" :> Query "name" String :> RawBody "application/octet-stream" :> Post PlainText

/-- Versioned raw upload API using `ApiSpec.prefixPath`. -/
abbrev versionedApi : ApiSpec PUnit PUnit :=
  ApiSpec.prefixPath ["api", "v1"] (healthEp :<|> uploadEp)

/-- Definitional invariance of `ServerT` under `ApiSpec.prefixPath`. -/
example : versionedApi.ServerT IO = (healthEp :<|> uploadEp).ServerT IO := rfl

/-- Typed handlers combined with `:<|>`. -/
def versionedHealthHandler : healthEp.HandlerT Id :=
  (PlainText.mk "v1-ok" : Id PlainText)

/-- Typed upload handler returning the requested filename. -/
def versionedUploadHandler : uploadEp.HandlerT Id :=
  fun name _bytes ↦ pure ⟨name⟩

/-- Combined handlers for `versionedApi` built with `:<|>`. -/
def versionedHandlers : versionedApi.ServerT Id :=
  versionedHealthHandler :<|> versionedUploadHandler

/-- Compiled wire handler for `versionedApi`. -/
def versionedHttp : Handler Id (HttpWire HttpBody) :=
  (httpServer versionedApi).apply versionedHandlers.toPFunctorHandler

-- `ServerT.hoist` naturality and `httpAdapter` composition.
theorem versioned_hoist_comm (req : versionedApi.toTransitionSpec.toIPFunctor.sigmaPFunctor.A) :
    (versionedHandlers.hoist (fun (x : Id _) ↦ Option.some x)).toServer req =
      Option.some (versionedHandlers.toServer req) :=
  ApiSpec.ServerT.toServer_hoist (fun (x : Id _) ↦ Option.some x) versionedHandlers req

-- Verify `httpServerExcept` short-circuiting from `ExceptT HttpError Id`.
/-- Single-endpoint API for testing `ExceptT HttpError` short-circuiting. -/
abbrev fallibleEp : Endpoint PUnit PUnit :=
  "secret" :> Capture "id" Nat :> Get Item

/-- Single-endpoint `ApiSpec` wrapping `fallibleEp`. -/
abbrev fallibleApi : ApiSpec PUnit PUnit :=
  .ep fallibleEp

/-- Server handler in `ExceptT HttpError Id`. -/
def fallibleServer : Handler (ExceptT HttpError Id) fallibleApi.toPFunctor :=
  ApiSpec.ServerT.toPFunctorHandler (api := fallibleApi) fun (id : Nat) ↦
    if id == 7 then pure ⟨7, "classified"⟩
    else throw (HttpError.forbidden "access denied")

/-- HTTP handler wired via `httpServerExcept`. -/
def fallibleHttp : Handler Id (HttpWire HttpBody) :=
  (httpServerExcept fallibleApi).apply (Handler.exceptAnswers fallibleServer)

-- Verify API introspection.
example : statelessApi.describe.length = 5 := rfl

-- Kernel-verified end-to-end round-trip and charge bound instantiations.
theorem stateless_roundtrip (req : statelessApi.toPFunctor.A) :
    ((httpClient statelessApi).andThen (httpServer statelessApi)).apply
      statelessHandlers.toPFunctorHandler req =
      Except.ok <$> statelessHandlers.toPFunctorHandler req :=
  httpClient_apply_httpServer statelessApi statelessApi_lawful statelessApi_wf _ req

theorem stateless_charge :
    (httpServer statelessApi).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  httpServer_withinCharge statelessApi

theorem fallible_charge :
    (httpServerExcept fallibleApi).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  httpServerExcept_withinCharge fallibleApi

theorem stateless_client_charge :
    (httpClient statelessApi).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  httpClient_withinCharge statelessApi

theorem fallible_ok_roundtrip :
    ((httpClient fallibleApi).andThen (httpServerExcept fallibleApi)).apply
      (Handler.exceptAnswers fallibleServer) (7 : Nat) =
      pure (.ok ⟨7, "classified"⟩) :=
  httpClient_apply_httpServerExcept_ok fallibleApi (by api_lawful)
    (by decide) (Handler.exceptAnswers fallibleServer) (7 : Nat)
    ⟨7, "classified"⟩ rfl

/-! ## Stateful two-index API with `ApiSpec.focus`, `Endpoint.refine`, and `StateGuards` -/

/-- Protocol states for the stateful test API. -/
inductive SessionState where
  /-- Unauthenticated session. -/
  | unauth
  /-- Active session authenticated as `uid`. -/
  | active (uid : Nat)
  /-- Terminated session. -/
  | closed
  deriving DecidableEq, Repr, Inhabited, StateGuards

/-- Vault item carrying owner and item identifiers. -/
structure OwnedItem where
  /-- Owning user id. -/
  owner : Nat
  /-- Item id. -/
  itemId : Nat
  /-- Display label. -/
  label : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Active-user endpoint with `(state, params)`-dependent response refinement via
`Endpoint.refine`. -/
abbrev getOwnedEndpoint : Endpoint Nat :=
  ("vault" :> Capture "id" Nat :> Get OwnedItem).refine
    fun uid id it ↦ it.owner = uid ∧ it.itemId = id

/-- Affine focus preview into the active user id. -/
def previewActive : SessionState → Option Nat
  | .active uid => some uid
  | _ => none

/-- Affine focus update back into `SessionState`. -/
def updateActive (_ : SessionState) (uid : Nat) : SessionState :=
  .active uid

/-- Login transition from `.unauth` to `.active uid`. -/
abbrev loginEp : ApiSpec SessionState :=
  ApiSpec.when SessionState.unauthPred (.ep <|
    "login" :> Capture "uid" Nat :> Post Nat
      |>.consumeWithParams fun _ uid _ ↦ .active uid)

/-- Logout transition from `.active _` to `.closed`. -/
abbrev logoutEp : ApiSpec SessionState :=
  ApiSpec.guard SessionState.activePreview (.ep <|
    "logout" :> Post (NoContent)
      |>.consume fun _ _ ↦ .closed)

/-- Combined stateful API using `ApiSpec.focusBorrow`. -/
abbrev statefulApi : ApiSpec SessionState :=
  loginEp :<|>
  ApiSpec.focusBorrow previewActive getOwnedEndpoint :<|>
  logoutEp

/-- Definitional invariance of `ServerT` and `toTransitionSpec` under `ApiSpec.focus`. -/
example (p : SessionState → Option Nat) (u : SessionState → Nat → SessionState)
    (inner : ApiSpec Nat Nat) :
    (ApiSpec.focus p u inner).ServerT IO = inner.ServerT IO := rfl

example (p : SessionState → Option Nat) (u : SessionState → Nat → SessionState)
    (inner : ApiSpec Nat Nat) :
    (ApiSpec.focus p u inner).toTransitionSpec = inner.toTransitionSpec.focus p u := rfl

-- `(s, p)`-dependent `Endpoint.refine` round-trip verification.
example :
    let okItem : getOwnedEndpoint.Resp 7 42 := ⟨⟨7, 42, "key"⟩, ⟨rfl, rfl⟩⟩
    getOwnedEndpoint.decodeResponse 7 42 (getOwnedEndpoint.encodeResponse okItem) =
      .ok okItem :=
  (inferInstance : getOwnedEndpoint.Lawful).respCodecLawful.at 7 42 |>.decode_encode _

example :
    (getOwnedEndpoint.decodeResponse 7 42
      ⟨.ok, [], .json (HasSchema.encodeJson (OwnedItem.mk 8 42 "wrong"))⟩).isOk = false := rfl

example (r : PlainText) :
    healthEp.decodeResponseConst rfl (healthEp.encodeResponse (s := PUnit.unit) (p := PUnit.unit) r)
      = .ok r :=
  healthEp.decodeResponseConst_encodeResponse rfl PUnit.unit PUnit.unit r

theorem statefulApi_lawful : statefulApi.Lawful := by api_lawful

theorem statefulApi_wf (s : SessionState) : statefulApi.WellFormedAt s = true :=
  statefulApi.wellFormedAt_of_globallyWellFormed (by decide) s

theorem stateful_match_roundtrip (s : SessionState)
    (req : statefulApi.toTransitionSpec.Req s) :
    statefulApi.matchRequestAt s (statefulApi.encodeRequestAt s req) = .ok req :=
  statefulApi.matchRequestAt_encodeRequestAt statefulApi_lawful s (statefulApi_wf s) req

theorem stateful_resp_roundtrip (s : SessionState)
    (req : statefulApi.toTransitionSpec.Req s)
    (resp : statefulApi.toTransitionSpec.Resp s req) :
    statefulApi.decodeResponseAt s req (statefulApi.encodeResponseAt s req resp) = .ok resp :=
  statefulApi.decodeResponseAt_encodeResponseAt statefulApi_lawful s req resp

-- `routeHintIgnoringGuards` distinguishes existing routes in other states from 404/405.
example :
    statefulApi.routeHintIgnoringGuards ⟨.post, ["logout"], [], [], .empty, none⟩ = .matched := rfl

example :
    statefulApi.routeHintIgnoringGuards ⟨.get, ["logout"], [], [], .empty, none⟩ =
      .methodNotAllowed [.post] := rfl

example :
    statefulApi.routeHintIgnoringGuards ⟨.get, ["missing"], [], [], .empty, none⟩ = .notFound := rfl

/-- Compiled core `Protocol` derived from `statefulApi` using decidable `borrowSafe`. -/
def statefulProtocol : Protocol SessionState :=
  statefulApi.toProtocol .unauth

/-! ## Unified dependent verbs, `consumeOnOk?`, `focusBorrow`, `when%`, `prism%` -/

/-- Parameterized state machine testing `deriving StateGuards` with type parameters and
multi-argument constructors. -/
inductive PolyState (U : Type) where
  | idle
  | pending (user : U) (tries : Nat)
  | authed (user : U)
  | locked (user : U)
  deriving DecidableEq, Repr, Inhabited, StateGuards

abbrev prismUserPreview : PolyState Nat → Option Nat :=
  prism% | .authed u | .locked u => u

abbrev idleOrPendingPred : PolyState Nat → Bool :=
  when% | .idle | .pending _ _

example : prismUserPreview (.authed 3) = some 3 := rfl
example : idleOrPendingPred (PolyState.pending (7 : Nat) 2) = true := rfl

/-- Dependent sub-API written directly over `Nat` using unified verbs and `ApiSpec.focusBorrow`. -/
abbrev ownedItemListEp : Endpoint Nat :=
  Get (fun uid ↦ List { it : OwnedItem // it.owner = uid })

abbrev ownedItemCreateEp : Endpoint Nat :=
  Body CreateItem :>
    Post (fun uid ↦
      Created (WithHeader "x-owner" Nat (Except ItemErr { it : OwnedItem // it.owner = uid })))

abbrev ownedItemReadEp : Endpoint Nat :=
  Get (fun uid ↦ Option { it : OwnedItem // it.owner = uid })

abbrev ownedItemUpdateEp : Endpoint Nat :=
  Body CreateItem :> Put (fun uid ↦ Except ItemErr { it : OwnedItem // it.owner = uid })

abbrev ownedItemPatchEp : Endpoint Nat :=
  Body CreateItem :> Patch (fun uid ↦ Except ItemErr { it : OwnedItem // it.owner = uid })

abbrev ownedItemDeleteEp : Endpoint Nat :=
  Delete (fun uid ↦ Except ItemErr { it : OwnedItem // it.owner = uid })

abbrev itemByIdApi : ApiSpec Nat :=
  "items" :> (
    ownedItemListEp :<|>
    ownedItemCreateEp :<|>
    Capture "id" Nat :> (
      ownedItemReadEp :<|> ownedItemUpdateEp :<|> ownedItemPatchEp :<|> ownedItemDeleteEp)
  )

abbrev beginAuthEp : ApiSpec (PolyState Nat) :=
  ApiSpec.whenStay PolyState.idlePred (.ep <|
    "auth" :> "begin" :> Post (Except ItemErr Nat)
      |>.consumeOnOk? fun _ uid ↦ .pending uid 3)

abbrev completeAuthEp : ApiSpec (PolyState Nat) :=
  ApiSpec.guard PolyState.pendingPreview (.ep <|
    "auth" :> "complete" :> Post (Except ItemErr Unit)
      |>.consume fun (uid, n) resp ↦
        match resp with
        | .ok () => .authed uid
        | .error _ => if n ≤ 1 then .idle else .pending uid (n - 1))

abbrev stepUpDepEp : ApiSpec (PolyState Nat) :=
  ApiSpec.guardStay PolyState.authedPreview (.ep <|
    "auth" :> "promote" :>
      Post (S := Nat) (fun uid : Nat ↦ Except ItemErr { it : OwnedItem // it.owner = uid })
      |>.consumeOnOk? fun uid _ ↦ .locked uid)

abbrev ergonomicApi : ApiSpec (PolyState Nat) :=
  beginAuthEp :<|>
  completeAuthEp :<|>
  stepUpDepEp :<|>
  ApiSpec.focusBorrow PolyState.authedPreview itemByIdApi

-- Fully automatic `Lawful`, decidable `borrowSafe`, `WellFormedAt`, and `toProtocol`!
example : ergonomicApi.Lawful := by api_lawful
example : ergonomicApi.borrowSafe = true := by decide
example : ∀ s, ergonomicApi.WellFormedAt s = true :=
  ergonomicApi.wellFormedAt_of_globallyWellFormed (by decide)
def ergonomicProto : Protocol (PolyState Nat) :=
  ergonomicApi.toProtocol .idle

-- Instantiate `ergonomicApi.ServerT Id` and verify request matching & response encoding.
def itemByIdHandlers : (ApiSpec.focusBorrow PolyState.authedPreview itemByIdApi).ServerT Id :=
  ⟨fun uid ↦ [⟨⟨uid, 1, "a"⟩, rfl⟩],
   fun uid body ↦ ⟨uid, .ok ⟨⟨uid, 2, body.title⟩, rfl⟩⟩,
   fun uid id ↦ some ⟨⟨uid, id, "got"⟩, rfl⟩,
   fun uid id body ↦ .ok ⟨⟨uid, id, body.title⟩, rfl⟩,
   fun uid id body ↦ .ok ⟨⟨uid, id, body.title⟩, rfl⟩,
   fun uid id ↦ .ok ⟨⟨uid, id, "del"⟩, rfl⟩⟩

def ergonomicHandlers : ergonomicApi.ServerT Id :=
  (.ok 7 : beginAuthEp.ServerT Id) :<|>
  (fun (_ : Nat × Nat) ↦ (.ok () : Id (Except ItemErr Unit))) :<|>
  (fun (uid : Nat) ↦ (.ok ⟨⟨uid, 1, "key"⟩, rfl⟩ : Id _)) :<|>
  itemByIdHandlers

example :
    match ergonomicApi.matchRequestAt (.authed 7)
        ⟨.get, ["items", "42"], [], [], .empty, none⟩ with
    | .ok _ => true
    | _ => false := rfl

-- Regression tests for `deriving StateGuards`, `when%`, `prism%`.
private inductive PrivateState where
  | a
  | b (x : Nat)
  deriving StateGuards

example : PrivateState.aPred .a = true := rfl
example : PrivateState.bPreview (.b 5) = some 5 := rfl

inductive EmptyState where
  deriving StateGuards

inductive SingleState where
  | only (n : Nat)
  deriving StateGuards

example : SingleState.onlyPreview (.only 9) = some 9 := rfl

inductive DepParamState (n : Nat) (h : n > 0) where
  | ready (k : Fin n)
  deriving StateGuards

example : (DepParamState.readyPreview (n := 2) (h := by omega))
    (.ready ⟨1, by omega⟩) = some ⟨1, by omega⟩ := rfl

inductive ImplicitFieldState where
  | tagged {tag : Nat} [Inhabited Nat] (val : String)
  deriving StateGuards

example : ImplicitFieldState.taggedPreview (@ImplicitFieldState.tagged 1 _ "ok") =
    some "ok" := rfl

abbrev exhaustiveWhen : SessionState → Bool :=
  when% | .unauth | .active _ | .closed

abbrev wildcardPrism : SessionState → Option Nat :=
  prism%
  | .active u => u
  | _ => 0

def guardInOuterMatch (flag : Bool) : SessionState → Bool :=
  match flag with
  | true => when% | .unauth
  | false =>
    let _ : SessionState → Option Nat := prism% | .active u => u | .unauth => 0 | .closed => 0
    fun _ ↦ true

example : exhaustiveWhen .closed = true := rfl
example : wildcardPrism .unauth = some 0 := rfl
example : guardInOuterMatch true .unauth = true := rfl

-- `Lawful` synthesizes on wrapped `def`-bound & focused endpoints.
example : ("v1" :> getOwnedEndpoint).Lawful := inferInstance
example : (Capture "k" Nat :> getOwnedEndpoint).Lawful := inferInstance
example : (getOwnedEndpoint.withSummary "read").Lawful := inferInstance
example : (getOwnedEndpoint.consumeWithParams fun uid _ _ ↦ uid).Lawful := inferInstance

abbrev innerConsumeEp : Endpoint Nat :=
  "bump" :> Post Nat |>.consume fun uid _ ↦ uid + 1

example : (ApiSpec.focus previewActive updateActive innerConsumeEp).borrowSafe = true := by decide

-- State-aware well-formedness: the same `(GET, /status)` route can be reused across
-- disjoint states (`GloballyWellFormed = false`, yet `∀ s, WellFormedAt s = true`).
/-- Unauthenticated status API returning plain text. -/
def unauthStatusApi : ApiSpec SessionState SessionState :=
  ApiSpec.focusBorrow (fun | .unauth => some PUnit.unit | _ => none)
    (.ep ("status" :> Get PlainText))

/-- Authenticated status API returning the user id. -/
def activeStatusApi : ApiSpec SessionState SessionState :=
  ApiSpec.focusBorrow previewActive (.ep ("status" :> Get Nat))

/-- Multi-state API reusing `GET /status` across disjoint states. -/
def disjointReuseApi : ApiSpec SessionState SessionState :=
  unauthStatusApi :<|> activeStatusApi

example : disjointReuseApi.GloballyWellFormed = false := by decide

theorem disjointReuseApi_wf (s : SessionState) : disjointReuseApi.WellFormedAt s = true := by
  cases s with
  | unauth => decide
  | active _ =>
    simp [disjointReuseApi, unauthStatusApi, activeStatusApi, ApiSpec.WellFormedAt,
      ApiSpec.endpointsWF, ApiSpec.activeEndpoints, ApiSpec.endpoints, MountedEndpoint.isActive,
      MountedEndpoint.parts, MountedEndpoint.mountFocus, StateOptic.comp, previewActive,
      RequestSpec.partsWF, RequestSpec.pathPattern, RequestSpec.pathPatternWF,
      RequestSpec.captureNames]
  | closed => decide

/-! ## `.spawn` transitions, `deriving ApiGroup`, and dependent `StateGuards` -/

/-- Dependent-field inductive exercising `Sigma` generation in `deriving StateGuards`. -/
inductive DepCtorState where
  | idle
  | bounded (limit : Nat) (current : Fin limit)
  deriving StateGuards

example : DepCtorState.boundedPreview (.bounded 5 ⟨2, by omega⟩) =
    some ⟨5, ⟨2, by omega⟩⟩ := rfl
example : DepCtorState.boundedPreview .idle = none := rfl

-- `.spawn` / `.spawnOnOk` combinators and automatic `hasBorrow = false` / `Lawful`.
abbrev spawnInnerEp : Endpoint Nat SessionState :=
  "export" :> "begin" :> Post Nat |>.spawn fun uid _ ↦ .active uid

abbrev spawnEp : ApiSpec SessionState :=
  ApiSpec.guard SessionState.activePreview spawnInnerEp

abbrev spawnOnOkEp : Endpoint SessionState :=
  "token" :> "fork" :> Post (Except ItemErr Nat) |>.spawnOnOk fun s _ ↦ s

example : spawnEp.hasBorrow = false := by decide
example : spawnEp.Lawful := by api_lawful
example : spawnOnOkEp.Lawful := inferInstance
example : (ApiSpec.prefixPath ["v1", "api"] spawnEp).hasBorrow = false := by decide

-- `deriving ApiGroup`: flat, nested, `PrefixedPath`, and `FocusedBorrow`.
/-- Flat stateless route group. -/
structure HealthGroup where
  /-- Health endpoint. -/
  health : Endpoint := healthEp
  /-- Item list endpoint. -/
  list : Endpoint := listItemsEp
  deriving ApiGroup

/-- Nested stateless route group demonstrating named client & server projection. -/
structure NestedStatelessGroup where
  /-- Prefix-mounted health/list sub-group. -/
  v1 : PrefixedPath HealthGroup := ⟨["v1"], {}⟩
  /-- Item delete endpoint. -/
  delete : Endpoint := deleteItemEp
  deriving ApiGroup

abbrev nestedRoutes : NestedStatelessGroup := {}

def nestedSrv : ApiGroup.Server Id nestedRoutes :=
  { v1 := { health := (⟨"ok"⟩ : PlainText), list := fun _ _ ↦ [⟨1, "a"⟩] }
    delete := fun _ ↦ () }

def nestedClient : ApiGroup.Client Id ClientError nestedRoutes :=
  ApiGroup.toClient nestedRoutes
    ((httpClient (HasApiSpec.toApiSpec nestedRoutes)).apply
      ((httpServer (HasApiSpec.toApiSpec nestedRoutes)).apply
        (ApiGroup.toPFunctorHandler nestedSrv)))

/-- Stateful inner route group focused under `activePreview` with flat projection. -/
structure ActiveItemGroup where
  /-- List owned items. -/
  list : Endpoint Nat := ownedItemListEp
  /-- Read one owned item. -/
  read : Endpoint Nat := Capture "id" Nat :> ownedItemReadEp
  deriving ApiGroup

/-- Outer stateful route group mixing plain API specs and `FocusedBorrow`. -/
structure OuterStatefulGroup where
  /-- Start auth flow. -/
  spawn : ApiSpec SessionState := spawnEp
  /-- Active-only item routes. -/
  items : FocusedBorrow Nat SessionState ActiveItemGroup := ⟨previewActive, {}⟩
  deriving ApiGroup

def outerRoutes : OuterStatefulGroup := {}

def outerSrv : ApiGroup.Server Id outerRoutes :=
  { spawn := fun _uid ↦ (99 : Nat)
    items := { list := fun uid ↦ [⟨⟨uid, 1, "x"⟩, rfl⟩]
               read := fun _ _ ↦ none } }

example : (HasApiSpec.toApiSpec outerRoutes).borrowSafe = true := by decide

example : (HasApiSpec.toApiSpec outerRoutes).Lawful := by
  dsimp only [outerRoutes]
  api_lawful

/-! ## Parameterized `deriving ApiGroup` and `toHttpServerExcept` -/

/-- Generic CRUD route group parameterized by item type and schema instances. -/
structure CrudRoutes (Entity : Type) [HasSchema Entity] [LawfulHasSchema Entity] where
  /-- List all entities. -/
  list : Endpoint := "all" :> Get (List Entity)
  /-- Fetch one entity by numeric id. -/
  get : Endpoint := Capture "id" Nat :> Get (Option Entity)
  deriving ApiGroup

abbrev itemCrudRoutes : CrudRoutes Item := {}

example : (HasApiSpec.toApiSpec itemCrudRoutes).Lawful := by
  dsimp only [itemCrudRoutes]
  api_lawful

def itemCrudExceptSrv : ApiGroup.ServerExcept Id itemCrudRoutes :=
  { list := pure [⟨1, "one"⟩]
    get := fun id ↦
      if id == 1 then pure (some ⟨1, "one"⟩)
      else throw (HttpError.forbidden "denied") }

def itemCrudHttp : Handler Id (HttpWire HttpBody) :=
  ApiGroup.toHttpServerExcept itemCrudExceptSrv

-- Regression test: multi-field `ApiGroup` with fields named `g`, `F`, and nested group.
structure ShadowFieldGroup where
  g : Endpoint := healthEp
  F : Endpoint := deleteItemEp
  sub : HealthGroup := {}
  deriving ApiGroup

example : (HasApiSpec.toApiSpec ({} : ShadowFieldGroup)).Lawful := by
  api_lawful

-- Regression test: `ApiGroup.toHttpServer` works for `Type → Type 1` monads.
private abbrev M1 (α : Type) : Type 1 := ULift.{1} α

private instance : Monad M1 where
  pure a := ⟨a⟩
  bind x f := f x.down

private def itemCrudSrv1 : ApiGroup.Server M1 itemCrudRoutes :=
  { list := ⟨[]⟩
    get := fun _ ↦ ⟨none⟩ }

-- Empty `Type 1` and 1-field `deriving ApiGroup` (both `Endpoint` and wrapped nested group).
structure EmptyGroup : Type 1 where
  deriving ApiGroup

structure OneFieldGroup where
  only : Endpoint := healthEp
  deriving ApiGroup

structure OneNestedGroup where
  inner : PrefixedPath OneFieldGroup := ⟨["v1"], {}⟩
  deriving ApiGroup

-- Dependent `StateGuards` when inductive parameter is named `a0`.
inductive DepWithParam (a0 : Type) (s : Nat) where
  | c (n : Nat) (i : Fin n) (x : a0) (y : Fin s)
  deriving StateGuards

example : (DepWithParam.cPreview (a0 := String) (s := 3))
    (.c 2 ⟨1, by omega⟩ "hi" ⟨0, by omega⟩) =
    some ⟨2, ⟨⟨1, by omega⟩, ⟨"hi", ⟨0, by omega⟩⟩⟩⟩ := rfl

example : (ApiGroup.toServer outerSrv) ⟨.active 7, .inl ⟨⟨(7 : Nat), rfl⟩, ()⟩⟩ = (99 : Nat) := rfl

private def statelessSpec : Spec :=
  describe "Stateless client and HTTP error codes" do
    it "round-trips curried client calls through the wire layer" do
      expect (isOkEq statelessClient.left ⟨"ok"⟩)
      expect (isOkEq (statelessClient.right.left (some 1) false) [⟨1, "alpha"⟩])
      expect (isOkEq (statelessClient.right.left (some 0) true) [])
      expect (isOkEq (statelessClient.right.right.left 1 (some "t-1")) ⟨1, .ok ⟨1, "alpha"⟩⟩)
      expect (isOkEq (statelessClient.right.right.left 99 none) ⟨99, .error .notFound⟩)
      expect (isOkEq (statelessClient.right.right.right.left "secret" ⟨"beta"⟩) (.ok ⟨42, "beta"⟩))
      expect (isOkEq (statelessClient.right.right.right.left "wrong" ⟨"beta"⟩) (.error .conflict))
      expect (isOkEq (statelessClient.right.right.right.right 1) ())
    it "returns 404, 405 with Allow, and 400 status codes" do
      shouldBe (statelessHttpHandler ⟨.get, ["unknown"], [], [], .empty, none⟩).status .notFound
      let r405a := statelessHttpHandler ⟨.delete, ["health"], [], [], .empty, none⟩
      expect (r405a.status == .methodNotAllowed && lookupHeader r405a.headers "allow" == some "GET")
      shouldBe (statelessHttpHandler ⟨.get, ["items", "not-a-nat"], [], [], .empty, none⟩).status
        .badRequest
      shouldBe (statelessHttpHandler
        ⟨.post, ["items"], [], [], .json (HasSchema.encodeJson (CreateItem.mk "x")), none⟩).status
        .badRequest
      let r405b := statelessHttpHandler ⟨.delete, ["items"], [], [], .empty, none⟩
      expect (r405b.status == .methodNotAllowed &&
        lookupHeader r405b.headers "allow" == some "GET, POST")

private def versionedAndGroupsSpec : Spec :=
  describe "Versioned routes, adapters, fallible servers, and ApiGroup" do
    it "handles RawBody, required Query, httpAdapter, and httpServerExcept" do
      shouldBe (versionedHttp ⟨.get, ["api", "v1", "health"], [], [], .empty, none⟩).status .ok
      let rUp := versionedHttp
        ⟨.post, ["api", "v1", "upload"], [("name", some "doc.bin")], [],
          .raw "application/octet-stream" ByteArray.empty, none⟩
      expect (rUp.status == .ok &&
        rUp.body == .raw "text/plain; charset=utf-8" "doc.bin".toUTF8)
      shouldBe (versionedHttp
        ⟨.post, ["api", "v1", "upload"], [("name", some "doc.bin")], [],
          .raw "text/plain" ByteArray.empty, none⟩).status .badRequest
      shouldBe (versionedHttp
        ⟨.post, ["api", "v1", "upload"], [], [],
          .raw "application/octet-stream" ByteArray.empty, none⟩).status .badRequest
      expect (isOkEq (α := PlainText) (((httpAdapter statelessApi).link
        (Handler.Stateful.lift statelessHandlers.toPFunctorHandler)
        (.inl PUnit.unit)).run (PUnit.unit, PUnit.unit)).1 ⟨"ok"⟩)
      shouldBe (fallibleHttp ⟨.get, ["secret", "7"], [], [], .empty, none⟩).status .ok
      shouldBe (fallibleHttp ⟨.get, ["secret", "8"], [], [], .empty, none⟩).status .forbidden
    it "dispatches nested, CRUD, and universe-lifted ApiGroup servers" do
      expect (isOkEq nestedClient.v1.health ⟨"ok"⟩)
      expect (isOkEq (nestedClient.delete 3) ())
      shouldBe (itemCrudHttp ⟨.get, ["all"], [], [], .empty, none⟩).status .ok
      shouldBe (itemCrudHttp ⟨.get, ["1"], [], [], .empty, none⟩).status .ok
      shouldBe (itemCrudHttp ⟨.get, ["2"], [], [], .empty, none⟩).status .forbidden
      shouldBe ((ApiGroup.toHttpServer itemCrudSrv1)
        ⟨.get, ["all"], [], [], .empty, none⟩).down.status .ok

/-- State type with no `Inhabited` instance exercising `[Inhabited S]`-free dependent verbs. -/
private inductive NonInhabAuth : Type where
  | mk (uid : Nat) (hPos : 0 < uid)

private abbrev nonInhabOwnedEp : Endpoint NonInhabAuth :=
  "owned" :> Capture "id" Nat :>
    Get (fun (s : NonInhabAuth) ↦ match s with
      | .mk uid _ => Created (Except ItemErr { it : OwnedItem // it.owner = uid }))

private abbrev statelessRefinedEp : Endpoint :=
  ("items" :> Capture "id" Nat :> Get OwnedItem).refine fun id it ↦ it.itemId = id

private abbrev fallibleRefinedEp : Endpoint Nat :=
  ("orgs" :> Capture "org" String :> Capture "id" Nat :> Get (Except ItemErr OwnedItem)).refine
    fun uid _ id it ↦ it.owner = uid ∧ it.itemId = id

private def ergonomicsAlgebraSpec : Spec :=
  describe "Dependent responses, curried refine, PlainText, and ApiM" do
    it "supports non-Inhabited dependent responses, curried refine, PlainText, and ApiM" do
      let s0 : NonInhabAuth := .mk 7 (by decide)
      let okVal : nonInhabOwnedEp.Resp s0 3 := .ok ⟨⟨7, 3, "k"⟩, rfl⟩
      expect ((nonInhabOwnedEp.decodeResponse s0 3 (nonInhabOwnedEp.encodeResponse okVal)).isOk)
      let r1 : statelessRefinedEp.Resp PUnit.unit 9 := ⟨⟨1, 9, "x"⟩, rfl⟩
      expect ((statelessRefinedEp.decodeResponse PUnit.unit 9
        (statelessRefinedEp.encodeResponse r1)).isOk)
      let r2 : fallibleRefinedEp.Resp 7 ("acme", 42) := .ok ⟨⟨7, 42, "v"⟩, ⟨rfl, rfl⟩⟩
      expect ((fallibleRefinedEp.decodeResponse 7 ("acme", 42)
        (fallibleRefinedEp.encodeResponse r2)).isOk)
      let rErr : fallibleRefinedEp.Resp 7 ("acme", 42) := .error .notFound
      expect ((fallibleRefinedEp.decodeResponse 7 ("acme", 42)
        (fallibleRefinedEp.encodeResponse rErr)).isOk)
      shouldBe (toString ("ok" : PlainText)) "ok"
      let mRes : Except String Nat := Id.run <| ApiM.run do
        let x ← (some 4 : Option Nat).orThrow "missing"
        ensure (x > 2) "small"
        return x
      shouldBe mRes (.ok 4)
      shouldBe (Id.run <| Except.condM (m := Id) false () "nope") (.error "nope")
      let metaApi : ApiSpec PUnit PUnit :=
        ("a" :> (Get String).withTag "heavy").rateCost 5
        :<|> ("b" :> (Get String).withTags ["heavy"])
        :<|> ("c" :> (Get String).noRateLimit)
      let mm := metaApi.metaRateMatcher (tagCosts := [("heavy", some 3)]) (defaultCost := some 1)
      let mkReq (p : String) : HttpRequest HttpBody := ⟨.get, [p], [], [], .empty, none⟩
      shouldBe (mm.lookup (mkReq "a")) (some (some 5))
      shouldBe (mm.lookup (mkReq "b")) (some (some 3))
      shouldBe (mm.lookup (mkReq "c")) (some none)

/-- `LSpec` suite for `PolyFunServer.ApiTest.Basic`. -/
def spec : Spec :=
  describe "Basic" do
    statelessSpec
    versionedAndGroupsSpec
    ergonomicsAlgebraSpec

end PolyFunServer.ApiTest.Basic
