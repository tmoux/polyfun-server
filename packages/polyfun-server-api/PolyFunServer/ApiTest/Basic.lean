import PolyFunServer.Api

/-!
# Tests for `PolyFunServer.Api`

Exercises the typed HTTP API specification DSL, request/response codecs,
stateless and stateful routing, `httpServer` / `httpServerExcept` / `httpClient`,
curried client generation, `ApiSpec.focus`, and kernel-verified soundness theorems.
-/

namespace PolyFunServer.ApiTest.Basic

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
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

/-- error: failed to synthesize
  HttpResponseCodec Std.Http.Status.ok (Except MissingStatusErr String) -/
#guard_msgs (substring := true) in
#synth HttpResponseCodec .ok (Except MissingStatusErr String)

/-! ## Stateless API specification -/

/-- `GET /health` returning plain text. -/
abbrev healthEp : Endpoint :=
  "health" :> Get PlainText

/-- `GET /items?limit=<Nat>&verbose` returning JSON list. -/
abbrev listItemsEp : Endpoint :=
  "items" :> QueryParam "limit" Nat :> QueryFlag "verbose" :> Get (List Item)

/-- `GET /items/:id` with optional header, typed response header, and fallible body. -/
abbrev getItemEp : Endpoint :=
  "items" :> Capture "id" Nat :> Header "x-trace" String :>
    Get (WithHeader "x-item-id" Nat (Except ItemErr Item))

/-- `POST /items` with required API key header and JSON body returning `201 Created`. -/
abbrev createItemEp : Endpoint :=
  "items" :> HeaderReq "x-api-key" String :> ReqBody CreateItem :>
    PostCreated (Except ItemErr Item)

/-- `DELETE /items/:id` returning `204 No Content`. -/
abbrev deleteItemEp : Endpoint :=
  "items" :> Capture "id" Nat :> DeleteNoContent

/-- Combined stateless test API. -/
abbrev statelessApi : ApiSpec :=
  healthEp :<|> listItemsEp :<|> getItemEp :<|> createItemEp :<|> deleteItemEp

theorem statelessApi_lawful : statelessApi.Lawful := inferInstance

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

/-- Stateless HTTP wire handler compiled via `httpServer`. -/
def statelessHttpHandler : Handler Id (HttpWire HttpBody) :=
  (httpServer statelessApi).apply statelessHandlers.toPFunctorHandler

/-- Curried client generated from `statelessApi` and wired directly to `statelessHttpHandler`. -/
def statelessClient : statelessApi.ClientT Id ClientError :=
  statelessApi.toClient ((httpClient statelessApi).apply statelessHttpHandler)

-- Verify curried client calls round-trip through the full HTTP wire layer.
example : statelessClient.left = .ok ⟨"ok"⟩ := rfl
example : statelessClient.right.left (some 1) false = .ok [⟨1, "alpha"⟩] := by
  have h := httpClient_apply_httpServer statelessApi statelessApi_lawful statelessApi_wf
    statelessHandlers.toPFunctorHandler (.inr (.inl ⟨⟨PUnit.unit, rfl⟩, (some 1, false)⟩))
  rw [Middleware.apply_andThen] at h
  exact h

example : statelessClient.right.left (some 0) true = .ok [] := by
  have h := httpClient_apply_httpServer statelessApi statelessApi_lawful statelessApi_wf
    statelessHandlers.toPFunctorHandler (.inr (.inl ⟨⟨PUnit.unit, rfl⟩, (some 0, true)⟩))
  rw [Middleware.apply_andThen] at h
  exact h
example : statelessClient.right.right.left 1 (some "t-1") = .ok ⟨1, .ok ⟨1, "alpha"⟩⟩ := rfl
example : statelessClient.right.right.left 99 none = .ok ⟨99, .error .notFound⟩ := rfl
example :
    statelessClient.right.right.right.left "secret" ⟨"beta"⟩ = .ok (.ok ⟨42, "beta"⟩) := rfl
example :
    statelessClient.right.right.right.left "wrong" ⟨"beta"⟩ = .ok (.error .conflict) := rfl
example : statelessClient.right.right.right.right 1 = .ok () := rfl

-- Verify error status codes for 404, 405 (with Allow header), and 400.
example :
    (statelessHttpHandler ⟨.get, ["unknown"], [], [], .empty, none⟩).status = .notFound := rfl

example :
    let resp := statelessHttpHandler ⟨.delete, ["health"], [], [], .empty, none⟩
    resp.status = .methodNotAllowed ∧ lookupHeader resp.headers "allow" = some "GET" :=
  ⟨rfl, rfl⟩

example :
    (statelessHttpHandler ⟨.get, ["items", "not-a-nat"], [], [], .empty, none⟩).status =
      .badRequest := rfl

example :
    (statelessHttpHandler
      ⟨.post, ["items"], [], [], .json (HasSchema.encodeJson (CreateItem.mk "x")), none⟩).status =
      .badRequest := rfl

-- Multi-method 405: `DELETE /items` matches both `GET /items` and `POST /items`.
example :
    let resp := statelessHttpHandler ⟨.delete, ["items"], [], [], .empty, none⟩
    resp.status = .methodNotAllowed ∧ lookupHeader resp.headers "allow" = some "GET, POST" :=
  ⟨rfl, rfl⟩

-- Codec edge cases: wrong content-type on `PlainText`, wrong status code on `Except E α`.
example :
    (HttpResponseCodec.decodeResp (status := .ok) (resp := PlainText)
      ⟨.ok, [], .raw "application/octet-stream" ByteArray.empty⟩).isOk = false := rfl

example :
    (HttpResponseCodec.decodeResp (status := .ok) (resp := Except ItemErr Item)
      ⟨.conflict, [], .json (HasSchema.encodeJson ItemErr.notFound)⟩).isOk = false := rfl

-- Additional route parts (`RawBody`, `QueryParamReq`), `ApiSpec.prefixPath`, and `:<|>`.
/-- Raw binary upload with required query parameter. -/
abbrev uploadEp : Endpoint PUnit PUnit :=
  "upload" :> QueryParamReq "name" String :> RawBody "application/octet-stream" :> Post PlainText

/-- Versioned raw upload API using `ApiSpec.prefixPath`. -/
abbrev versionedApi : ApiSpec PUnit PUnit :=
  ApiSpec.prefixPath ["api", "v1"] (healthEp :<|> uploadEp)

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

example :
    (versionedHttp ⟨.get, ["api", "v1", "health"], [], [], .empty, none⟩).status = .ok := rfl

example :
    let resp := versionedHttp
      ⟨.post, ["api", "v1", "upload"], [("name", some "doc.bin")], [],
        .raw "application/octet-stream" ByteArray.empty, none⟩
    resp.status = .ok ∧
      resp.body = .raw "text/plain; charset=utf-8" "doc.bin".toUTF8 :=
  ⟨rfl, rfl⟩

-- Wrong media type on `RawBody` yields `400 Bad Request`.
example :
    (versionedHttp
      ⟨.post, ["api", "v1", "upload"], [("name", some "doc.bin")], [],
        .raw "text/plain" ByteArray.empty, none⟩).status = .badRequest := rfl

-- Missing required query parameter yields `400 Bad Request`.
example :
    (versionedHttp
      ⟨.post, ["api", "v1", "upload"], [], [],
        .raw "application/octet-stream" ByteArray.empty, none⟩).status = .badRequest := rfl

-- `ServerT.hoist` naturality and `httpAdapter` composition.
theorem versioned_hoist_comm (req : versionedApi.toTransitionSpec.toIPFunctor.sigmaPFunctor.A) :
    (versionedHandlers.hoist (fun (x : Id _) ↦ Option.some x)).toServer req =
      Option.some (versionedHandlers.toServer req) :=
  ApiSpec.ServerT.toServer_hoist (fun (x : Id _) ↦ Option.some x) versionedHandlers req

example :
    (((httpAdapter statelessApi).link
      (Handler.Stateful.lift statelessHandlers.toPFunctorHandler)
      (.inl ⟨⟨PUnit.unit, rfl⟩, PUnit.unit⟩)).run (PUnit.unit, PUnit.unit)).1 =
      .ok ⟨"ok"⟩ := rfl

-- Verify `httpServerExcept` short-circuiting from `ExceptT HttpError Id`.
/-- Single-endpoint API for testing `ExceptT HttpError` short-circuiting. -/
abbrev fallibleEp : Endpoint PUnit PUnit :=
  "secret" :> Capture "id" Nat :> Get Item

/-- Single-endpoint `ApiSpec` wrapping `fallibleEp`. -/
abbrev fallibleApi : ApiSpec PUnit PUnit :=
  .endpoint fallibleEp

/-- Server handler in `ExceptT HttpError Id`. -/
def fallibleServer : Handler (ExceptT HttpError Id) fallibleApi.toPFunctor :=
  ApiSpec.ServerT.toPFunctorHandler (api := fallibleApi) fun (id : Nat) ↦
    if id == 7 then pure ⟨7, "classified"⟩
    else throw (HttpError.forbidden "access denied")

/-- HTTP handler wired via `httpServerExcept`. -/
def fallibleHttp : Handler Id (HttpWire HttpBody) :=
  (httpServerExcept fallibleApi).apply (Handler.exceptAnswers fallibleServer)

example :
    (fallibleHttp ⟨.get, ["secret", "7"], [], [], .empty, none⟩).status = .ok := rfl

example :
    (fallibleHttp ⟨.get, ["secret", "8"], [], [], .empty, none⟩).status = .forbidden := rfl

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
      (Handler.exceptAnswers fallibleServer) ⟨⟨PUnit.unit, rfl⟩, (7 : Nat)⟩ =
      pure (.ok ⟨7, "classified"⟩) :=
  httpClient_apply_httpServerExcept_ok fallibleApi inferInstance
    (by decide) (Handler.exceptAnswers fallibleServer) ⟨⟨PUnit.unit, rfl⟩, (7 : Nat)⟩
    ⟨7, "classified"⟩ rfl

/-! ## Stateful two-index API with `ApiSpec.focus`, `deriving StateGuards`, and `WireRep` -/

/-- Protocol states for the stateful test API. -/
inductive SessionState where
  /-- Unauthenticated session. -/
  | unauth
  /-- Active session authenticated as `uid`. -/
  | active (uid : Nat)
  /-- Terminated session. -/
  | closed
  deriving DecidableEq, Repr, StateGuards

/-- Vault item carrying owner and item identifiers. -/
structure OwnedItem where
  /-- Owning user id. -/
  owner : Nat
  /-- Item id. -/
  itemId : Nat
  /-- Display label. -/
  label : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Active-user endpoint with dependent response refinement `owner = uid ∧ itemId = id`. -/
def getOwnedEndpoint : Endpoint Nat where
  guard := StateGuard.id Nat
  parts := [.lit "vault", Capture "id" Nat]
  method := .get
  status := .ok
  RawResp := OwnedItem
  respCodec := inferInstance
  Resp uid id := { it : OwnedItem // it.owner = uid ∧ it.itemId = id }
  encodeResp r := r.val
  decodeResp raw :=
    if h : raw.owner = _ ∧ raw.itemId = _ then .ok ⟨raw, h⟩
    else .error (.parseError "OwnedItem refinement" "owner/itemId mismatch")
  usage _ _ := .borrow
  next s _ _ _ _ := s

/-- Affine focus preview into the active user id. -/
def previewActive : SessionState → Option Nat
  | .active uid => some uid
  | _ => none

/-- Affine focus update back into `SessionState`. -/
def updateActive (_ : SessionState) (uid : Nat) : SessionState :=
  .active uid

/-- Login transition from `.unauth` to `.active uid`. -/
abbrev loginEp : Endpoint SessionState :=
  "login" :> Capture "uid" Nat :> Post Nat SessionState.unauthGuard
    |>.consumeWithParams fun _ uid _ ↦ .active uid

/-- Logout transition from `.active _` to `.closed`. -/
abbrev logoutEp : Endpoint SessionState :=
  "logout" :> PostNoContent Unit SessionState.activeGuard
    |>.consume fun _ _ ↦ .closed

/-- Combined stateful API using `ApiSpec.focus`. -/
abbrev statefulApi : ApiSpec SessionState :=
  loginEp :<|>
  (ApiSpec.endpoint getOwnedEndpoint).focus previewActive updateActive :<|>
  logoutEp

instance getOwnedEndpoint_lawful : getOwnedEndpoint.Lawful where
  partsLawful := by dsimp only [getOwnedEndpoint]; infer_instance
  respCodecLawful := (inferInstance : LawfulHttpResponseCodec .ok OwnedItem)
  refine_roundtrip _ _ r := by
    dsimp only [getOwnedEndpoint]
    rw [dite_eq_left r.property]
    exact congrArg Except.ok (Subtype.eta r _)

theorem statefulApi_lawful : statefulApi.Lawful := inferInstance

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

-- `ApiSpec.toProtocol` via `BorrowStays` composition lemmas.
theorem statefulApi_borrowStays : statefulApi.BorrowStays :=
  @ApiSpec.BorrowStays.instAlt _ _ _ inferInstance
    (@ApiSpec.BorrowStays.instAlt _ _ _
      (ApiSpec.BorrowStays.focus previewActive updateActive
        (fun ps s hp ↦ by cases ps <;> simp_all [previewActive, updateActive])
        (@ApiSpec.BorrowStays.instEndpoint _ getOwnedEndpoint ⟨fun _ _ _ _ _ _ ↦ rfl⟩))
      inferInstance)

/-- Compiled core `Protocol` derived from `statefulApi`. -/
def statefulProtocol : Protocol SessionState :=
  statefulApi.toProtocol .unauth statefulApi_borrowStays

/-! ## Ergonomic dependent verbs (`GetDep`, `PostCreatedDep`, `consumeOnOk`, `guardBorrow`,
`prefixPart`, `when%`, `prism%`, `StateGuard.or`) -/

/-- Parameterized state machine testing `deriving StateGuards` with type parameters and
multi-argument constructors. -/
inductive PolyState (U : Type) where
  | idle
  | pending (user : U) (tries : Nat)
  | authed (user : U)
  | locked (user : U)
  deriving DecidableEq, Repr, StateGuards

abbrev anyUserGuard : StateGuard (PolyState Nat) :=
  PolyState.authedGuard.or PolyState.lockedGuard

abbrev prismUserGuard : StateGuard (PolyState Nat) :=
  prism% | .authed u | .locked u => u

abbrev idleOrPendingGuard : StateGuard (PolyState Nat) :=
  when% | .idle | .pending _ _

example : anyUserGuard.check (.locked 7) = some 7 := rfl
example : prismUserGuard.check (.authed 3) = some 3 := rfl
example : idleOrPendingGuard.check (PolyState.pending (7 : Nat) 2) = some PUnit.unit := rfl
example : (StateGuard.eq SessionState.unauth).check .unauth = some PUnit.unit := rfl

/-- Dependent sub-API using `GetDep`, `PostCreatedDep`, `PutDep`, `PatchDep`, `DeleteDep`,
`WithHeader` + `Option` + `List` `WireRep`, `Capture :> (...)` (`prefixPart`), `consumeOnOk`,
and `ApiSpec.guardBorrow`, with fully automatic `Lawful` and `BorrowStays`. -/
abbrev ownedItemListEp : Endpoint Nat :=
  GetDep (StateGuard.id Nat) (fun uid ↦ List { it : OwnedItem // it.owner = uid })

abbrev ownedItemCreateEp : Endpoint Nat :=
  ReqBody CreateItem :>
    PostCreatedDep (StateGuard.id Nat)
      (fun uid ↦ WithHeader "x-owner" Nat (Except ItemErr { it : OwnedItem // it.owner = uid }))

abbrev ownedItemReadEp : Endpoint Nat :=
  GetDep (StateGuard.id Nat) (fun uid ↦ Option { it : OwnedItem // it.owner = uid })

abbrev ownedItemUpdateEp : Endpoint Nat :=
  ReqBody CreateItem :>
    PutDep (StateGuard.id Nat) (fun uid ↦ Except ItemErr { it : OwnedItem // it.owner = uid })

abbrev ownedItemPatchEp : Endpoint Nat :=
  ReqBody CreateItem :>
    PatchDep (StateGuard.id Nat) (fun uid ↦ Except ItemErr { it : OwnedItem // it.owner = uid })

abbrev ownedItemDeleteEp : Endpoint Nat :=
  DeleteDep (StateGuard.id Nat) (fun uid ↦ Except ItemErr { it : OwnedItem // it.owner = uid })

abbrev itemByIdApi : ApiSpec Nat :=
  "items" :> (
    ownedItemListEp :<|>
    ownedItemCreateEp :<|>
    Capture "id" Nat :> (
      ownedItemReadEp :<|> ownedItemUpdateEp :<|> ownedItemPatchEp :<|> ownedItemDeleteEp)
  )

abbrev beginAuthEp : Endpoint (PolyState Nat) :=
  "auth" :> "begin" :> Post (Except ItemErr Nat) PolyState.idleGuard
    |>.consumeOnOk fun _ uid ↦ .pending uid 3

abbrev completeAuthEp : Endpoint (PolyState Nat) :=
  "auth" :> "complete" :> Post (Except ItemErr Unit) PolyState.pendingGuard
    |>.consume fun (uid, n) resp ↦
      match resp with
      | .ok () => .authed uid
      | .error _ => if n ≤ 1 then .idle else .pending uid (n - 1)

abbrev stepUpDepEp : Endpoint (PolyState Nat) :=
  "auth" :> "promote" :>
    PostDep PolyState.authedGuard (fun uid ↦ Except ItemErr { it : OwnedItem // it.owner = uid })
    |>.consumeOnOk fun uid _ ↦ .locked uid

abbrev ergonomicApi : ApiSpec (PolyState Nat) :=
  beginAuthEp :<|>
  completeAuthEp :<|>
  stepUpDepEp :<|>
  ApiSpec.guardBorrow PolyState.authedGuard itemByIdApi

-- Fully automatic `Lawful`, `BorrowStays`, `WellFormedAt`, and `toProtocol`!
example : ergonomicApi.Lawful := by api_lawful
example : ergonomicApi.BorrowStays := by api_borrow_stays
example : ∀ s, ergonomicApi.WellFormedAt s = true :=
  ergonomicApi.wellFormedAt_of_globallyWellFormed (by decide)
def ergonomicProto : Protocol (PolyState Nat) :=
  ergonomicApi.toProtocol .idle

-- Instantiate `ergonomicApi.ServerT Id` and verify request matching & response encoding.
def itemByIdHandlers : (ApiSpec.guardBorrow PolyState.authedGuard itemByIdApi).ServerT Id :=
  ⟨fun uid ↦ [⟨⟨uid, 1, "a"⟩, rfl⟩],
   fun uid body ↦ ⟨uid, .ok ⟨⟨uid, 2, body.title⟩, rfl⟩⟩,
   fun uid id ↦ some ⟨⟨uid, id, "got"⟩, rfl⟩,
   fun uid id body ↦ .ok ⟨⟨uid, id, body.title⟩, rfl⟩,
   fun uid id body ↦ .ok ⟨⟨uid, id, body.title⟩, rfl⟩,
   fun uid id ↦ .ok ⟨⟨uid, id, "del"⟩, rfl⟩⟩

def ergonomicHandlers : ergonomicApi.ServerT Id :=
  (.ok 7 : beginAuthEp.HandlerT Id) :<|>
  (fun (_ : Nat × Nat) ↦ (.ok () : Id (Except ItemErr Unit))) :<|>
  (fun (uid : Nat) ↦ (.ok ⟨⟨uid, 1, "key"⟩, rfl⟩ : Id _)) :<|>
  itemByIdHandlers

example :
    match ergonomicApi.matchRequestAt (.authed 7)
        ⟨.get, ["items", "42"], [], [], .empty, none⟩ with
    | .ok _ => true
    | _ => false := rfl

-- Regression tests for `deriving StateGuards`, `when%`, `prism%`, `StateGuard.or`,
-- and `Lawful`/`BorrowStays` synthesis on `def`-bound and `focus`-ed endpoints.

private inductive PrivateState where
  | a
  | b (x : Nat)
  deriving StateGuards

example : PrivateState.aGuard.check .a = some PUnit.unit := rfl
example : PrivateState.bGuard.check (.b 5) = some 5 := rfl

inductive EmptyState where
  deriving StateGuards

inductive SingleState where
  | only (n : Nat)
  deriving StateGuards

example : SingleState.onlyGuard.check (.only 9) = some 9 := rfl

inductive DepParamState (n : Nat) (h : n > 0) where
  | ready (k : Fin n)
  deriving StateGuards

example : (DepParamState.readyGuard (n := 2) (h := by omega)).check
    (.ready ⟨1, by omega⟩) = some ⟨1, by omega⟩ := rfl

inductive ImplicitFieldState where
  | tagged {tag : Nat} [Inhabited Nat] (val : String)
  deriving StateGuards

example : ImplicitFieldState.taggedGuard.check (@ImplicitFieldState.tagged 1 _ "ok") =
    some "ok" := rfl

-- `when%` and `prism%`: exhaustive, wildcard, multi-arm, and nested inside outer `match`.
abbrev exhaustiveWhen : StateGuard SessionState :=
  when% | .unauth | .active _ | .closed

abbrev wildcardPrism : StateGuard SessionState :=
  prism%
  | .active u => u
  | _ => 0

def guardInOuterMatch (flag : Bool) : StateGuard SessionState :=
  match flag with
  | true => when% | .unauth
  | false =>
    let _ : StateGuard SessionState := prism% | .active u => u | .unauth => 0 | .closed => 0
    StateGuard.any _

example : exhaustiveWhen.check .closed = some PUnit.unit := rfl
example : wildcardPrism.check .unauth = some 0 := rfl
example : (guardInOuterMatch true).check .unauth = some PUnit.unit := rfl

-- `StateGuard.or` combining `.pred` and `.prism PUnit` preserves `.pred` (no extra `PUnit` arg).
inductive MixState where
  | a
  | b (u : PUnit)
  deriving StateGuards

abbrev mixPredOrPrism : StateGuard MixState :=
  MixState.aGuard.or MixState.bGuard

example : ("x" :> Get Nat mixPredOrPrism).HandlerT Id = Id Nat := rfl

-- `Lawful` and `BorrowStays` synthesize on wrapped `def`-bound & `focus`-ed endpoints,
-- including focusing `.consume` sub-APIs with a non-constant `update`.
instance getOwnedEndpoint_borrowStays : getOwnedEndpoint.BorrowStays where
  stay _ _ _ _ _ _ := rfl

example : ("v1" :> getOwnedEndpoint).Lawful := inferInstance
example : ("v1" :> getOwnedEndpoint).BorrowStays := inferInstance
example : (Capture "k" Nat :> getOwnedEndpoint).Lawful := inferInstance
example : (Capture "k" Nat :> getOwnedEndpoint).BorrowStays := inferInstance
example : (getOwnedEndpoint.withSummary "read").Lawful := inferInstance
example : (getOwnedEndpoint.withSummary "read").BorrowStays := inferInstance
example : (getOwnedEndpoint.consumeWithParams fun uid _ _ ↦ uid).Lawful := inferInstance
example : ("v1" :> getOwnedEndpoint.focus previewActive updateActive).Lawful := inferInstance

abbrev innerConsumeEp : Endpoint Nat :=
  "bump" :> Post Nat (StateGuard.id Nat) |>.consume fun uid _ ↦ uid + 1

example : (innerConsumeEp.focus previewActive updateActive).BorrowStays := inferInstance
example : ((ApiSpec.endpoint innerConsumeEp).focus previewActive updateActive).BorrowStays :=
  inferInstance

-- State-aware well-formedness: the same `(GET, /status)` route can be reused across
-- disjoint states (`GloballyWellFormed = false`, yet `∀ s, WellFormedAt s = true`).
/-- Unauthenticated status endpoint returning plain text. -/
def unauthStatusEp : Endpoint SessionState SessionState :=
  "status" :> Get PlainText (guard := StateGuard.when (· == .unauth))

/-- Authenticated status endpoint returning the user id. -/
def activeStatusEp : Endpoint SessionState SessionState :=
  "status" :> Get Nat (guard := StateGuard.ofPrism previewActive)

/-- Multi-state API reusing `GET /status` across disjoint states. -/
def disjointReuseApi : ApiSpec SessionState SessionState :=
  unauthStatusEp :<|> activeStatusEp

example : disjointReuseApi.GloballyWellFormed = false := by decide

theorem disjointReuseApi_wf (s : SessionState) : disjointReuseApi.WellFormedAt s = true := by
  cases s with
  | unauth => decide
  | active _ =>
    change disjointReuseApi.WellFormedAt (.active 0) = true
    decide
  | closed => decide

/-- Verified `IPFunctor.Lens.Equiv` witness for `getOwnedEndpoint.focus`. -/
def focusLensEquivWitness :=
  getOwnedEndpoint.focusLensEquiv previewActive updateActive

theorem focus_usage_preserved (ps : SessionState)
    (req : (getOwnedEndpoint.focus previewActive updateActive).toTransitionSpec.Req ps) :
    (getOwnedEndpoint.focus previewActive updateActive).toTransitionSpec.usage ps req =
      (getOwnedEndpoint.toTransitionSpec.focus previewActive updateActive).usage ps
        (focusLensEquivWitness.toLens.toFunA ps req) :=
  getOwnedEndpoint.focus_usage_eq previewActive updateActive ps req

/-! ## `.spawn` transitions, `ServerWithCtxT`, `deriving ApiGroup`, and dependent `StateGuards` -/

/-- Dependent-field inductive exercising `Sigma` generation in `deriving StateGuards`. -/
inductive DepCtorState where
  | idle
  | bounded (limit : Nat) (current : Fin limit)
  deriving StateGuards

example : DepCtorState.boundedGuard.check (.bounded 5 ⟨2, by omega⟩) =
    some ⟨5, ⟨2, by omega⟩⟩ := rfl
example : DepCtorState.boundedGuard.check .idle = none := rfl

-- `.spawn` / `.spawnOnOk` combinators and automatic `NeverBorrow` / `BorrowStays` / `Lawful`.
abbrev spawnEp : Endpoint SessionState :=
  "export" :> "begin" :> Post Nat SessionState.activeGuard
    |>.spawn fun uid _ ↦ .active uid

abbrev spawnOnOkEp : Endpoint SessionState :=
  "token" :> "fork" :> Post (Except ItemErr Nat) SessionState.activeGuard
    |>.spawnOnOk fun uid _ ↦ .active uid

example : spawnEp.NeverBorrow := inferInstance
example : spawnEp.BorrowStays := inferInstance
example : spawnEp.Lawful := inferInstance
example : spawnOnOkEp.NeverBorrow := inferInstance
example : spawnOnOkEp.BorrowStays := inferInstance
example : spawnOnOkEp.Lawful := inferInstance
example : (spawnEp.focus (fun s : SessionState ↦ some s) (fun _ s' ↦ s')).BorrowStays :=
  inferInstance

-- `ServerWithCtxT` receives ambient context and agrees with `WithCtx.ignoring` when ignored.
def ctxHandlers : statelessApi.ServerWithCtxT String Id :=
  ⟨fun tag ↦ (⟨tag⟩ : PlainText),
   fun _ _ _ ↦ [],
   fun _ id _ ↦ ⟨id, .error .notFound⟩,
   fun _ _ _ ↦ .error .conflict,
   fun _ _ ↦ ()⟩

example : ctxHandlers.toHandler ⟨"v1", ⟨PUnit.unit, .inl ⟨⟨PUnit.unit, rfl⟩, ()⟩⟩⟩ =
    (⟨"v1"⟩ : PlainText) := rfl

example (req : (WithCtx String statelessApi.toTransitionSpec.toIPFunctor.sigmaPFunctor).A) :
    (ApiSpec.ServerT.withIgnoredCtx (Ctx := String) statelessHandlers).toHandler req =
      WithCtx.ignoring String (ApiSpec.ServerT.toServer statelessHandlers) req :=
  ApiSpec.ServerWithCtxT.toHandler_withIgnoredCtx statelessHandlers req

-- `deriving ApiGroup`: flat, nested, `PrefixedPath`, and `Focused.guardBorrow`.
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

def nestedRoutes : NestedStatelessGroup := {}

def nestedSrv : ApiGroup.Server Id nestedRoutes :=
  { v1 := { health := (⟨"ok"⟩ : PlainText), list := fun _ _ ↦ [⟨1, "a"⟩] }
    delete := fun _ ↦ () }

def nestedClient : ApiGroup.Client Id ClientError nestedRoutes :=
  ApiGroup.toClient nestedRoutes
    ((httpClient (HasApiSpec.toApiSpec nestedRoutes)).apply
      ((httpServer (HasApiSpec.toApiSpec nestedRoutes)).apply
        (ApiGroup.toPFunctorHandler nestedSrv)))

example : nestedClient.v1.health = .ok ⟨"ok"⟩ := rfl
example : nestedClient.delete 3 = .ok () := rfl

/-- Stateful inner route group focused under `activeGuard` with flat projection. -/
structure ActiveItemGroup where
  /-- List owned items. -/
  list : Endpoint Nat := ownedItemListEp
  /-- Read one owned item. -/
  read : Endpoint Nat := Capture "id" Nat :> ownedItemReadEp
  deriving ApiGroup

/-- Outer stateful route group mixing plain endpoints and `Focused.guardBorrow`. -/
structure OuterStatefulGroup where
  /-- Start auth flow. -/
  spawn : Endpoint SessionState := spawnEp
  /-- Active-only item routes. -/
  items : Focused Nat Nat SessionState SessionState ActiveItemGroup :=
    Focused.guardBorrow (StateGuard.ofPrism previewActive) {}
  deriving ApiGroup

def outerRoutes : OuterStatefulGroup := {}

def outerSrv : ApiGroup.Server Id outerRoutes :=
  { spawn := fun _uid ↦ (99 : Nat)
    items := { list := fun uid ↦ [⟨⟨uid, 1, "x"⟩, rfl⟩]
               read := fun _ _ ↦ none } }

example : (HasApiSpec.toApiSpec outerRoutes).BorrowStays := by
  dsimp only [outerRoutes]
  api_borrow_stays

example : (HasApiSpec.toApiSpec outerRoutes).Lawful := by
  dsimp only [outerRoutes]
  api_lawful

/-! ## Parameterized `deriving ApiGroup`, `toHttpServerExcept`, and `ignoringCtx` -/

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

example : (itemCrudHttp ⟨.get, ["all"], [], [], .empty, none⟩).status = .ok := rfl
example : (itemCrudHttp ⟨.get, ["1"], [], [], .empty, none⟩).status = .ok := rfl
example : (itemCrudHttp ⟨.get, ["2"], [], [], .empty, none⟩).status = .forbidden := rfl

-- Mixed `ServerWithCtx`: read ambient context on `health` and ignore it on `list`.
def mixedCtxSrv : ApiGroup.ServerWithCtx String Id ({} : HealthGroup) :=
  { health := fun tag ↦ (⟨tag⟩ : PlainText)
    list := Endpoint.HandlerT.ignoringCtx (Ctx := String) (m := Id)
      (ep := listItemsEp) (fun _ _ ↦ []) }

example : (ApiGroup.toHandlerWithCtx mixedCtxSrv)
    ⟨"hdr", ⟨PUnit.unit, .inl ⟨⟨PUnit.unit, rfl⟩, ()⟩⟩⟩ = (⟨"hdr"⟩ : PlainText) := rfl
example : (ApiGroup.toHandlerWithCtx mixedCtxSrv)
    ⟨"hdr", ⟨PUnit.unit, .inr ⟨⟨PUnit.unit, rfl⟩, (none, false)⟩⟩⟩ = ([] : List Item) := rfl

-- Regression test: multi-field `ApiGroup` with fields named `g`, `F`, and nested group.
/-- Route group whose field names intentionally collide with generated binder names. -/
structure ShadowFieldGroup where
  /-- Field named `g`. -/
  g : Endpoint := healthEp
  /-- Field named `F`. -/
  F : Endpoint := deleteItemEp
  /-- Nested group following colliding names. -/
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

example : ((ApiGroup.toHttpServer itemCrudSrv1)
    ⟨.get, ["all"], [], [], .empty, none⟩).down.status = .ok := rfl

-- Empty `Type 1` and 1-field `deriving ApiGroup` (both `Endpoint` and wrapped nested group).
/-- Empty route group in `Type 1`. -/
structure EmptyGroup : Type 1 where
  deriving ApiGroup

/-- Single-field route group. -/
structure OneFieldGroup where
  /-- Single endpoint. -/
  only : Endpoint := healthEp
  deriving ApiGroup

/-- Single-field wrapper route group. -/
structure OneNestedGroup where
  /-- Prefixed single-field group. -/
  inner : PrefixedPath OneFieldGroup := ⟨["v1"], {}⟩
  deriving ApiGroup

-- 2. Dependent `StateGuards` when inductive parameter is named `a0`.
inductive DepWithParam (a0 : Type) (s : Nat) where
  | c (n : Nat) (i : Fin n) (x : a0) (y : Fin s)
  deriving StateGuards

example : (DepWithParam.cGuard (a0 := String) (s := 3)).check
    (.c 2 ⟨1, by omega⟩ "hi" ⟨0, by omega⟩) =
    some ⟨2, ⟨⟨1, by omega⟩, ⟨"hi", ⟨0, by omega⟩⟩⟩⟩ := rfl

-- 3. `ApiGroup.toServer`, `ApiGroup.ServerWithCtx`, `ApiGroup.toHandlerWithCtx`, and
--    `ApiSpec.NeverBorrow.prefixPath`.
def healthCtxSrv : ApiGroup.ServerWithCtx String Id ({} : HealthGroup) :=
  { health := fun tag ↦ (⟨tag⟩ : PlainText)
    list := fun _ _ _ ↦ [] }

example : (ApiGroup.toHandlerWithCtx healthCtxSrv)
    ⟨"ctx", ⟨PUnit.unit, .inl ⟨⟨PUnit.unit, rfl⟩, ()⟩⟩⟩ = (⟨"ctx"⟩ : PlainText) := rfl

example : (ApiGroup.toServer outerSrv) ⟨.active 7,
    .inl ⟨⟨(7 : Nat), rfl⟩, ()⟩⟩ = (99 : Nat) := rfl

example : ((ApiSpec.endpoint spawnEp).prefixPath ["v1", "api"]).NeverBorrow := inferInstance

end PolyFunServer.ApiTest.Basic

