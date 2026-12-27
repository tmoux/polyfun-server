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
  deriving DecidableEq, Repr

instance : HasSchema Item :=
  HasSchema.ofRetraction (α := Nat × String) (fun (it : Item) ↦ (it.id, it.title))
    (fun (id, title) ↦ ⟨id, title⟩)

instance : LawfulHasSchema Item :=
  LawfulHasSchema.ofRetraction (α := Nat × String) (fun (it : Item) ↦ (it.id, it.title))
    (fun (id, title) ↦ ⟨id, title⟩) (fun ⟨_, _⟩ ↦ rfl)

/-- Request payload for creating a new item. -/
structure CreateItem where
  /-- New item title. -/
  title : String
  deriving DecidableEq, Repr

instance : HasSchema CreateItem :=
  HasSchema.ofRetraction (α := String) (fun (c : CreateItem) ↦ c.title) (fun t ↦ ⟨t⟩)

instance : LawfulHasSchema CreateItem :=
  LawfulHasSchema.ofRetraction (α := String) (fun (c : CreateItem) ↦ c.title) (fun t ↦ ⟨t⟩)
    (fun ⟨_⟩ ↦ rfl)

/-- Typed domain error for fallible endpoints. -/
inductive ItemErr where
  /-- Requested item does not exist. -/
  | notFound
  /-- Conflicting item or credentials. -/
  | conflict
  deriving DecidableEq, Repr

instance : HasSchema ItemErr :=
  HasSchema.ofPrism (α := String)
    (fun | .notFound => "not_found" | .conflict => "conflict")
    (fun
      | "not_found" => .ok .notFound
      | "conflict" => .ok .conflict
      | s => .error (.parseError "ItemErr" s))

instance : LawfulHasSchema ItemErr :=
  LawfulHasSchema.ofPrism (α := String) (β := ItemErr)
    (fun | .notFound => "not_found" | .conflict => "conflict")
    (fun
      | "not_found" => .ok .notFound
      | "conflict" => .ok .conflict
      | s => .error (.parseError "ItemErr" s))
    (fun e ↦ by cases e <;> rfl)

instance : HttpErrorCodec ItemErr where
  toStatus
    | .notFound => .notFound
    | .conflict => .conflict

instance : LawfulHttpErrorCodec ItemErr where
  status_nonSuccess e := by cases e <;> rfl

/-! ## Stateless API specification -/

/-- `GET /health` returning plain text. -/
abbrev healthEp : Endpoint PUnit PUnit :=
  "health" :> Get PlainText

/-- `GET /items?limit=<Nat>&verbose` returning JSON list. -/
abbrev listItemsEp : Endpoint PUnit PUnit :=
  "items" :> QueryParam "limit" Nat :> QueryFlag "verbose" :> Get (List Item)

/-- `GET /items/:id` with optional header, typed response header, and fallible body. -/
abbrev getItemEp : Endpoint PUnit PUnit :=
  "items" :> Capture "id" Nat :> Header "x-trace" String :>
    Get (WithHeader "x-item-id" Nat (Except ItemErr Item))

/-- `POST /items` with required API key header and JSON body returning `201 Created`. -/
abbrev createItemEp : Endpoint PUnit PUnit :=
  "items" :> HeaderReq "x-api-key" String :> ReqBody CreateItem :>
    PostCreated (Except ItemErr Item)

/-- `DELETE /items/:id` returning `204 No Content`. -/
abbrev deleteItemEp : Endpoint PUnit PUnit :=
  "items" :> Capture "id" Nat :> DeleteNoContent

/-- Combined stateless test API. -/
abbrev statelessApi : ApiSpec PUnit PUnit :=
  healthEp :<|> listItemsEp :<|> getItemEp :<|> createItemEp :<|> deleteItemEp

theorem statelessApi_lawful : statelessApi.Lawful := by
  dsimp [statelessApi, healthEp, listItemsEp, getItemEp, createItemEp, deleteItemEp,
    ApiSpec.Lawful, Endpoint.Lawful, ApiPrefix.prepend, ApiAlt.combine]
  exact
    ⟨⟨⟨trivial, trivial⟩, inferInstance, fun _ _ _ ↦ rfl⟩,
     ⟨⟨trivial, inferInstance, trivial, trivial⟩, inferInstance, fun _ _ _ ↦ rfl⟩,
     ⟨⟨trivial, inferInstance, inferInstance, trivial⟩, inferInstance, fun _ _ _ ↦ rfl⟩,
     ⟨⟨trivial, inferInstance, inferInstance, trivial⟩, inferInstance, fun _ _ _ ↦ rfl⟩,
     ⟨⟨trivial, inferInstance, trivial⟩, inferInstance, fun _ _ _ ↦ rfl⟩⟩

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
  httpClient_apply_httpServerExcept_ok fallibleApi
    (by
      dsimp [fallibleApi, fallibleEp, ApiSpec.Lawful, Endpoint.Lawful, ApiPrefix.prepend]
      exact ⟨⟨trivial, inferInstance, trivial⟩, inferInstance, fun _ _ _ ↦ rfl⟩)
    (by decide) (Handler.exceptAnswers fallibleServer) ⟨⟨PUnit.unit, rfl⟩, (7 : Nat)⟩
    ⟨7, "classified"⟩ rfl

/-! ## Stateful two-index API with `ApiSpec.focus` and dependent refinements -/

/-- Protocol states for the stateful test API. -/
inductive SessionState where
  /-- Unauthenticated session. -/
  | unauth
  /-- Active session authenticated as `uid`. -/
  | active (uid : Nat)
  /-- Terminated session. -/
  | closed
  deriving DecidableEq, Repr

/-- Vault item carrying owner and item identifiers. -/
structure OwnedItem where
  /-- Owning user id. -/
  owner : Nat
  /-- Item id. -/
  itemId : Nat
  /-- Display label. -/
  label : String
  deriving DecidableEq, Repr

instance : HasSchema OwnedItem :=
  HasSchema.ofRetraction (α := Nat × Nat × String)
    (fun (it : OwnedItem) ↦ (it.owner, it.itemId, it.label))
    (fun (o, i, l) ↦ ⟨o, i, l⟩)

instance : LawfulHasSchema OwnedItem :=
  LawfulHasSchema.ofRetraction (α := Nat × Nat × String)
    (fun (it : OwnedItem) ↦ (it.owner, it.itemId, it.label))
    (fun (o, i, l) ↦ ⟨o, i, l⟩)
    (fun ⟨_, _, _⟩ ↦ rfl)

/-- Active-user endpoint with dependent response refinement `owner = uid ∧ itemId = id`. -/
def getOwnedEndpoint : Endpoint Nat Nat where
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
def loginEp : Endpoint SessionState SessionState :=
  Transition .post [.lit "login", Capture "uid" Nat] .ok Nat .consume
    (fun _ uid _ ↦ .active uid) (StateGuard.when (· == .unauth))

/-- Logout transition from `.active _` to `.closed`. -/
def logoutEp : Endpoint SessionState SessionState :=
  Transition .post [.lit "logout"] .noContent Unit .consume
    (fun _ _ _ ↦ .closed) (StateGuard.ofPrism previewActive)

/-- Combined stateful API using `ApiSpec.focus`. -/
def statefulApi : ApiSpec SessionState SessionState :=
  loginEp :<|>
  (ApiSpec.endpoint getOwnedEndpoint).focus previewActive updateActive :<|>
  logoutEp

theorem getOwnedEndpoint_lawful : getOwnedEndpoint.Lawful :=
  ⟨⟨trivial, inferInstance, trivial⟩,
    show LawfulHttpResponseCodec .ok OwnedItem from inferInstance,
    fun _ _ r ↦ by
      dsimp [getOwnedEndpoint]
      rw [dite_eq_left r.property]
      exact congrArg Except.ok (Subtype.eta r _)⟩

theorem statefulApi_lawful : statefulApi.Lawful :=
  ⟨Endpoint.Lawful.ofTransition _ _ _ _ _ _ _ ⟨trivial, inferInstance, trivial⟩,
    Endpoint.Lawful.focus previewActive updateActive getOwnedEndpoint_lawful,
    Endpoint.Lawful.ofTransition _ _ _ _ _ _ _ ⟨trivial, trivial⟩⟩

theorem statefulApi_wf (s : SessionState) : statefulApi.WellFormedAt s = true := by
  cases s with
  | unauth => decide
  | active _ =>
    change statefulApi.WellFormedAt (.active 0) = true
    decide
  | closed => decide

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
theorem statefulApi_borrowStays : statefulApi.BorrowStays := by
  dsimp only [statefulApi, ApiSpec.BorrowStays, ApiSpec.focus, ApiAlt.combine]
  exact ⟨(fun _ _ _ _ _ hu ↦ nomatch hu),
    ⟨Endpoint.BorrowStays.focus previewActive updateActive
      (fun ps s hp ↦ by cases ps <;> simp_all [previewActive, updateActive])
      (fun _ _ _ _ _ _ ↦ rfl),
    (fun _ _ _ _ _ hu ↦ nomatch hu)⟩⟩

/-- Compiled core `Protocol` derived from `statefulApi`. -/
def statefulProtocol : Protocol SessionState :=
  statefulApi.toProtocol .unauth statefulApi_borrowStays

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

end PolyFunServer.ApiTest.Basic
