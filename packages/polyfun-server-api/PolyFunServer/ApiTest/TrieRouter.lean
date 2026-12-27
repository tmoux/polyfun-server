import PolyFunServer.Api

/-!
# Tests for `PolyFunServer.Api.TrieRouter`

Exercises prefix-trie compilation across a 16-route API, an overlapping literal / capture /
catch-all / root / duplicate-literal / non-terminal catch-all API, a stateful `ApiSpec`,
reversed-order `400` vs `405` precedence, `Allow` header deduplication, `httpServerFast` /
`httpServerFastExcept`, `ApiGroup.toHttpServerFast` / `ApiGroup.toHttpServerFastExcept`, and
theorem instantiations for `.ok`, `400`, `404`, `405`, lookup membership, charge bounds, and
end-to-end client-server round-trips.
-/

namespace PolyFunServer.ApiTest.TrieRouter

set_option linter.hashCommand false

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
open scoped PolyFunServer.Api.Notation

private abbrev unitG : StateGuard PUnit := StateGuard.any PUnit

/-- Stateless 16-route API spanning shared prefixes, captures, catch-all, and multi-method paths. -/
private abbrev richApi : ApiSpec PUnit PUnit :=
  ("health" :> Get String unitG)
  :<|> ("version" :> Get Nat unitG)
  :<|> ("api" :> "v1" :> "users" :> Get (List String) unitG)
  :<|> ("api" :> "v1" :> "users" :> ReqBody String :> PostCreated String unitG)
  :<|> ("api" :> "v1" :> "users" :> Capture "id" Nat :> Get String unitG)
  :<|> ("api" :> "v1" :> "users" :> Capture "id" Nat :> ReqBody String :> Put String unitG)
  :<|> ("api" :> "v1" :> "users" :> Capture "id" Nat :> DeleteNoContent Unit unitG)
  :<|> ("api" :> "v1" :> "users" :> Capture "id" Nat :> "profile" :> Get String unitG)
  :<|> ("api" :> "v1" :> "users" :> Capture "id" Nat :> "roles" :>
          QueryParam "active" Bool :> Get (List String) unitG)
  :<|> ("api" :> "v1" :> "items" :> Get (List Nat) unitG)
  :<|> ("api" :> "v1" :> "items" :> Capture "id" Nat :> Get Nat unitG)
  :<|> ("api" :> "v1" :> "items" :> Capture "id" Nat :> "archive" :> PostNoContent Unit unitG)
  :<|> ("api" :> "v1" :> "search" :> QueryParamReq "q" String :> Get String unitG)
  :<|> ("api" :> "v1" :> "files" :> CaptureAll "path" String :> Get String unitG)
  :<|> ("api" :> "v2" :> "users" :> Get String unitG)
  :<|> ("api" :> "v2" :> "status" :> Get String unitG)

-- Static route count check (16 endpoints).
#guard richApi.endpoints.length == 16

private theorem richApi_wf : richApi.WellFormedAt PUnit.unit = true := by
  decide

private theorem richApi_lawful : richApi.Lawful := by
  dsimp only [richApi, ApiAlt.combine]
  refine ⟨fun ep hep ↦ ?_⟩
  simp only [ApiSpec.endpoints, List.mem_append, List.mem_singleton] at hep
  rcases hep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> infer_instance

private def richTrie : RouteTrie (CompiledRoute richApi) :=
  RouteTrie.compile richApi

private def checkParity {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (trie : RouteTrie (CompiledRoute api)) (s : S_in) (req : HttpRequest HttpBody) : Bool :=
  match trie.matchRequestAt s req, api.matchRequestAt s req with
  | .ok _, .ok _ => true
  | .badRequest _, .badRequest _ => true
  | .methodNotAllowed ms₁, .methodNotAllowed ms₂ =>
    ms₁.all ms₂.contains && ms₂.all ms₁.contains
  | .notFound, .notFound => true
  | _, _ => false

-- Exact literal routes & shared prefixes
#guard checkParity richApi richTrie PUnit.unit ⟨.get, ["health"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit ⟨.get, ["version"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit ⟨.get, ["api", "v1", "users"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.post, ["api", "v1", "users"], [], [], .json (.str "alice"), none⟩
#guard checkParity richApi richTrie PUnit.unit ⟨.get, ["api", "v2", "users"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit ⟨.get, ["api", "v2", "status"], [], [], .empty, none⟩
-- Captures & nested subroutes
#guard checkParity richApi richTrie PUnit.unit
  ⟨.get, ["api", "v1", "users", "42"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.put, ["api", "v1", "users", "42"], [], [], .json (.str "bob"), none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.delete, ["api", "v1", "users", "42"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.get, ["api", "v1", "users", "42", "profile"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.get, ["api", "v1", "users", "42", "roles"], [("active", some "true")], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit ⟨.get, ["api", "v1", "items"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.get, ["api", "v1", "items", "7"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.post, ["api", "v1", "items", "7", "archive"], [], [], .empty, none⟩
-- Catch-all (empty and multi-segment)
#guard checkParity richApi richTrie PUnit.unit ⟨.get, ["api", "v1", "files"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.get, ["api", "v1", "files", "a", "b", "c.txt"], [], [], .empty, none⟩
-- 400 Bad Request parity (invalid capture, reversed 405-before-400, missing query, wrong body)
#guard checkParity richApi richTrie PUnit.unit
  ⟨.get, ["api", "v1", "users", "not-a-nat"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.put, ["api", "v1", "users", "not-a-nat"], [], [], .json (.str "bob"), none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.delete, ["api", "v1", "users", "not-a-nat"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.get, ["api", "v1", "search"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.post, ["api", "v1", "users"], [], [], .empty, none⟩
-- 404 Not Found parity
#guard checkParity richApi richTrie PUnit.unit ⟨.get, [], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit ⟨.get, ["api", "v3", "users"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.get, ["api", "v1", "users", "1", "unknown"], [], [], .empty, none⟩
-- 405 Method Not Allowed parity
#guard checkParity richApi richTrie PUnit.unit
  ⟨.patch, ["api", "v1", "users", "42"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit ⟨.delete, ["health"], [], [], .empty, none⟩
#guard checkParity richApi richTrie PUnit.unit
  ⟨.post, ["api", "v1", "items"], [], [], .empty, none⟩

-- Overlapping literal + capture + catch-all + root + duplicate-literal + non-terminal catch-all
private def nonTerminalEp : Endpoint PUnit PUnit :=
  Endpoint.mk unitG [.captureAll "all" String (inferInstance), .lit "tail"]
    .get .ok String inferInstance (fun _ _ ↦ String) id .ok
    (fun _ _ ↦ .borrow) (fun s _ _ _ _ ↦ s) none

private abbrev overlapApi : ApiSpec PUnit PUnit :=
  Get String unitG
  :<|> ("root" :> Get String unitG)
  :<|> (Capture "x" String :> Get String unitG)
  :<|> (CaptureAll "rest" String :> Get String unitG)
  :<|> ("a" :> "a" :> Get String unitG)
  :<|> ("a" :> "a" :> Post String unitG)
  :<|> nonTerminalEp

private def overlapTrie : RouteTrie (CompiledRoute overlapApi) :=
  RouteTrie.compile overlapApi

-- Root `[]` hits both `exact` (`Get`) and `catchAll` (`CaptureAll`)
#guard checkParity overlapApi overlapTrie PUnit.unit ⟨.get, [], [], [], .empty, none⟩
#guard checkParity overlapApi overlapTrie PUnit.unit ⟨.post, [], [], [], .empty, none⟩
-- Overlapping literal + capture + catch-all at single segment
#guard checkParity overlapApi overlapTrie PUnit.unit ⟨.get, ["root"], [], [], .empty, none⟩
#guard checkParity overlapApi overlapTrie PUnit.unit ⟨.get, ["other"], [], [], .empty, none⟩
#guard checkParity overlapApi overlapTrie PUnit.unit ⟨.post, ["root"], [], [], .empty, none⟩
-- Duplicate literal segments (`"a" :> "a"`)
#guard checkParity overlapApi overlapTrie PUnit.unit ⟨.get, ["a", "a"], [], [], .empty, none⟩
#guard checkParity overlapApi overlapTrie PUnit.unit ⟨.patch, ["a", "a"], [], [], .empty, none⟩
-- Non-terminal `.captureAll` is ignored by both linear and trie routing
#guard
  match nonTerminalEp.matchRequestAt PUnit.unit ⟨.get, ["x", "tail"], [], [], .empty, none⟩ with
  | .notFound => true
  | _ => false
#guard
  match (RouteTrie.compile (.endpoint nonTerminalEp)).matchRequestAt PUnit.unit
      ⟨.get, ["x", "tail"], [], [], .empty, none⟩ with
  | .notFound => true
  | _ => false
-- Allow header deduplication when two `GET` routes overlap on `["root"]`
#guard
  match overlapTrie.matchRequestAt PUnit.unit ⟨.delete, ["root"], [], [], .empty, none⟩ with
  | .methodNotAllowed ms => ms == [.get]
  | _ => false

-- Verify exact 405 allowed methods for /api/v1/users/:id
#guard
  match richTrie.matchRequestAt PUnit.unit ⟨.patch, ["api", "v1", "users", "42"], [], [], .empty,
      none⟩ with
  | .methodNotAllowed ms =>
    ms.contains .get && ms.contains .put && ms.contains .delete && ms.length == 3
  | _ => false

-- Verify 400 status on bad capture even when PUT/DELETE return 405
#guard
  match richTrie.matchRequestAt PUnit.unit ⟨.put, ["api", "v1", "users", "oops"], [], [],
      .json (.str "bob"), none⟩ with
  | .badRequest _ => true
  | _ => false

-- Stateful API compiled once and queried across different states.
private inductive DoorState where
  | locked
  | open
  deriving DecidableEq, Repr

private def lockedGuard : StateGuard DoorState :=
  StateGuard.when (· == .locked)

private def openGuard : StateGuard DoorState :=
  StateGuard.when (· == .open)

private abbrev doorApi : ApiSpec DoorState :=
  ("door" :> "unlock" :> Post String lockedGuard)
  :<|> ("door" :> "lock" :> Post String openGuard)
  :<|> ("door" :> "peek" :> Get String openGuard)

private def doorTrie : RouteTrie (CompiledRoute doorApi) :=
  RouteTrie.compile doorApi

#guard checkParity doorApi doorTrie .locked ⟨.post, ["door", "unlock"], [], [], .empty, none⟩
#guard checkParity doorApi doorTrie .locked ⟨.get, ["door", "peek"], [], [], .empty, none⟩
#guard checkParity doorApi doorTrie .locked ⟨.get, ["door", "unlock"], [], [], .empty, none⟩
#guard checkParity doorApi doorTrie .open ⟨.get, ["door", "peek"], [], [], .empty, none⟩
#guard checkParity doorApi doorTrie .open ⟨.post, ["door", "unlock"], [], [], .empty, none⟩
#guard checkParity doorApi doorTrie .open ⟨.delete, ["door", "peek"], [], [], .empty, none⟩

-- Formal theorem instantiations
example (req : HttpRequest HttpBody) (v : richApi.toPFunctor.A) :
    richTrie.matchRequestAt PUnit.unit req = .ok v ↔
      richApi.matchRequestAt PUnit.unit req = .ok v :=
  RouteTrie.matchRequestAt_compile_ok_iff richApi PUnit.unit richApi_wf req v

example (req : HttpRequest HttpBody) :
    richTrie.matchRequestAt PUnit.unit req = .notFound ↔
      richApi.matchRequestAt PUnit.unit req = .notFound :=
  RouteTrie.matchRequestAt_compile_notFound_iff richApi PUnit.unit req

example (req : HttpRequest HttpBody) :
    (∃ d, richTrie.matchRequestAt PUnit.unit req = .badRequest d) ↔
      ∃ d, richApi.matchRequestAt PUnit.unit req = .badRequest d :=
  RouteTrie.matchRequestAt_compile_badRequest_iff richApi PUnit.unit req

example (req : HttpRequest HttpBody) (m : Std.Http.Method) :
    (∃ ms, richTrie.matchRequestAt PUnit.unit req = .methodNotAllowed ms ∧ m ∈ ms) ↔
      ∃ ms, richApi.matchRequestAt PUnit.unit req = .methodNotAllowed ms ∧ m ∈ ms :=
  RouteTrie.matchRequestAt_compile_methodNotAllowed_iff richApi PUnit.unit req m

example (segs : List String) (r : CompiledRoute richApi) :
    r ∈ richTrie.lookup segs ↔
      r ∈ richApi.compiledRoutes ∧ PathPattern.matchesPath r.pathPattern segs = true :=
  RouteTrie.mem_lookup_compile richApi segs r

example (entries : List (CompiledRoute richApi)) (segs : List String)
    (r : CompiledRoute richApi) :
    r ∈ (RouteTrie.ofList CompiledRoute.pathPattern entries).lookup segs ↔
      r ∈ entries ∧ PathPattern.matchesPath r.pathPattern segs = true :=
  RouteTrie.mem_lookup_ofList CompiledRoute.pathPattern entries segs r

example (req : richApi.toPFunctor.A) :
    richTrie.matchRequestAt PUnit.unit (richApi.encodeRequestAt PUnit.unit req) = .ok req :=
  RouteTrie.matchRequestAt_compile_encodeRequestAt richApi richApi_lawful PUnit.unit richApi_wf req

example : (httpServerFast richApi).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  httpServerFast_withinCharge richApi

example : (httpServerFastExcept richApi).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  httpServerFastExcept_withinCharge richApi

example (srv : Handler Id richApi.toPFunctor) (req : richApi.toPFunctor.A) :
    ((httpClient richApi).andThen (httpServerFast richApi)).apply srv req = Except.ok <$> srv req :=
  httpClient_apply_httpServerFast richApi richApi_lawful richApi_wf srv req

example (srv : Handler Id (richApi.toPFunctor.withExcept HttpError)) (req : richApi.toPFunctor.A)
    (val : richApi.toPFunctor.B req) (hok : srv req = pure (.ok val)) :
    ((httpClient richApi).andThen (httpServerFastExcept richApi)).apply srv req = pure (.ok val) :=
  httpClient_apply_httpServerFastExcept_ok richApi richApi_lawful richApi_wf srv req val hok

-- End-to-end runtime check of `httpServerFast`, `httpServerFastExcept`, and `ApiGroup`
private abbrev miniApi : ApiSpec PUnit PUnit :=
  ("ping" :> Get String unitG) :<|> ("fail" :> Get String unitG)

private theorem miniApi_lawful : miniApi.Lawful := by api_lawful
private theorem miniApi_wf : miniApi.WellFormedAt PUnit.unit = true := by decide

example (srv : Handler Id miniApi.toPFunctor) (req : miniApi.toPFunctor.A) :
    ((httpClient miniApi).andThen (httpServerFast miniApi)).apply srv req = Except.ok <$> srv req :=
  httpClient_apply_httpServerFast miniApi miniApi_lawful miniApi_wf srv req

private def miniFastSrv : Handler Id (HttpWire HttpBody) :=
  (httpServerFast miniApi).apply ⟨fun
    | .inl _ => "pong"
    | .inr _ => "should-not-fail"⟩

#guard
  let r := miniFastSrv ⟨.get, ["ping"], [], [], .empty, none⟩
  r.status.toCode == 200 && r.body == .json (.str "pong")
#guard (miniFastSrv ⟨.get, ["missing"], [], [], .empty, none⟩).status.toCode == 404
#guard
  let r := miniFastSrv ⟨.post, ["ping"], [], [], .empty, none⟩
  r.status.toCode == 405 && lookupHeader r.headers "allow" == some "GET"

private def miniFastExceptSrv : Handler Id (HttpWire HttpBody) :=
  (httpServerFastExcept miniApi).apply ⟨fun
    | .inl _ => .ok "ok-pong"
    | .inr _ => .error (HttpError.forbidden "denied")⟩

#guard
  let r := miniFastExceptSrv ⟨.get, ["ping"], [], [], .empty, none⟩
  r.status.toCode == 200 && r.body == .json (.str "ok-pong")
#guard (miniFastExceptSrv ⟨.get, ["fail"], [], [], .empty, none⟩).status.toCode == 403
#guard (miniFastExceptSrv ⟨.get, ["missing"], [], [], .empty, none⟩).status.toCode == 404
#guard (miniFastExceptSrv ⟨.post, ["ping"], [], [], .empty, none⟩).status.toCode == 405

private structure FastGroup where
  ping := "ping" :> Get String unitG
  echo := "echo" :> ReqBody String :> Post String unitG
  deriving ApiGroup

private abbrev fastGroup : FastGroup := {}

private def fastGroupHandlers : ApiGroup.Server Id fastGroup :=
  { ping := "pong"
    echo := fun s ↦ s }

private def fastGroupExceptHandlers : ApiGroup.ServerExcept Id fastGroup :=
  { ping := pure "pong"
    echo := fun _ ↦ throw (HttpError.badRequest "nope") }

private def fastGroupSrv : Handler Id (HttpWire HttpBody) :=
  ApiGroup.toHttpServerFast fastGroupHandlers

private def fastGroupExceptSrv : Handler Id (HttpWire HttpBody) :=
  ApiGroup.toHttpServerFastExcept fastGroupExceptHandlers

#guard (fastGroupSrv ⟨.get, ["ping"], [], [], .empty, none⟩).body == .json (.str "pong")
#guard (fastGroupSrv ⟨.post, ["echo"], [], [], .json (.str "hi"), none⟩).body == .json (.str "hi")
#guard (fastGroupExceptSrv ⟨.get, ["ping"], [], [], .empty, none⟩).status.toCode == 200
#guard (fastGroupExceptSrv ⟨.post, ["echo"], [], [], .json (.str "hi"), none⟩).status.toCode == 400

end PolyFunServer.ApiTest.TrieRouter
