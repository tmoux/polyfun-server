import PolyFunServer.Api

/-!
# Tests for `PolyFunServer.Api.TrieRouter`

Exercises prefix-trie compilation across a 16-route API, an overlapping literal / capture /
catch-all / root / duplicate-literal / non-terminal catch-all API, a stateful `ApiSpec`,
reversed-order `400` vs `405` precedence, `Allow` header deduplication, trie-backed `httpServer` /
`httpServerExcept`, `ApiGroup.toHttpServer` / `ApiGroup.toHttpServerExcept`, and theorem
instantiations for `.ok`, `400`, `404`, `405`, lookup membership, charge bounds, and end-to-end
client-server round-trips.
-/

namespace PolyFunServer.ApiTest.TrieRouter

set_option linter.hashCommand false

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
open scoped PolyFunServer.Api.Notation

/-- Stateless 16-route API spanning shared prefixes, captures, catch-all, and multi-method paths. -/
private abbrev richApi : ApiSpec PUnit PUnit :=
  ("health" :> Get String)
  :<|> ("version" :> Get Nat)
  :<|> ("api" :> "v1" :> "users" :> Get (List String))
  :<|> ("api" :> "v1" :> "users" :> Body String :> Post (Created String))
  :<|> ("api" :> "v1" :> "users" :> Capture "id" Nat :> Get String)
  :<|> ("api" :> "v1" :> "users" :> Capture "id" Nat :> Body String :> Put String)
  :<|> ("api" :> "v1" :> "users" :> Capture "id" Nat :> Delete (NoContent))
  :<|> ("api" :> "v1" :> "users" :> Capture "id" Nat :> "profile" :> Get String)
  :<|> ("api" :> "v1" :> "users" :> Capture "id" Nat :> "roles" :>
          Query "active" (Option Bool) :> Get (List String))
  :<|> ("api" :> "v1" :> "items" :> Get (List Nat))
  :<|> ("api" :> "v1" :> "items" :> Capture "id" Nat :> Get Nat)
  :<|> ("api" :> "v1" :> "items" :> Capture "id" Nat :> "archive" :> Post (NoContent))
  :<|> ("api" :> "v1" :> "search" :> Query "q" String :> Get String)
  :<|> ("api" :> "v1" :> "files" :> CaptureAll "path" String :> Get String)
  :<|> ("api" :> "v2" :> "users" :> Get String)
  :<|> ("api" :> "v2" :> "status" :> Get String)

-- Static route count check (16 endpoints).
#guard richApi.endpoints.length == 16

private theorem richApi_wf : richApi.WellFormedAt PUnit.unit = true := by
  decide

private theorem richApi_lawful : richApi.Lawful := by
  api_lawful

private def richTrie : RouteTrie richApi :=
  RouteTrie.compile richApi

private def checkParity {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (trie : RouteTrie api) (s : S_in) (req : HttpRequest HttpBody) : Bool :=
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
  Endpoint.mk (.elide rfl) [CaptureAll "all" String, .lit "tail"]
    .get .ok (.json (.scalar .string)) (fun _ _ ↦ String) (fun _ _ ↦ inferInstance)
    .borrow none

private abbrev overlapApi : ApiSpec PUnit PUnit :=
  Get String
  :<|> ("root" :> Get String)
  :<|> (Capture "x" String :> Get String)
  :<|> (CaptureAll "rest" String :> Get String)
  :<|> ("a" :> "a" :> Get String)
  :<|> ("a" :> "a" :> Post String)
  :<|> nonTerminalEp

private def overlapTrie : RouteTrie overlapApi :=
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
  match nonTerminalEp.matchRequestAt ⟨.get, ["x", "tail"], [], [], .empty, none⟩ with
  | .notFound => true
  | _ => false
#guard
  match (RouteTrie.compile (.ep nonTerminalEp)).matchRequestAt PUnit.unit
      ⟨.get, ["x", "tail"], [], [], .empty, none⟩ with
  | .notFound => true
  | _ => false
-- Allow header deduplication when two `GET` routes overlap on `["root"]`
#guard
  match (overlapTrie.matchRequestAt PUnit.unit ⟨.delete, ["root"], [], [], .empty, none⟩).toExcept
  with
  | .error (.methodNotAllowed ms) => ms == [.get]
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
  deriving DecidableEq, Repr, StateGuards

private abbrev doorApi : ApiSpec DoorState :=
  ApiSpec.when DoorState.lockedPred (.ep <|
    "door" :> "unlock" :> Post String |>.consume fun _ _ ↦ .open)
  :<|> ApiSpec.when DoorState.openPred (.ep <|
    "door" :> "lock" :> Post String |>.consume fun _ _ ↦ .locked)
  :<|> ApiSpec.when DoorState.openPred (.ep <|
    "door" :> "peek" :> Get String |>.consume fun _ _ ↦ .open)

private def doorTrie : RouteTrie doorApi :=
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
    r ∈ (richTrie.trie.lookup segs).filterMap (richTrie.routes[·]?) ↔
      r ∈ richApi.compiledRoutes ∧ PathPattern.matchesPath r.pathPattern segs = true :=
  RouteTrie.mem_candidates_iff richApi segs r

example (req : richApi.toPFunctor.A) :
    richTrie.matchRequestAt PUnit.unit (richApi.encodeRequestAt PUnit.unit req) = .ok req :=
  RouteTrie.matchRequestAt_compile_encodeRequestAt richApi richApi_lawful PUnit.unit richApi_wf req

example : (httpServer richApi).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  httpServer_withinCharge richApi

example : (httpServerExcept richApi).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  httpServerExcept_withinCharge richApi

example (srv : Handler Id richApi.toPFunctor) (req : richApi.toPFunctor.A) :
    ((httpClient richApi).andThen (httpServer richApi)).apply srv req = Except.ok <$> srv req :=
  httpClient_apply_httpServer richApi richApi_lawful richApi_wf srv req

example (srv : Handler Id (richApi.toPFunctor.withExcept HttpError)) (req : richApi.toPFunctor.A)
    (val : richApi.toPFunctor.B req) (hok : srv req = pure (.ok val)) :
    ((httpClient richApi).andThen (httpServerExcept richApi)).apply srv req = pure (.ok val) :=
  httpClient_apply_httpServerExcept_ok richApi richApi_lawful richApi_wf srv req val hok

-- End-to-end runtime check of trie-backed `httpServer`, `httpServerExcept`, and `ApiGroup`
private abbrev miniApi : ApiSpec PUnit PUnit :=
  ("ping" :> Get String) :<|> ("fail" :> Get String)

private theorem miniApi_lawful : miniApi.Lawful := by api_lawful
private theorem miniApi_wf : miniApi.WellFormedAt PUnit.unit = true := by decide

example (srv : Handler Id miniApi.toPFunctor) (req : miniApi.toPFunctor.A) :
    ((httpClient miniApi).andThen (httpServer miniApi)).apply srv req = Except.ok <$> srv req :=
  httpClient_apply_httpServer miniApi miniApi_lawful miniApi_wf srv req

private def miniSrv : Handler Id (HttpWire HttpBody) :=
  (httpServer miniApi).apply ⟨fun
    | .inl _ => "pong"
    | .inr _ => "should-not-fail"⟩

#guard
  let r := miniSrv ⟨.get, ["ping"], [], [], .empty, none⟩
  r.status.toCode == 200 && r.body == .json (.str "pong")
#guard (miniSrv ⟨.get, ["missing"], [], [], .empty, none⟩).status.toCode == 404
#guard
  let r := miniSrv ⟨.post, ["ping"], [], [], .empty, none⟩
  r.status.toCode == 405 && lookupHeader r.headers "allow" == some "GET"

private def miniExceptSrv : Handler Id (HttpWire HttpBody) :=
  (httpServerExcept miniApi).apply ⟨fun
    | .inl _ => .ok "ok-pong"
    | .inr _ => .error (HttpError.forbidden "denied")⟩

#guard
  let r := miniExceptSrv ⟨.get, ["ping"], [], [], .empty, none⟩
  r.status.toCode == 200 && r.body == .json (.str "ok-pong")
#guard (miniExceptSrv ⟨.get, ["fail"], [], [], .empty, none⟩).status.toCode == 403
#guard (miniExceptSrv ⟨.get, ["missing"], [], [], .empty, none⟩).status.toCode == 404
#guard (miniExceptSrv ⟨.post, ["ping"], [], [], .empty, none⟩).status.toCode == 405

private structure TrieGroup where
  ping : Endpoint := "ping" :> Get String
  echo : Endpoint := "echo" :> Body String :> Post String
  deriving ApiGroup

private abbrev trieGroup : TrieGroup := {}

private def trieGroupHandlers : ApiGroup.Server Id trieGroup :=
  { ping := "pong"
    echo := fun s ↦ s }

private def trieGroupExceptHandlers : ApiGroup.ServerExcept Id trieGroup :=
  { ping := pure "pong"
    echo := fun _ ↦ throw (HttpError.badRequest "nope") }

private def trieGroupSrv : Handler Id (HttpWire HttpBody) :=
  ApiGroup.toHttpServer trieGroupHandlers

private def trieGroupExceptSrv : Handler Id (HttpWire HttpBody) :=
  ApiGroup.toHttpServerExcept trieGroupExceptHandlers

#guard (trieGroupSrv ⟨.get, ["ping"], [], [], .empty, none⟩).body == .json (.str "pong")
#guard (trieGroupSrv ⟨.post, ["echo"], [], [], .json (.str "hi"), none⟩).body == .json (.str "hi")
#guard (trieGroupExceptSrv ⟨.get, ["ping"], [], [], .empty, none⟩).status.toCode == 200
#guard (trieGroupExceptSrv ⟨.post, ["echo"], [], [], .json (.str "hi"), none⟩).status.toCode == 400

end PolyFunServer.ApiTest.TrieRouter
