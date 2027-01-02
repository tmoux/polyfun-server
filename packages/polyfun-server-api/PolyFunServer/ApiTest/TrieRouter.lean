import LSpec
import PolyFunServer.Api

/-!
# Tests for `PolyFunServer.Api.TrieRouter`

Exercises prefix-trie compilation across a 16-route API, an overlapping literal / capture /
catch-all / root / duplicate-literal / non-terminal catch-all API, a stateful `ApiSpec`,
reversed-order `400` vs `405` precedence, `Allow` header deduplication, trie-backed
`routerMiddleware` / `fallibleRouterMiddleware`, `RouteGroup.toWireHandler` /
`RouteGroup.toFallibleWireHandler`, and theorem instantiations for `.ok`, `400`, `404`, `405`,
lookup membership, charge bounds, and end-to-end client-server round-trips.
-/

namespace PolyFunServer.ApiTest.TrieRouter

open LSpec PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
open scoped PolyFunServer.Api.Notation

/-- Stateless 16-route API spanning shared prefixes, captures, catch-all, and multi-method paths. -/
abbrev richApi : ApiSpec PUnit PUnit :=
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

private theorem richApi_wf : richApi.wellFormedAt PUnit.unit = true := by
  decide

private theorem richApi_lawful : richApi.Lawful := by
  api_lawful

def richTrie : RouteTrie richApi :=
  RouteTrie.compile richApi

def checkParity {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (trie : RouteTrie api) (s : S_in) (req : HttpRequest HttpBody) : Bool :=
  match trie.matchRequestAt s req, api.matchRequestAt s req with
  | .ok _, .ok _ => true
  | .badRequest _, .badRequest _ => true
  | .methodNotAllowed ms₁, .methodNotAllowed ms₂ =>
    ms₁.all ms₂.contains && ms₂.all ms₁.contains
  | .notFound, .notFound => true
  | _, _ => false

private def nonTerminalEp : Endpoint PUnit PUnit :=
  Endpoint.mk (.elide rfl) [CaptureAll "all" String, .lit "tail"]
    .get .ok (.json (.scalar .string)) (.const String) inferInstance
    .borrow {}

/-- Overlapping API exercising root, literal, capture, catch-all, and duplicate routes. -/
abbrev overlapApi : ApiSpec PUnit PUnit :=
  Get String
  :<|> ("root" :> Get String)
  :<|> (Capture "x" String :> Get String)
  :<|> (CaptureAll "rest" String :> Get String)
  :<|> ("a" :> "a" :> Get String)
  :<|> ("a" :> "a" :> Post String)
  :<|> nonTerminalEp

/-- Compiled prefix trie for `overlapApi`. -/
def overlapTrie : RouteTrie overlapApi :=
  RouteTrie.compile overlapApi

/-- Two-state door protocol for stateful trie routing parity checks. -/
inductive DoorState where
  /-- Door is locked. -/
  | locked
  /-- Door is open. -/
  | open
  deriving DecidableEq, Repr

abbrev doorApi : ApiSpec DoorState :=
  ApiSpec.when (when% | .locked) (.ep <|
    "door" :> "unlock" :> Post String |>.consume fun _ _ ↦ .open)
  :<|> ApiSpec.when (when% | .open) (.ep <|
    "door" :> "lock" :> Post String |>.consume fun _ _ ↦ .locked)
  :<|> ApiSpec.when (when% | .open) (.ep <|
    "door" :> "peek" :> Get String |>.consume fun _ _ ↦ .open)

def doorTrie : RouteTrie doorApi :=
  RouteTrie.compile doorApi

-- Formal theorem instantiations
example (req : HttpRequest HttpBody) :
    richTrie.matchRequestAt PUnit.unit req = richApi.matchRequestAt PUnit.unit req :=
  RouteTrie.matchRequestAt_compile_eq richApi PUnit.unit req

example (req : HttpRequest HttpBody) :
    richTrie.routeHintIgnoringGuards req = richApi.routeHintIgnoringGuards req :=
  RouteTrie.routeHintIgnoringGuards_compile_eq richApi req

example (segs : List String) :
    (richTrie.trie.lookupSorted segs).filterMap (richTrie.routes[·]?) =
      richApi.compiledRoutes.filter fun r ↦ PathPattern.matchesPath r.pathPattern segs :=
  RouteTrie.candidates_eq_filter richApi segs

example (req : richApi.toPFunctor.A) :
    richTrie.matchRequestAt PUnit.unit (richApi.encodeRequestAt PUnit.unit req) = .ok req :=
  RouteTrie.matchRequestAt_compile_encodeRequestAt richApi richApi_lawful PUnit.unit richApi_wf req

example : (routerMiddleware richApi).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  routerMiddleware_withinCharge richApi

example : (fallibleRouterMiddleware richApi).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  fallibleRouterMiddleware_withinCharge richApi

example (srv : Handler Id richApi.toPFunctor) (req : richApi.toPFunctor.A) :
    ((clientCodecMiddleware richApi).andThen (routerMiddleware richApi)).wrap srv req =
      Except.ok <$> srv req :=
  clientCodecMiddleware_wrap_routerMiddleware richApi richApi_lawful richApi_wf srv req

example (srv : Handler Id (richApi.toPFunctor.withExcept HttpError)) (req : richApi.toPFunctor.A)
    (val : richApi.toPFunctor.B req) (hok : srv req = pure (.ok val)) :
    ((clientCodecMiddleware richApi).andThen (fallibleRouterMiddleware richApi)).wrap srv req =
      pure (.ok val) :=
  clientCodecMiddleware_wrap_fallibleRouterMiddleware_ok
    richApi richApi_lawful richApi_wf srv req val hok

private abbrev miniApi : ApiSpec PUnit PUnit :=
  ("ping" :> Get String) :<|> ("fail" :> Get String)

private theorem miniApi_lawful : miniApi.Lawful := by api_lawful
private theorem miniApi_wf : miniApi.wellFormedAt PUnit.unit = true := by decide

example (srv : Handler Id miniApi.toPFunctor) (req : miniApi.toPFunctor.A) :
    ((clientCodecMiddleware miniApi).andThen (routerMiddleware miniApi)).wrap srv req =
      Except.ok <$> srv req :=
  clientCodecMiddleware_wrap_routerMiddleware miniApi miniApi_lawful miniApi_wf srv req

private def miniSrv : Handler Id (HttpWire HttpBody) :=
  (routerMiddleware miniApi).wrap ⟨fun | .inl _ => "pong" | .inr _ => "should-not-fail"⟩

private def miniExceptSrv : Handler Id (HttpWire HttpBody) :=
  (fallibleRouterMiddleware miniApi).wrap ⟨fun
    | .inl _ => .ok "ok-pong"
    | .inr _ => .error (HttpError.forbidden "denied")⟩

private structure TrieGroup where
  ping : Endpoint := "ping" :> Get String
  echo : Endpoint := "echo" :> Body String :> Post String
  deriving RouteGroup

private abbrev trieGroup : TrieGroup := {}

private def trieGroupHandlers : RouteGroup.Server Id trieGroup :=
  { ping := "pong"
    echo := fun s ↦ s }

private def trieGroupExceptHandlers : RouteGroup.FallibleServer Id trieGroup :=
  { ping := pure "pong"
    echo := fun _ ↦ throw (HttpError.badRequest "nope") }

private def trieGroupSrv : Handler Id (HttpWire HttpBody) :=
  RouteGroup.toWireHandler trieGroupHandlers

private def trieGroupExceptSrv : Handler Id (HttpWire HttpBody) :=
  RouteGroup.toFallibleWireHandler trieGroupExceptHandlers

private def richReqs : List (HttpRequest HttpBody) :=
  [ ⟨.get, ["health"], [], [], .empty, none⟩
  , ⟨.get, ["version"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "users"], [], [], .empty, none⟩
  , ⟨.post, ["api", "v1", "users"], [], [], .json (.str "alice"), none⟩
  , ⟨.get, ["api", "v2", "users"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v2", "status"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "users", "42"], [], [], .empty, none⟩
  , ⟨.put, ["api", "v1", "users", "42"], [], [], .json (.str "bob"), none⟩
  , ⟨.delete, ["api", "v1", "users", "42"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "users", "42", "profile"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "users", "42", "roles"], [("active", some "true")], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "items"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "items", "7"], [], [], .empty, none⟩
  , ⟨.post, ["api", "v1", "items", "7", "archive"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "files"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "files", "a", "b", "c.txt"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "users", "not-a-nat"], [], [], .empty, none⟩
  , ⟨.put, ["api", "v1", "users", "not-a-nat"], [], [], .json (.str "bob"), none⟩
  , ⟨.delete, ["api", "v1", "users", "not-a-nat"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "search"], [], [], .empty, none⟩
  , ⟨.post, ["api", "v1", "users"], [], [], .empty, none⟩
  , ⟨.get, [], [], [], .empty, none⟩
  , ⟨.get, ["api", "v3", "users"], [], [], .empty, none⟩
  , ⟨.get, ["api", "v1", "users", "1", "unknown"], [], [], .empty, none⟩
  , ⟨.patch, ["api", "v1", "users", "42"], [], [], .empty, none⟩
  , ⟨.delete, ["health"], [], [], .empty, none⟩
  , ⟨.post, ["api", "v1", "items"], [], [], .empty, none⟩ ]

private def richAndOverlapSpec : Spec :=
  describe "Rich and overlapping tries" do
    it "matches linear routing across all 16 richApi routes and errors" do
      shouldBe richApi.endpoints.length 16
      for req in richReqs do
        expect (checkParity richApi richTrie PUnit.unit req)
      expect (match richTrie.matchRequestAt PUnit.unit
          ⟨.patch, ["api", "v1", "users", "42"], [], [], .empty, none⟩ with
        | .methodNotAllowed ms =>
          ms.contains .get && ms.contains .put && ms.contains .delete && ms.length == 3
        | _ => false)
      expect (match richTrie.matchRequestAt PUnit.unit
          ⟨.put, ["api", "v1", "users", "oops"], [], [], .json (.str "bob"), none⟩ with
        | .badRequest _ => true | _ => false)
    it "matches linear routing on overlaps, ignores non-terminal catch-all, dedups Allow" do
      let overlapReqs : List (HttpRequest HttpBody) :=
        [ ⟨.get, [], [], [], .empty, none⟩, ⟨.post, [], [], [], .empty, none⟩
        , ⟨.get, ["root"], [], [], .empty, none⟩, ⟨.get, ["other"], [], [], .empty, none⟩
        , ⟨.post, ["root"], [], [], .empty, none⟩, ⟨.get, ["a", "a"], [], [], .empty, none⟩
        , ⟨.patch, ["a", "a"], [], [], .empty, none⟩ ]
      for req in overlapReqs do
        expect (checkParity overlapApi overlapTrie PUnit.unit req)
      expect (match nonTerminalEp.matchRequest ⟨.get, ["x", "tail"], [], [], .empty, none⟩ with
        | .notFound => true | _ => false)
      expect (match (RouteTrie.compile (.ep nonTerminalEp)).matchRequestAt PUnit.unit
          ⟨.get, ["x", "tail"], [], [], .empty, none⟩ with
        | .notFound => true | _ => false)
      expect (match (overlapTrie.matchRequestAt PUnit.unit
          ⟨.delete, ["root"], [], [], .empty, none⟩).toExcept with
        | .error (.methodNotAllowed ms) => ms == [.get] | _ => false)

private def statefulAndServerSpec : Spec :=
  describe "Stateful trie and compiled HTTP servers" do
    it "matches linear routing across DoorState transitions" do
      let cases : List (DoorState × HttpRequest HttpBody) :=
        [ (.locked, ⟨.post, ["door", "unlock"], [], [], .empty, none⟩)
        , (.locked, ⟨.get, ["door", "peek"], [], [], .empty, none⟩)
        , (.locked, ⟨.get, ["door", "unlock"], [], [], .empty, none⟩)
        , (.open, ⟨.get, ["door", "peek"], [], [], .empty, none⟩)
        , (.open, ⟨.post, ["door", "unlock"], [], [], .empty, none⟩)
        , (.open, ⟨.delete, ["door", "peek"], [], [], .empty, none⟩) ]
      for (st, req) in cases do
        expect (checkParity doorApi doorTrie st req)
    it "dispatches routerMiddleware, fallibleRouterMiddleware, and RouteGroup servers" do
      let rPing := miniSrv ⟨.get, ["ping"], [], [], .empty, none⟩
      expect (rPing.status.toCode == 200 && rPing.body == .json (.str "pong"))
      shouldBe (miniSrv ⟨.get, ["missing"], [], [], .empty, none⟩).status.toCode 404
      let r405 := miniSrv ⟨.post, ["ping"], [], [], .empty, none⟩
      expect (r405.status.toCode == 405 && lookupHeader r405.headers "allow" == some "GET")
      let rePing := miniExceptSrv ⟨.get, ["ping"], [], [], .empty, none⟩
      expect (rePing.status.toCode == 200 && rePing.body == .json (.str "ok-pong"))
      shouldBe (miniExceptSrv ⟨.get, ["fail"], [], [], .empty, none⟩).status.toCode 403
      shouldBe (miniExceptSrv ⟨.get, ["missing"], [], [], .empty, none⟩).status.toCode 404
      shouldBe (miniExceptSrv ⟨.post, ["ping"], [], [], .empty, none⟩).status.toCode 405
      shouldBe (trieGroupSrv ⟨.get, ["ping"], [], [], .empty, none⟩).body (.json (.str "pong"))
      shouldBe (trieGroupSrv ⟨.post, ["echo"], [], [], .json (.str "hi"), none⟩).body
        (.json (.str "hi"))
      shouldBe (trieGroupExceptSrv ⟨.get, ["ping"], [], [], .empty, none⟩).status.toCode 200
      shouldBe (trieGroupExceptSrv ⟨.post, ["echo"], [], [], .json (.str "hi"), none⟩).status.toCode
        400

/-- `LSpec` suite for `PolyFunServer.Api.TrieRouter`. -/
def spec : Spec :=
  describe "TrieRouter" do
    richAndOverlapSpec
    statefulAndServerSpec

end PolyFunServer.ApiTest.TrieRouter
