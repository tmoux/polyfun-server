import LSpec
import PolyFunServer.Api

/-!
# Tests for `routes`/`service` DSL, `PolicyMatcher`, `VerifiedApi`/`VerifiedService`, and `Derive`

Exercises:
1. `routes` for stateless, stateful `.borrow`, stateful transitions (`when`+`consumeOnOk`,
   `guard`+`consume`, `guard`+`spawnOnOk`, `guard` borrow-only), two-index `(S_in -> S_out)`,
   `refine`, `summary`, `tag`, `rateCost`, `noRateLimit`, `mount` (`at`, `| borrow`, `| focus`,
   `| focusTransition`), nested `group` with inferred state, `Name.verified`, and `private routes`.
2. `service` for dual-API, inline flat dual, stateless, and session-only `VerifiedService`.
3. `RouteGroup.Policies`, `PolicyMatcher.compile`, `PolicyMatcher.compilePair`, `lookup`, and
   instantiations of `mem_entries_of_lookup_eq_some` and `lookup_ofEntries_eq_some_of_disjoint`.
4. `deriving RouteGroup` with parameter literally named `v : Type` (`vId` collision test),
   plus `when%`/`prism%` on partial and exhaustive state types with zero warnings.
5. `#guard_msgs` negative tests for `api_wf`, `api_disjoint`, `api_borrow_safe`,
   `deriving RouteGroup` on a `Prop` field, and duplicate `routes` modifiers.
-/

namespace PolyFunServer.ApiTest.Syntax

open LSpec PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

/-! ## Shared test state and error types -/

/-- Test session state for `routes` / `service` / `when%` / `prism%` tests. -/
inductive SvcState where
  /-- Unauthenticated caller. -/
  | anon
  /-- Authenticated caller owning `uid`. -/
  | active (uid : String)
  /-- Locked session for `uid`. -/
  | locked (uid : String)
  /-- Closed terminal state. -/
  | closed
  deriving DecidableEq, Repr, Wire

/-- Minimal error type for fallible endpoint tests. -/
inductive SvcErr where
  /-- Bad input or credentials. -/
  | denied
  deriving DecidableEq, Repr, Wire

instance : ErrorStatus SvcErr where
  toStatus | .denied => .forbidden

/-- Composite prism using `prism%` (partial match). -/
abbrev authedUser : SvcState → Option String :=
  prism% | .active u | .locked u => u

/-- Plain boolean predicate verifying `| when predFn` fallback works cleanly. -/
def isAnonState : SvcState → Bool | .anon => true | _ => false

/-- Exhaustive `when%` matching every constructor (must emit zero warnings). -/
abbrev anyState : SvcState → Bool :=
  when% | .anon | .active _ | .locked _ | .closed

/-- Exhaustive `prism%` matching every constructor (must emit zero warnings). -/
abbrev stateTag : SvcState → Option String :=
  prism%
    | .anon => "anon"
    | .active u => u
    | .locked u => u
    | .closed => "closed"

/-! ## Declarative `routes` (stateless, stateful, two-index, private, mounts) -/

/-- Public routes declared via `routes` using slash-delimited path literals. -/
routes PubRoutes where
  /-- Liveness probe. -/
  health : GET "/health" => PlainText
    | noRateLimit
  /-- Root route exercising `"/"`. -/
  root : GET "/" => PlainText
    | tag "meta"
  /-- Multi-segment static path literal. -/
  keys : GET "/auth/public-keys" => String
    | tag "auth"
    | tag "public"
  /-- Echo endpoint with query and header extractors. -/
  echo : POST "echo" [Query "tag" (Option String), Body String] => Created String
    | summary "Echo payload"
    | rateCost 5

/-- Authenticated item routes operating directly on `uid : String`. -/
routes ItemRoutes (String) where
  /-- List items. -/
  list : GET => List String
  /-- Fetch a single item by ID, refined to be non-empty. -/
  get : GET :id : Nat => String
    | refine fun _ _ s ↦ !s.isEmpty
    | summary "Fetch item"
  /-- Delete an item. -/
  del : DELETE :id : Nat => NoContent

/-- Stateful auth and lifecycle routes exercising all transition modifiers. -/
routes AuthRoutes (SvcState) where
  login : POST "login" [Body String] => Except SvcErr String
    | when .anon
    | consumeOnOk fun _ u ↦ .active u
  lock : POST "lock" => NoContent
    | when .active u => u
    | consume fun u _ ↦ .locked u
  child : POST "child" => Except SvcErr String
    | when .active u => u
    | spawnOnOk fun _ u ↦ .active u
  whoami : GET "whoami" => String
    | when .active u | .locked u => u
  logout : POST "logout" => NoContent
    | when .active u | .locked u => u
    | consume fun _ _ ↦ .closed

/-- Two-index sub-protocol handing off from `Nat` to `String`. -/
routes HandoffRoutes (Nat -> String) where
  advance : POST "next" [Body String] => String
    | consume fun n s ↦ s!"{n}:{s}"

/-- Mounted composite session routes with slash-delimited mount prefix. -/
routes AppRoutes (SvcState) where
  mount auth at "/auth" => AuthRoutes
  mount items at "/v1/items" | borrow (prism% | .active u => u) => ItemRoutes

/-- Borrow-only mounted session routes for `VerifiedService.allBorrow`. -/
routes BorrowOnlyRoutes (SvcState) where
  mount items at "/items" | borrow (prism% | .active u => u) => ItemRoutes

/-- Nested inline `group` with inferred child state type and `| when predFn`. -/
routes NestedDslRoutes (SvcState) where
  ping : POST "ping" => Except SvcErr NoContent
    | when isAnonState
    | consumeOnOk fun _ _ ↦ .closed
  wild : POST "wild" => NoContent
    | when _
    | consume fun _ _ ↦ .closed
  group notes at "/notes" | when .active u => u where
    read : GET :id : Nat => String
    group info at "/meta" where
      ver : GET "v" => Nat
  group multi at "/multi" | when .active _ | .closed => () where
    len : GET => Nat
  fork : POST "fork" => Except SvcErr String
    | when .active u => u
    | spawnOnOk fun u _ ↦ .active u
  drop : POST "drop" => Except SvcErr NoContent
    | when .active u => u
    | consumeOnOk fun _ _ ↦ .closed

/-- Focused unlawful sub-group test (transition-only inner route). -/
routes LockOnly (SvcState) where
  close : POST "close" => NoContent
    | consume fun _ _ ↦ .closed

routes FocusedWrap (SvcState) where
  mount closer at "sys" | focusTransition (fun s ↦ some s) (fun _ s' ↦ s') => LockOnly

private routes SecretRoutes where
  ping : GET "ping" => PlainText

example : VerifiedApi PUnit PUnit := PubRoutes.verified
example : VerifiedApi SvcState SvcState := NestedDslRoutes.verified

/-! ## `service` declarations (`VerifiedService`) -/

/-- Dual-API verified service combining `PubRoutes` and `AppRoutes`. -/
service AppService (SvcState, .anon) where
  | public  := PubRoutes.routes
  | session := AppRoutes.routes

/-- Stateless verified service (omits `| session`). -/
service HealthService where
  | public := PubRoutes.routes

/-- Session-only borrow-only verified service (omits `| public`). -/
service BorrowOnlyService (SvcState, .anon) where
  | session := BorrowOnlyRoutes.routes

/-- Stateless inline `service` with flat `Server` and `Policies`. -/
service InlinePubService where
  ping : GET "ping" => PlainText
    | noRateLimit
  info : GET "info" => String

/-- Session-only inline `service` with flat `Server`. -/
service InlineSessService (SvcState, .anon) where
  enter : POST "enter" => NoContent
    | when .anon
    | consume fun _ _ ↦ .closed

/-- Dual inline `service` with flat `Server` and `Policies`. -/
service InlineDualService (SvcState, .anon) where
  public where
    status : GET "status" => PlainText
      | noRateLimit
  session where
    whoami : GET "me" => String
      | when .active u => u

def inlinePubSrv : InlinePubService.Server IO :=
  { ping := pure "ok", info := pure "v1" }

def inlineSessSrv : InlineSessService.Server IO :=
  { enter := pure () }

def inlineDualSrv : InlineDualService.Server IO :=
  { status := pure "up", whoami := fun u ↦ pure u }

def inlineDualPol : InlineDualService.Policies Nat :=
  { status := 0, whoami := 3 }

example : AppService.Policies Nat := default
example : InlineDualService.Policies Nat := default
example : InlinePubService.Policies Nat := default
example : InlineSessService.Policies Nat := default
example : RouteGroup.Policies Nat PubRoutes.routes := default
example := InlineDualService.publicServer inlineDualSrv
example := InlineDualService.sessionServer inlineDualSrv

example : Protocol.{0, 0, 0} SvcState := AppService.protocol
example : ∀ s r, BorrowOnlyService.protocol.usage s r = .borrow := BorrowOnlyService.allBorrow
example : AppService.publicVerified.api.Lawful := inferInstance
example : AppService.sessionVerified.api.Lawful := inferInstance

def pubHandlers : RouteGroup.Server Id PubRoutes.routes :=
  { health := (PlainText.mk "ok" : Id PlainText)
    root := (PlainText.mk "root" : Id PlainText)
    keys := ("keys" : Id String)
    echo := fun _ body ↦ (body : Id String) }

def pubHandlersIO : RouteGroup.Server IO PubRoutes.routes :=
  { health := return "ok"
    root := return "root"
    keys := return "keys"
    echo := fun _ body ↦ pure body }

def authHandlersIO : RouteGroup.Server IO AuthRoutes.routes :=
  { login := fun _ ↦ pure (.ok "alice")
    lock := fun _ ↦ pure ()
    child := fun u ↦ return .ok u
    whoami := fun u ↦ pure u
    logout := fun _ ↦ pure () }

def appHandlersIO : AppService.Server IO :=
  { pub := pubHandlersIO
    session :=
      { auth := authHandlersIO
        items :=
          { list := fun _ ↦ pure []
            get := fun _ _ ↦ pure ⟨"item", rfl⟩
            del := fun _ _ ↦ pure () } } }

example (req : PubRoutes.api.toPFunctor.A) :
    ((clientCodecMiddleware PubRoutes.api).andThen (routerMiddleware PubRoutes.api)).wrap
      (RouteGroup.toPFunctorHandler pubHandlers) req =
      Except.ok <$> RouteGroup.toPFunctorHandler pubHandlers req :=
  AppService.publicVerified.roundTrip (RouteGroup.toPFunctorHandler pubHandlers) req

/-! ## `PolicyMatcher` and `VerifiedService.Policies` -/

def pubCosts : RouteGroup.Policies Nat PubRoutes.routes :=
  { health := 0, root := 0, keys := 1, echo := 5 }

def appCosts : RouteGroup.Policies Nat AppRoutes.routes :=
  { auth := { login := 10, lock := 1, child := 3, whoami := 1, logout := 1 }
    items := { list := 1, get := 2, del := 4 } }

def appPolicies : AppService.Policies Nat :=
  { pub := pubCosts, session := appCosts }

def combinedMatcher : PolicyMatcher Nat := AppService.policyMatcher appPolicies

def pubMatcher : PolicyMatcher Nat := RouteGroup.toPolicyMatcher pubCosts

example (req : HttpRequest Unit) (p : Nat) (h : combinedMatcher.lookup req = some p) :
    ∃ e ∈ combinedMatcher.entries.toList,
      e.2 = p ∧ req.method = e.1.1 ∧ PathPattern.matchesPath e.1.2 req.path = true :=
  combinedMatcher.mem_entries_of_lookup_eq_some req p h

example :
    (PolicyMatcher.ofEntries [((.get, [.lit "a"]), 1), ((.post, [.lit "a"]), 2)]).lookup
      (⟨.get, ["a"], [], [], (), none⟩ : HttpRequest Unit) = some 1 :=
  PolicyMatcher.lookup_ofEntries_eq_some_of_disjoint
    [((.get, [.lit "a"]), 1), ((.post, [.lit "a"]), 2)]
    ⟨.get, ["a"], [], [], (), none⟩ 0 (by decide) ⟨rfl, rfl⟩
    (fun j hj hne ↦ by
      match j, hj, hne with
      | 0, _, h => exact absurd rfl h
      | 1, _, _ => rfl
      | _ + 2, hj, _ => simp at hj)

/-! ## `deriving RouteGroup` universe-name collision check (`v : Type`) -/

structure ParamNamedV (v : Type) [WireCodec v] [LawfulWireCodec v] : Type 1 where
  getV : Endpoint := "v" :> Get v
  deriving RouteGroup

/-! ## Diagnostic tactic and derive negative tests -/

def dupApi : ApiSpec :=
  ("dup" :> Get String) :<|> ("dup" :> Get Nat)

/--
error: api_wf failed:
  - route collision: GET /dup overlaps with GET /dup
-/
#guard_msgs in
example : dupApi.wellFormedAt PUnit.unit = true := by
  dsimp only [dupApi]
  api_wf

def badCatchAllApi : ApiSpec :=
  .ep (CaptureAll "rest" String :> "tail" :> Get String)

/--
error: api_wf failed:
  - GET /*rest/tail: catch-all segment must appear only in final position
-/
#guard_msgs in
example : badCatchAllApi.wellFormedAt PUnit.unit = true := by
  dsimp only [badCatchAllApi]
  api_wf

def badSlotApi : ApiSpec :=
  .ep (Header "X-A" String :> Header "x-a" String :> Get String)

/--
error: api_wf failed:
  - GET /: conflicting request slots
    PolyFunServer.Api.RequestSlot.header "x-a" and PolyFunServer.Api.RequestSlot.header "x-a"
-/
#guard_msgs in
example : badSlotApi.wellFormedAt PUnit.unit = true := by
  dsimp only [badSlotApi]
  api_wf

def clashLeft : ApiSpec := .ep ("shared" :> Get String)
def clashRight : ApiSpec := .ep ("shared" :> Get Nat)

/--
error: api_disjoint failed:
  - cross-API collision: GET /shared overlaps with GET /shared
-/
#guard_msgs in
example : clashLeft.disjointWith clashRight = true := by
  dsimp only [clashLeft, clashRight]
  api_disjoint

def unsafeBorrowApi : ApiSpec SvcState :=
  ApiSpec.focusTransition (fun s ↦ some s) (fun _ s' ↦ s') (.ep ("oops" :> Get String))

/--
error: api_borrow_safe failed:
  - GET /oops: `.borrow` endpoint inside unlawful `ApiSpec.focusTransition`
    (use `focusBorrow` / `focus` or make it `.consume` / `.spawn`)
-/
#guard_msgs in
example : unsafeBorrowApi.borrowSafe = true := by
  dsimp only [unsafeBorrowApi]
  api_borrow_safe

/--
error: deriving RouteGroup: field 'bad' of type 'True' does not live in `Type 1`
  (expected `Endpoint`, `ApiSpec`, or `RouteGroup`)
-/
#guard_msgs in
structure BadPropGroup : Type 1 where
  bad : True := trivial
  deriving RouteGroup

/--
error: duplicate `summary` modifier on route
-/
#guard_msgs in
routes DupModRoutes where
  x : GET "x" => String
    | summary "one"
    | summary "two"

/-! ## Additional regression tests (visibility docs, empty routes, optics, diagnostics) -/

/-- Private documented route group. -/
private routes SecretDocRoutes where
  /-- Secret ping endpoint. -/
  ping : GET "secret" => PlainText

/-- Private documented service. -/
private service SecretService where
  | public := SecretDocRoutes.routes

/-- Empty stateless route group. -/
routes EmptyPub where

/-- Empty stateful route group preserving its state index. -/
routes EmptyState (SvcState) where

/-- Empty two-index route group preserving both state indices. -/
routes EmptyHandoff (Nat -> String) where

private routes PrivateEmptyState (SvcState) where

example : ApiSpec PUnit PUnit := EmptyPub.api
example : ApiSpec SvcState SvcState := EmptyState.api
example : ApiSpec Nat String := EmptyHandoff.api
example : ApiSpec SvcState SvcState := PrivateEmptyState.api

/-- Lawful optic mount test (`| focus`). -/
routes OpticWrap (SvcState × Nat) where
  mount auth at "auth"
    | focus (fun p ↦ some p.1) (fun p s' ↦ (s', p.2)) (fun _ _ h ↦ by cases h; rfl) =>
    AuthRoutes

/-- Route group declared with an explicit `_root_` prefix. -/
routes _root_.PolyFunServerApiRootTest where
  /-- Root ping endpoint. -/
  ping : GET "root-ping" => PlainText

/-- Primary-first fallback via `PolicyMatcher.lookupOrElse` on overlapping patterns. -/
def primaryMatcher : PolicyMatcher Nat :=
  PolicyMatcher.ofEntries [((.get, [.capture "id"]), 100)]
def fallbackMatcher : PolicyMatcher Nat :=
  PolicyMatcher.ofEntries [((.get, [.lit "fixed"]), 1)]

def badPrefixApi : ApiSpec :=
  ApiSpec.prefixPath ["a/b"] (.ep ("c" :> Get String))

/--
error: api_wf failed:
  - GET /a/b/c: invalid literal segment "a/b" (contains '/')
-/
#guard_msgs in
example : badPrefixApi.wellFormedAt PUnit.unit = true := by
  dsimp only [badPrefixApi]
  api_wf

def catSeg : String := "a" ++ "b"
def catDupApi : ApiSpec :=
  .alt (.ep (catSeg :> Get String)) (.ep ("ab" :> Get Nat))

/--
error: api_wf failed:
  - route collision: GET /ab overlaps with GET /ab
-/
#guard_msgs in
example : catDupApi.wellFormedAt PUnit.unit = true := by
  dsimp only [catDupApi]
  api_wf

/--
error: `| when` / `| guard` requires an endomorphic `routes Name (S)`
-/
#guard_msgs in
routes BadHandoffGuard (Nat -> String) where
  step : POST "step" => String
    | guard (fun _ ↦ some 0)

/--
error: route name `api` collides with generated declaration `BadFieldName.api`
-/
#guard_msgs in
routes BadFieldName where
  api : GET "r" => String

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let checkDoc (nm : Name) (isPriv : Bool) (expected : String) : CommandElabM Unit := do
    let full := if isPriv then mkPrivateName env nm else nm
    let got ← findDocString? env full
    if got != some expected then
      throwError "expected doc {repr expected} on {full}, got {repr got}"
  checkDoc `PolyFunServer.ApiTest.Syntax.SecretDocRoutes true "Private documented route group."
  checkDoc `PolyFunServer.ApiTest.Syntax.SecretService true "Private documented service."
  checkDoc `PolyFunServerApiRootTest false "Route group declared with an explicit `_root_` prefix."
  checkDoc `PolyFunServerApiRootTest.ping false "Root ping endpoint."

section UniverseV
universe v

/-- Empty route group compiled while `universe v` is already in scope. -/
routes EmptyWithUnivV (SvcState) where

/-- Non-empty route group derived while `universe v` is already in scope. -/
structure GroupWithUnivV : Type 1 where
  ping : Endpoint := "ping" :> Get PlainText
  deriving RouteGroup

example : ApiSpec SvcState SvcState := EmptyWithUnivV.api
example : ApiSpec PUnit PUnit := HasApiSpec.toApiSpec ({} : GroupWithUnivV)

end UniverseV

/--
error: invalid path literal "a//b": empty path segment
-/
#guard_msgs in
routes BadEmptySegRoutes where
  bad : GET "a//b" => String

private inductive CohesiveErr where
  | notFound
  | invalidCredentials
  | versionConflict
  | invalidInput (msg : String)
  deriving DecidableEq, Repr, Wire, ErrorStatus

private routes SubItemsRoutes (String) where
  list : GET => String

private service CohesiveSvc (SvcState, .anon) where
  /-- Service health check. -/
  public health : GET "health" => PlainText | noRateLimit
  group auth at "auth" where
    login : POST "login" => Except CohesiveErr PlainText
      | when .anon
      | consumeOnOk fun r ↦ .active r.text
    logout : POST "logout" => NoContent
      | when .active _ | .locked _
      | consume .closed
  mount items at "items" | when .active u => u => SubItemsRoutes
  ping : GET "ping" => PlainText
    | when .active _ | .locked _
  touch : POST "touch" / :id : Nat => PlainText
    | when .active _
    | consumeWithParams fun id r ↦ .locked s!"{id}:{r.text}"

/--
error: could not synthesize default value for parameter 'hwf' using tactics
---
error: api_wf failed:
  - route collision: GET /items overlaps with GET /items
-/
#guard_msgs in
routes CollidingStatelessRoutes where
  a : GET "items" => String
  b : GET "items" => Nat

private def policyMatcherSpec : Spec :=
  it "matches policies with PolicyMatcher and lookupOrElse" do
    shouldBe (combinedMatcher.lookup
      (⟨.get, ["health"], [], [], (), none⟩ : HttpRequest Unit)) (some 0)
    shouldBe (combinedMatcher.lookup
      (⟨.post, ["echo"], [], [], "hi", none⟩ : HttpRequest String)) (some 5)
    shouldBe (combinedMatcher.lookup
      (⟨.post, ["auth", "login"], [], [], (), none⟩ : HttpRequest Unit)) (some 10)
    shouldBe (combinedMatcher.lookup
      (⟨.delete, ["v1", "items", "42"], [], [], (), none⟩ : HttpRequest Unit)) (some 4)
    shouldBe (combinedMatcher.lookup
      (⟨.get, ["unknown"], [], [], (), none⟩ : HttpRequest Unit)) none
    shouldBe (pubMatcher.lookup
      (⟨.get, ["health"], [], [], (), none⟩ : HttpRequest Unit)) (some 0)
    shouldBe (primaryMatcher.lookupOrElse fallbackMatcher
      (⟨.get, ["fixed"], [], [], (), none⟩ : HttpRequest Unit)) (some 100)
    shouldBe ((PolicyMatcher.ofEntries
      [((.get, [.capture "id"]), 100), ((.get, [.lit "fixed"]), 1)]).lookup
      (⟨.get, ["fixed"], [], [], (), none⟩ : HttpRequest Unit)) (some 1)
    let mm := AppService.metaRateMatcher (tagCosts := [("auth", .units 7), ("meta", .units 2)])
    shouldBe (mm.lookup (⟨.get, ["health"], [], [], (), none⟩ : HttpRequest Unit)) (some .exempt)
    shouldBe (mm.lookup (⟨.get, [], [], [], (), none⟩ : HttpRequest Unit)) (some (.units 2))
    shouldBe (mm.lookup (⟨.get, ["auth", "public-keys"], [], [], (), none⟩ : HttpRequest Unit))
      (some (.units 7))
    shouldBe (mm.lookup (⟨.post, ["echo"], [], [], (), none⟩ : HttpRequest Unit)) (some (.units 5))
    shouldBe InlineDualService.describe.length 2
    shouldBe InlinePubService.describe.length 2
    shouldBe InlineSessService.describe.length 1
    shouldBe NestedDslRoutes.verified.describe.length 7
    shouldBe (inlineDualPol.status, inlineDualPol.whoami) (0, 3)
    let idm := InlineDualService.policyMatcher inlineDualPol
    shouldBe (idm.lookup (⟨.get, ["status"], [], [], (), none⟩ : HttpRequest Unit)) (some 0)
    shouldBe (idm.lookup (⟨.get, ["me"], [], [], (), none⟩ : HttpRequest Unit)) (some 3)

private def cohesiveDslSpec : Spec :=
  it "supports deriving ErrorStatus, PUnit-elided when, and cohesive services" do
    shouldBe (ErrorStatus.toStatus CohesiveErr.notFound) .notFound
    shouldBe (ErrorStatus.toStatus CohesiveErr.invalidCredentials) .unauthorized
    shouldBe (ErrorStatus.toStatus CohesiveErr.versionConflict) .conflict
    shouldBe (ErrorStatus.toStatus (CohesiveErr.invalidInput "x")) .badRequest
    shouldBe CohesiveSvc.describe.length 6
    let _ : CohesiveSvc.Server Id :=
      { health := ⟨"ok"⟩
        auth := { login := .ok ⟨"alice"⟩, logout := () }
        items := { list := fun u ↦ u }
        ping := ⟨"pong"⟩
        touch := fun _ ↦ ⟨"touched"⟩ }
    expect ((RouteTrie.compile CohesiveSvc.sessionApi).matchRequestAt (.active "alice")
      ⟨.get, ["ping"], [], [], .empty, none⟩ |>.toExcept.isOk)

/-- `LSpec` suite for `routes`/`service` DSL, `PolicyMatcher`, and guards. -/
def spec : Spec :=
  describe "Syntax" do
    it "evaluates when% and prism% guards" do
      shouldBe (authedUser (.active "a")) (some "a")
      shouldBe (authedUser (.locked "b")) (some "b")
      shouldBe (authedUser .anon) none
      shouldBe (anyState .closed) true
      shouldBe (stateTag .anon) (some "anon")
    it "compiles service specs, descriptions, and trie routing" do
      shouldBe AppService.describe.length 12
      shouldBe HealthService.describe.length 4
      expect ((RouteTrie.compile AppService.sessionApi).matchRequestAt (.active "alice")
        ⟨.get, ["v1", "items", "7"], [], [], .empty, none⟩ |>.toExcept.isOk)
      expect ((RouteTrie.compile AppService.publicApi).matchRequestAt PUnit.unit
        ⟨.get, [], [], [], .empty, none⟩ |>.toExcept.isOk)
      expect ((RouteTrie.compile AppService.publicApi).matchRequestAt PUnit.unit
        ⟨.get, ["auth", "public-keys"], [], [], .empty, none⟩ |>.toExcept.isOk)
      shouldBe (HasApiSpec.toApiSpec ({} : ParamNamedV String)).describe.length 1
      expect OpticWrap.api.borrowSafe
      shouldBe PolyFunServerApiRootTest.api.describe.length 1
    policyMatcherSpec
    cohesiveDslSpec

/--
error: `session` clause requires a stateful `service Name (S, init)` header
-/
#guard_msgs in
service BadStatelessSession where
  session where
    x : GET "x" => String

/--
error: cannot mix direct routes with `public`/`session` clauses in `service`
-/
#guard_msgs in
service BadMixedService where
  public where
    a : GET "a" => String
  b : GET "b" => String

private structure ParamNamedP (P : Type) [WireCodec P] [LawfulWireCodec P] : Type 1 where
  getP : Endpoint := "p" :> Get P
  deriving RouteGroup

end PolyFunServer.ApiTest.Syntax

namespace PolyFunServer.ApiTest.DslOnly
open PolyFunServer.Api
open scoped PolyFunServer.Api.DSL

private abbrev dslOnlyApi : ApiSpec :=
  ("ping" :> Get PlainText) :<|> ("pong" :> Get PlainText)

example : dslOnlyApi.endpoints.length = 2 := rfl

end PolyFunServer.ApiTest.DslOnly
