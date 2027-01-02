module

public meta import Lean
public meta import PolyFunServer.Api.Soundness.Route
public import PolyFunServer.Api.Soundness.Middleware
public import PolyFunServer.Api.Group
public import PolyFunServer.Api.TrieRouter
public import PolyFunServer.Api.Policy

/-!
# Verified API bundles, `VerifiedService`, and diagnostic verification tactics

Bundles API specifications with their kernel-checked lawfulness, well-formedness, disjointness,
and borrow-safety proofs so applications never need separate proof boilerplate files:

* `api_wf`, `api_disjoint`, `api_borrow_safe`: tactics trying the kernel fast path (`decide` /
  `wellFormedAt_of_globallyWellFormed`) and printing precise bulleted diagnostics on failure.
* `VerifiedApi`: bundles an `ApiSpec S_in S_out` with `lawful`, `wf`, and `borrowSafe`.
* `VerifiedServiceSpec` / `VerifiedService`: bundles `init`, `publicApi`, and `sessionApi`
  with all soundness proofs discharged automatically.
-/

@[expose] public section

namespace PolyFunServer.Api

universe v

open PFunctor PolyFunServer.Core

/-- Discharge `api.wellFormedAt s = true` or `∀ s, api.wellFormedAt s = true` via kernel
decidability, reporting concrete colliding/invalid routes on failure. -/
syntax (name := tacticApiWf) "api_wf" : tactic

/-- Discharge `api₁.disjointWith api₂ = true` via kernel decidability, reporting concrete
colliding `(method, path)` pairs on failure. -/
syntax (name := tacticApiDisjoint) "api_disjoint" : tactic

/-- Discharge `api.borrowSafe = true` via kernel decidability, reporting concrete `.borrow`
routes nested inside unlawful `ApiSpec.focusTransition` scopes on failure. -/
syntax (name := tacticApiBorrowSafe) "api_borrow_safe" : tactic

/-- An `ApiSpec` bundled with kernel-checked lawfulness, state-local well-formedness, and
borrow-safety proofs. -/
structure VerifiedApi (S_in : Type := PUnit) (S_out : Type := S_in) : Type 1 where
  /-- Underlying typed API specification. -/
  api : ApiSpec S_in S_out
  /-- All request-part and response codecs are lawful. -/
  lawful : api.Lawful := by api_lawful
  /-- Routes are well-formed and pairwise disjoint in every input state. -/
  wf : ∀ s : S_in, api.wellFormedAt s = true := by api_wf
  /-- Every `.borrow` endpoint leaves outer state unchanged. -/
  borrowSafe : api.borrowSafe = true := by api_borrow_safe

/-- Lawfulness instance recovered directly from a `VerifiedApi`. -/
instance instLawfulVerifiedApi {S_in S_out : Type} (v : VerifiedApi S_in S_out) :
    v.api.Lawful :=
  v.lawful

/-- A route-group value bundled with kernel-checked lawfulness, state-local well-formedness, and
borrow-safety proofs. -/
structure VerifiedRouteGroup (G : Type 1) (S_in : Type := PUnit) (S_out : Type := S_in)
    [HasApiSpec G S_in S_out] : Type 1 where
  /-- Underlying route-group value. -/
  routes : G
  /-- All request-part and response codecs are lawful. -/
  lawful : (HasApiSpec.toApiSpec routes).Lawful := by api_lawful
  /-- Routes are well-formed and pairwise disjoint in every input state. -/
  wf : ∀ s : S_in, (HasApiSpec.toApiSpec routes).wellFormedAt s = true := by api_wf
  /-- Every `.borrow` endpoint leaves outer state unchanged. -/
  borrowSafe : (HasApiSpec.toApiSpec routes).borrowSafe = true := by api_borrow_safe

namespace VerifiedRouteGroup

/-- Construct a `VerifiedRouteGroup` from a named `RouteGroup` value. -/
def ofGroup {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out] (g : G)
    (hl : (HasApiSpec.toApiSpec g).Lawful := by api_lawful)
    (hwf : ∀ s : S_in, (HasApiSpec.toApiSpec g).wellFormedAt s = true := by api_wf)
    (hb : (HasApiSpec.toApiSpec g).borrowSafe = true := by api_borrow_safe) :
    VerifiedRouteGroup G S_in S_out :=
  { routes := g, lawful := hl, wf := hwf, borrowSafe := hb }

/-- Compiled `ApiSpec` for a `VerifiedRouteGroup`. -/
@[reducible] def api {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out]
    (v : VerifiedRouteGroup G S_in S_out) : ApiSpec S_in S_out :=
  HasApiSpec.toApiSpec v.routes

/-- Forget the route-group index, yielding a plain `VerifiedApi`. -/
def toVerifiedApi {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out]
    (v : VerifiedRouteGroup G S_in S_out) : VerifiedApi S_in S_out :=
  { api := HasApiSpec.toApiSpec v.routes, lawful := v.lawful
    wf := v.wf, borrowSafe := v.borrowSafe }

instance {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out] :
    CoeOut (VerifiedRouteGroup G S_in S_out) (VerifiedApi S_in S_out) :=
  ⟨toVerifiedApi⟩

/-- Emit static route metadata for every endpoint in a `VerifiedRouteGroup`. -/
def describe {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out]
    (v : VerifiedRouteGroup G S_in S_out) : List EndpointDoc :=
  v.api.describe

end VerifiedRouteGroup

/-- Associates a route-group type `G` with its kernel-verified `VerifiedRouteGroup`. -/
class HasVerifiedRoutes (G : Type 1) (S_in : outParam Type) (S_out : outParam Type)
    [HasApiSpec G S_in S_out] : Type 1 where
  /-- Kernel-verified bundle carrying the canonical route-group instance for `G`. -/
  verified : VerifiedRouteGroup G S_in S_out

/-- Canonical route-group instance projected from `HasVerifiedRoutes`. -/
abbrev HasVerifiedRoutes.routes {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out]
    [inst : HasVerifiedRoutes G S_in S_out] : G :=
  inst.verified.routes

namespace VerifiedApi

/-- Construct a `VerifiedApi` from a named `RouteGroup`. -/
def ofGroup {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out] (g : G)
    (hl : (HasApiSpec.toApiSpec g).Lawful := by api_lawful)
    (hwf : ∀ s : S_in, (HasApiSpec.toApiSpec g).wellFormedAt s = true := by api_wf)
    (hb : (HasApiSpec.toApiSpec g).borrowSafe = true := by api_borrow_safe) :
    VerifiedApi S_in S_out :=
  { api := HasApiSpec.toApiSpec g, lawful := hl, wf := hwf, borrowSafe := hb }

/-- Compile an endomorphic `VerifiedApi` into a `PolyFunServer.Core.Protocol`. -/
def toProtocol {S : Type} (v : VerifiedApi S S) (init : S) : Protocol.{0, 0, 0} S :=
  v.api.toProtocol init v.borrowSafe

/-- Compile a stateless `VerifiedApi` into its trie-backed `routerMiddleware`. -/
def toHttpServer (v : VerifiedApi PUnit PUnit) :
    Middleware (HttpWire HttpBody) v.api.toPFunctor :=
  routerMiddleware v.api

/-- Compile the static prefix-trie router for a `VerifiedApi`. -/
def compileTrie {S_in S_out : Type} (v : VerifiedApi S_in S_out) : RouteTrie v.api :=
  RouteTrie.compile v.api

/-- Emit static route metadata for every endpoint in a `VerifiedApi`. -/
def describe {S_in S_out : Type} (v : VerifiedApi S_in S_out) : List EndpointDoc :=
  v.api.describe

/-- End-to-end client-server round-trip theorem instantiated directly from `v`. -/
theorem roundTrip {m : Type → Type v} [Monad m] [LawfulMonad m]
    (v : VerifiedApi PUnit PUnit) (srv : Handler m v.api.toPFunctor) (req : v.api.toPFunctor.A) :
    ((clientCodecMiddleware v.api).andThen (routerMiddleware v.api)).wrap srv req =
      Except.ok <$> srv req :=
  clientCodecMiddleware_wrap_routerMiddleware v.api v.lawful (v.wf PUnit.unit) srv req

end VerifiedApi

/-- Erased service specification pairing a stateless public API and stateful session API with all
lawfulness, well-formedness, borrow-safety, and cross-API disjointness proofs discharged. -/
structure VerifiedServiceSpec (S : Type := PUnit) : Type 1 where
  /-- Initial session state for unauthenticated callers. -/
  init : S
  /-- Stateless public endpoints mounted without authentication. -/
  publicApi : ApiSpec PUnit PUnit := .empty
  /-- Stateful session endpoints mounted behind session verification. -/
  sessionApi : ApiSpec S S := .empty
  /-- Lawfulness of all public codecs. -/
  publicLawful : publicApi.Lawful := by api_lawful
  /-- Well-formedness of all public routes. -/
  publicWF : publicApi.wellFormedAt PUnit.unit = true := by api_wf
  /-- Borrow safety for every `.borrow` endpoint in `publicApi`. -/
  publicBorrowSafe : publicApi.borrowSafe = true := by api_borrow_safe
  /-- Lawfulness of all session codecs. -/
  sessionLawful : sessionApi.Lawful := by api_lawful
  /-- Well-formedness of session routes in every state `s`. -/
  sessionWF : ∀ s : S, sessionApi.wellFormedAt s = true := by api_wf
  /-- Borrow safety for every `.borrow` endpoint in `sessionApi`. -/
  sessionBorrowSafe : sessionApi.borrowSafe = true := by api_borrow_safe
  /-- Public and session routes never collide on `(method, pathPattern)`. -/
  disjoint : publicApi.disjointWith sessionApi = true := by api_disjoint

/-- Public API lawfulness instance projected from a `VerifiedServiceSpec`. -/
instance instLawfulVerifiedServiceSpecPublic {S : Type} (svc : VerifiedServiceSpec S) :
    svc.publicApi.Lawful := svc.publicLawful

/-- Session API lawfulness instance projected from a `VerifiedServiceSpec`. -/
instance instLawfulVerifiedServiceSpecSession {S : Type} (svc : VerifiedServiceSpec S) :
    svc.sessionApi.Lawful := svc.sessionLawful

namespace VerifiedServiceSpec

variable {S : Type} (svc : VerifiedServiceSpec S)

/-- Compiled `Protocol S` for the service's session API. -/
def protocol : Protocol.{0, 0, 0} S := svc.sessionApi.toProtocol svc.init svc.sessionBorrowSafe

/-- Extract the public half as a `VerifiedApi PUnit PUnit`. -/
def publicVerified : VerifiedApi PUnit PUnit :=
  ⟨svc.publicApi, svc.publicLawful, fun _ ↦ svc.publicWF, svc.publicBorrowSafe⟩

/-- Extract the session half as a `VerifiedApi S S`. -/
def sessionVerified : VerifiedApi S S :=
  ⟨svc.sessionApi, svc.sessionLawful, svc.sessionWF, svc.sessionBorrowSafe⟩

/-- Emit static metadata for both public and session routes. -/
def describe : List EndpointDoc := svc.publicApi.describe ++ svc.sessionApi.describe

/-- Compile inline `EndpointMeta` rate-limit weights across both public and session routes. -/
def metaRateMatcher (tagCosts : List (String × RateCost) := [])
    (defaultCost : RateCost := .units 1) : PolicyMatcher RateCost :=
  PolicyMatcher.ofEntries <|
    svc.publicApi.metaRateEntries tagCosts defaultCost ++
    svc.sessionApi.metaRateEntries tagCosts defaultCost

end VerifiedServiceSpec

/-- Empty route group with arbitrary state index `S`, used for omitted `public` or `session`
clauses in `service`. -/
structure EmptyRouteGroup (S : Type := PUnit) : Type 1 where

/-- `HasApiSpec` instance compiling `EmptyRouteGroup` to `ApiSpec.empty`. -/
@[api_spec_simp] instance instHasApiSpecEmptyRouteGroup (S : Type) :
    HasApiSpec (EmptyRouteGroup S) S S where
  toApiSpec _ := .empty

/-- `RouteGroup` instance projecting `EmptyRouteGroup` to `PUnit`. -/
@[reducible] instance instRouteGroupEmptyRouteGroup (S : Type) :
    RouteGroup.{v} (EmptyRouteGroup S) S S where
  Record _ _ := PUnit
  toAlt _ := PUnit.unit
  ofAlt _ := PUnit.unit
  toAlt_ofAlt x := by cases x; rfl
  ofAlt_toAlt r := by cases r; rfl

/-- Default two-field container pairing separate public and session route records. -/
structure ServicePair (α β : Type v) : Type v where
  /-- Public-route record. -/
  pub : α
  /-- Session-route record. -/
  session : β

/-- Default `ServicePair` combining `default` public and session records. -/
instance instInhabitedServicePair {α β : Type v} [Inhabited α] [Inhabited β] :
    Inhabited (ServicePair α β) :=
  ⟨⟨default, default⟩⟩

/-- Combine public and session `RouteGroup.Record` views without dummy `PUnit` wrappers on
one-sided services and with optional flat joined records on inline dual services. -/
class ServiceJoin.{v'} (G₁ G₂ : Type 1) (S : Type)
    [inst₁ : RouteGroup.{v'} G₁ PUnit PUnit] [inst₂ : RouteGroup.{v'} G₂ S S] where
  /-- Combined record type for `pubRoutes` and `sessRoutes`. -/
  Joined : (pubRoutes : G₁) → (sessRoutes : G₂) →
    (∀ {A B : Type}, StateOptic PUnit PUnit A B → Endpoint A B → Type v') →
    (∀ {A B : Type}, StateOptic S S A B → Endpoint A B → Type v') → Type v'
  /-- Pack separate public and session records into `Joined`. -/
  mkJoined : ∀ {g₁ g₂ F₁ F₂}, inst₁.Record g₁ F₁ → inst₂.Record g₂ F₂ → Joined g₁ g₂ F₁ F₂
  /-- Extract the public record from `Joined`. -/
  fstJoined : ∀ {g₁ g₂ F₁ F₂}, Joined g₁ g₂ F₁ F₂ → inst₁.Record g₁ F₁
  /-- Extract the session record from `Joined`. -/
  sndJoined : ∀ {g₁ g₂ F₁ F₂}, Joined g₁ g₂ F₁ F₂ → inst₂.Record g₂ F₂

attribute [reducible] ServiceJoin.Joined

/-- Flat public-only `ServiceJoin` eliminating the unused `session : PUnit` field. -/
@[reducible] instance (priority := default + 2) instServiceJoinPubOnly
    {G₁ : Type 1} {S : Type} [inst₁ : RouteGroup.{v} G₁ PUnit PUnit] :
    ServiceJoin.{v} G₁ (EmptyRouteGroup S) S where
  Joined g₁ _ F₁ _ := inst₁.Record g₁ F₁
  mkJoined r₁ _ := r₁
  fstJoined r := r
  sndJoined _ := PUnit.unit

/-- Flat session-only `ServiceJoin` eliminating the unused `pub : PUnit` field. -/
@[reducible] instance (priority := default + 1) instServiceJoinSessOnly
    {G₂ : Type 1} {S : Type} [inst₂ : RouteGroup.{v} G₂ S S] :
    ServiceJoin.{v} (EmptyRouteGroup PUnit) G₂ S where
  Joined _ g₂ _ F₂ := inst₂.Record g₂ F₂
  mkJoined _ r₂ := r₂
  fstJoined _ := PUnit.unit
  sndJoined r := r

/-- Default paired `ServiceJoin` yielding `{ pub, session }` for distinct route groups. -/
@[reducible] instance (priority := low) instServiceJoinPair
    {G₁ G₂ : Type 1} {S : Type}
    [inst₁ : RouteGroup.{v} G₁ PUnit PUnit] [inst₂ : RouteGroup.{v} G₂ S S] :
    ServiceJoin.{v} G₁ G₂ S where
  Joined g₁ g₂ F₁ F₂ := ServicePair (inst₁.Record g₁ F₁) (inst₂.Record g₂ F₂)
  mkJoined r₁ r₂ := ⟨r₁, r₂⟩
  fstJoined r := r.pub
  sndJoined r := r.session

/-- Verified service indexed directly by its public and session route-group values so `def`
declarations keep proofs opaque while `.Server`, `.Policies`, `.publicApi`, and `.sessionApi`
reduce cleanly. -/
structure VerifiedService (S : Type) {G₁ G₂ : Type 1}
    [HasApiSpec G₁ PUnit PUnit] [HasApiSpec G₂ S S]
    (pubRoutes : G₁) (sessRoutes : G₂) : Type 1 where
  /-- Initial session state for unauthenticated callers. -/
  init : S
  /-- Lawfulness of all public codecs. -/
  publicLawful : (HasApiSpec.toApiSpec pubRoutes).Lawful := by api_lawful
  /-- Well-formedness of all public routes. -/
  publicWF : (HasApiSpec.toApiSpec pubRoutes).wellFormedAt PUnit.unit = true := by api_wf
  /-- Borrow safety for every `.borrow` endpoint in `pubRoutes`. -/
  publicBorrowSafe : (HasApiSpec.toApiSpec pubRoutes).borrowSafe = true := by api_borrow_safe
  /-- Public routes never use state optics (`focus` / `focusTransition`). -/
  publicFocusFree : (HasApiSpec.toApiSpec pubRoutes).isFocusFree = true := by
    dsimp only [api_spec_simp]; decide
  /-- Lawfulness of all session codecs. -/
  sessionLawful : (HasApiSpec.toApiSpec sessRoutes).Lawful := by api_lawful
  /-- Well-formedness of session routes in every state `s`. -/
  sessionWF : ∀ s : S, (HasApiSpec.toApiSpec sessRoutes).wellFormedAt s = true := by api_wf
  /-- Borrow safety for every `.borrow` endpoint in `sessRoutes`. -/
  sessionBorrowSafe : (HasApiSpec.toApiSpec sessRoutes).borrowSafe = true := by api_borrow_safe
  /-- Public and session routes never collide on `(method, pathPattern)`. -/
  disjoint : (HasApiSpec.toApiSpec pubRoutes).disjointWith
      (HasApiSpec.toApiSpec sessRoutes) = true := by api_disjoint

namespace VerifiedService

section HasSpec

variable {S : Type} {G₁ G₂ : Type 1} [HasApiSpec G₁ PUnit PUnit] [HasApiSpec G₂ S S]
variable {pubRoutes : G₁} {sessRoutes : G₂}

/-- Compiled public `ApiSpec` for a `VerifiedService`. -/
@[reducible] def publicApi (_ : VerifiedService S pubRoutes sessRoutes) :
    ApiSpec PUnit PUnit := HasApiSpec.toApiSpec pubRoutes

/-- Compiled session `ApiSpec` for a `VerifiedService`. -/
@[reducible] def sessionApi (_ : VerifiedService S pubRoutes sessRoutes) :
    ApiSpec S S := HasApiSpec.toApiSpec sessRoutes

/-- Forget the route-group indices, yielding an erased `VerifiedServiceSpec S`. -/
def toSpec (svc : VerifiedService S pubRoutes sessRoutes) : VerifiedServiceSpec S :=
  ⟨svc.init, HasApiSpec.toApiSpec pubRoutes, HasApiSpec.toApiSpec sessRoutes,
   svc.publicLawful, svc.publicWF, svc.publicBorrowSafe,
   svc.sessionLawful, svc.sessionWF, svc.sessionBorrowSafe, svc.disjoint⟩

instance : CoeOut (VerifiedService S pubRoutes sessRoutes) (VerifiedServiceSpec S) :=
  ⟨toSpec⟩

/-- Compiled `Protocol S` for the service's session API. -/
def protocol (svc : VerifiedService S pubRoutes sessRoutes) : Protocol.{0, 0, 0} S :=
  svc.toSpec.protocol

/-- Extract the public half as a `VerifiedApi PUnit PUnit`. -/
def publicVerified (svc : VerifiedService S pubRoutes sessRoutes) : VerifiedApi PUnit PUnit :=
  svc.toSpec.publicVerified

/-- Extract the session half as a `VerifiedApi S S`. -/
def sessionVerified (svc : VerifiedService S pubRoutes sessRoutes) : VerifiedApi S S :=
  svc.toSpec.sessionVerified

/-- Emit static metadata for both public and session routes. -/
def describe (svc : VerifiedService S pubRoutes sessRoutes) : List EndpointDoc :=
  svc.toSpec.describe

/-- Compile inline `EndpointMeta` rate-limit weights across both public and session routes. -/
def metaRateMatcher (svc : VerifiedService S pubRoutes sessRoutes)
    (tagCosts : List (String × RateCost) := [])
    (defaultCost : RateCost := .units 1) : PolicyMatcher RateCost :=
  svc.toSpec.metaRateMatcher tagCosts defaultCost

/-- Certify that every endpoint in `svc.sessionApi` is `.borrow`. -/
theorem allBorrow (svc : VerifiedService S pubRoutes sessRoutes)
    (h : svc.sessionApi.allBorrow = true := by dsimp only [api_spec_simp]; decide) :
    ∀ s r, svc.protocol.usage s r = .borrow :=
  svc.sessionApi.toOpenProtocol_usage_of_allBorrow h

end HasSpec

/-- Named server handler bundle type for `svc` (flat for one-sided or inline dual services). -/
abbrev Server {S : Type} {G₁ G₂ : Type 1}
    [RouteGroup.{v} G₁ PUnit PUnit] [RouteGroup.{v} G₂ S S] [sj : ServiceJoin.{v} G₁ G₂ S]
    {pubRoutes : G₁} {sessRoutes : G₂}
    (_ : VerifiedService S pubRoutes sessRoutes) (m : Type → Type v) : Type v :=
  sj.Joined pubRoutes sessRoutes (fun _ ep ↦ ep.Handler m) (fun _ ep ↦ ep.Handler m)

/-- Project the public `RouteGroup.Server` from a `svc.Server m`. -/
abbrev publicServer {S : Type} {G₁ G₂ : Type 1}
    [RouteGroup.{v} G₁ PUnit PUnit] [RouteGroup.{v} G₂ S S] [sj : ServiceJoin.{v} G₁ G₂ S]
    {pubRoutes : G₁} {sessRoutes : G₂} {m : Type → Type v}
    (_ : VerifiedService S pubRoutes sessRoutes)
    (h : sj.Joined pubRoutes sessRoutes (fun _ ep ↦ ep.Handler m) (fun _ ep ↦ ep.Handler m)) :
    RouteGroup.Server m pubRoutes :=
  sj.fstJoined h

/-- Project the session `RouteGroup.Server` from a `svc.Server m`. -/
abbrev sessionServer {S : Type} {G₁ G₂ : Type 1}
    [RouteGroup.{v} G₁ PUnit PUnit] [RouteGroup.{v} G₂ S S] [sj : ServiceJoin.{v} G₁ G₂ S]
    {pubRoutes : G₁} {sessRoutes : G₂} {m : Type → Type v}
    (_ : VerifiedService S pubRoutes sessRoutes)
    (h : sj.Joined pubRoutes sessRoutes (fun _ ep ↦ ep.Handler m) (fun _ ep ↦ ep.Handler m)) :
    RouteGroup.Server m sessRoutes :=
  sj.sndJoined h

/-- Named per-endpoint policy bundle type for `svc` (flat for one-sided or inline dual
services). -/
abbrev Policies {S : Type} {G₁ G₂ : Type 1}
    [RouteGroup.{0} G₁ PUnit PUnit] [RouteGroup.{0} G₂ S S] [sj : ServiceJoin.{0} G₁ G₂ S]
    {pubRoutes : G₁} {sessRoutes : G₂}
    (_ : VerifiedService S pubRoutes sessRoutes) (P : Type) : Type :=
  sj.Joined pubRoutes sessRoutes (fun _ _ ↦ P) (fun _ _ ↦ P)

/-- Populate every public and session policy slot in `svc.Policies P` with `val`. -/
def constPolicies {S P : Type} {G₁ G₂ : Type 1}
    [RouteGroup.{0} G₁ PUnit PUnit] [RouteGroup.{0} G₂ S S] [sj : ServiceJoin.{0} G₁ G₂ S]
    {pubRoutes : G₁} {sessRoutes : G₂}
    (_ : VerifiedService S pubRoutes sessRoutes) (val : P) :
    sj.Joined pubRoutes sessRoutes (fun _ _ ↦ P) (fun _ _ ↦ P) :=
  sj.mkJoined (RouteGroup.Policies.const val) (RouteGroup.Policies.const val)

/-- Compile a `svc.Policies P` table into a trie-backed `PolicyMatcher P`. -/
def policyMatcher {S P : Type} {G₁ G₂ : Type 1}
    [RouteGroup.{0} G₁ PUnit PUnit] [RouteGroup.{0} G₂ S S] [sj : ServiceJoin.{0} G₁ G₂ S]
    {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedService S pubRoutes sessRoutes) (p : svc.Policies P) : PolicyMatcher P :=
  RouteGroup.toPolicyMatcherPair (sj.fstJoined p) (sj.sndJoined p)

end VerifiedService

end PolyFunServer.Api

end

public meta section

namespace PolyFunServer.Api.Verify

open Lean Meta Elab Tactic

/-- Pure `MetaM` snapshot of a leaf route used solely for diagnostic formatting on failure. -/
private structure ExtractedRoute where
  methodName? : Option Name
  methodStr : String
  pathPattern : PathPattern
  slots : List RequestSlot
  invalidParts : List String
  isBorrow : Bool
  inUnlawfulFocus : Bool

/-- Format a route's `(method, path)` label for human-readable tactic diagnostics. -/
private def routeLabel (r : ExtractedRoute) : String :=
  s!"{r.methodStr} {formatPathTemplate r.pathPattern}"

/-- Check whether two extracted routes collide on `(method, pathPattern)`. Unknown/symbolic
methods are treated conservatively as potentially colliding. -/
private def routesCollide (a b : ExtractedRoute) : Bool :=
  let methDisjoint := match a.methodName?, b.methodName? with
    | some m₁, some m₂ => decide (m₁ ≠ m₂)
    | _, _ => false
  !(methDisjoint || PathPattern.disjoint a.pathPattern b.pathPattern)

/-- ASCII-only lowercasing matching `PolyFunServer.Api.asciiToLower`. -/
private def asciiLowerLocal (s : String) : String :=
  s.map fun c ↦ if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Fuel-bounded step-by-step decoder for string literals, ASCII-lowercase wrappers, and string
concatenation without collapsing `String` definitions to `String.ofByteArray`. -/
private def decodeStr? : Nat → Expr → MetaM (Option String)
  | 0, _ => return none
  | fuel + 1, e => do
    if let .lit (.strVal s) := e then
      return some s
    match e.getAppFnArgs with
    | (``normalizeHeaderName, #[inner]) | (``asciiToLower, #[inner]) =>
      return (← decodeStr? fuel inner).map asciiLowerLocal
    | (``HAppend.hAppend, #[_, _, _, _, a, b]) | (``String.append, #[a, b]) =>
      match ← decodeStr? fuel a, ← decodeStr? fuel b with
      | some sa, some sb => return some (sa ++ sb)
      | _, _ => return none
    | _ =>
      let eCore ← whnfCore e
      if eCore != e then
        return ← decodeStr? fuel eCore
      match ← unfoldDefinition? e with
      | some e' => decodeStr? fuel e'
      | none => return none

/-- Best-effort string decoder falling back to un-lowercased pretty-printed syntax. -/
private def decodeStr (e : Expr) : MetaM String := do
  match ← decodeStr? 32 e with
  | some s => return s
  | none => return (← ppExpr e).pretty

/-- Best-effort decoder for boolean expressions. -/
private def decodeBool (e : Expr) : MetaM (Option Bool) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Bool.true, #[]) => return some true
  | (``Bool.false, #[]) => return some false
  | _ => return none

/-- Decode any `Std.Http.Method` constructor into its kernel name and uppercase label. -/
private def decodeMethod (e : Expr) : MetaM (Option Name × String) := do
  let e ← whnf e
  let env ← getEnv
  match e.getAppFnArgs with
  | (c, #[]) =>
    if let some (.ctorInfo ci) := env.find? c then
      if ci.induct == ``Std.Http.Method then
        let lbl := match c with
          | .str _ "baselineControl" => "BASELINE-CONTROL"
          | .str _ "versionControl" => "VERSION-CONTROL"
          | .str _ s => s.toUpper
          | _ => toString c
        return (some c, lbl)
    return (none, (← ppExpr e).pretty)
  | _ => return (none, (← ppExpr e).pretty)

/-- Best-effort decoder for `Option PathSeg`. -/
private def decodePathSeg? (e : Expr) : MetaM (Option PathSeg) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Option.some, #[_, segE]) =>
    let segE ← whnf segE
    match segE.getAppFnArgs with
    | (``PathSeg.lit, #[s]) => return some (.lit (← decodeStr s))
    | (``PathSeg.capture, #[s]) => return some (.capture (← decodeStr s))
    | (``PathSeg.captureAll, #[s]) => return some (.captureAll (← decodeStr s))
    | _ => return none
  | _ => return none

/-- Best-effort decoder for `Option RequestSlot`. -/
private def decodeRequestSlot? (e : Expr) : MetaM (Option RequestSlot) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Option.some, #[_, slE]) =>
    let slE ← whnf slE
    match slE.getAppFnArgs with
    | (``RequestSlot.query, #[s]) => return some (.query (← decodeStr s))
    | (``RequestSlot.header, #[s]) => return some (.header (← decodeStr s))
    | (``RequestSlot.body, #[]) => return some .body
    | _ => return none
  | _ => return none

/-- Decode a `List Expr` spine into an array of elements in linear time (fuel-bounded). -/
private def decodeList (e : Expr) (acc : Array Expr := #[]) (fuel : Nat := 1024) :
    MetaM (Array Expr) := do
  match fuel with
  | 0 => throwError "api diagnostic: list decoding exceeded depth limit"
  | f + 1 =>
    let e ← whnf e
    match e.getAppFnArgs with
    | (``List.cons, #[_, hd, tl]) => decodeList tl (acc.push hd) f
    | _ => return acc

/-- Decode a `List String` spine into display labels plus diagnostics for decoded literals
containing `'/'` (ignoring symbolic expressions whose pretty-printed text may contain `'/'`). -/
private def decodePrefixList (e : Expr) : MetaM (List String × List String) := do
  let elems ← decodeList e
  let mut segs : Array String := #[]
  let mut bad : Array String := #[]
  for el in elems do
    match ← decodeStr? 32 el with
    | some s =>
      segs := segs.push s
      if s.toList.contains '/' then
        bad := bad.push s!"invalid literal segment \"{s}\" (contains '/')"
    | none =>
      segs := segs.push (← ppExpr el).pretty
  return (segs.toList, bad.toList)

/-- Inspect a `RequestParts` expression for path pattern, slots, and invalid part flags. -/
private def extractParts (partsE : Expr) (pfx : List String) (pfxBad : List String) :
    MetaM (PathPattern × List RequestSlot × List String) := do
  let elems ← decodeList partsE
  let mut pat : Array PathSeg := (pfx.map PathSeg.lit).toArray
  let mut slots : Array RequestSlot := #[]
  let mut bad : Array String := pfxBad.toArray
  for partE in elems do
    let partE ← whnf partE
    let seg? ← decodePathSeg? (← mkAppM ``RequestPart.pathSeg? #[partE])
    let slot? ← decodeRequestSlot? (← mkAppM ``RequestPart.slot? #[partE])
    if let some seg := seg? then pat := pat.push seg
    if let some sl := slot? then slots := slots.push sl
    if (← decodeBool (← mkAppM ``RequestPart.wf #[partE])) == some false then
      let desc := match seg?, slot? with
        | some (.lit s), _ => s!"invalid literal segment \"{s}\" (contains '/')"
        | some (.capture n), _ => s!"invalid capture name \"{n}\""
        | some (.captureAll n), _ => s!"invalid catch-all name \"{n}\""
        | _, some (.header n) => s!"invalid header name \"{n}\""
        | _, _ => "invalid route part"
      bad := bad.push desc
  return (pat.toList, slots.toList, bad.toList)

/-- Extract a flat list of `ExtractedRoute` values from an `ApiSpec` expression (fuel-bounded). -/
private def extractRoutes (apiE : Expr) (pfx : List String) (inUnlawful : Bool)
    (pfxBad : List String := []) (fuel : Nat := 512) : MetaM (List ExtractedRoute) := do
  match fuel with
  | 0 => throwError "api diagnostic: ApiSpec extraction exceeded depth limit"
  | f + 1 =>
    let apiE ← whnf apiE
    match apiE.getAppFnArgs with
    | (``ApiSpec.empty, _) => return []
    | (``ApiSpec.ep, #[_, _, epE]) =>
      let epE ← whnf epE
      let (methodName?, methodStr) ← decodeMethod (← mkAppM ``Endpoint.method #[epE])
      let partsE ← mkAppM ``Endpoint.parts #[epE]
      let (pathPattern, slots, invalidParts) ← extractParts partsE pfx pfxBad
      let trE ← whnf (← mkAppM ``Endpoint.transition #[epE])
      let isBorrow := trE.isAppOf ``Transition.borrow
      return [{ methodName?, methodStr, pathPattern, slots, invalidParts, isBorrow,
                inUnlawfulFocus := inUnlawful }]
    | (``ApiSpec.alt, #[_, _, l, r]) =>
      return (← extractRoutes l pfx inUnlawful pfxBad f) ++
        (← extractRoutes r pfx inUnlawful pfxBad f)
    | (``ApiSpec.prefixPath, #[_, _, segsE, inner]) =>
      let (segs, bad) ← decodePrefixList segsE
      extractRoutes inner (pfx ++ segs) inUnlawful (pfxBad ++ bad) f
    | (``ApiSpec.focus, #[_, _, _, _, _, inner]) =>
      extractRoutes inner pfx inUnlawful pfxBad f
    | (``ApiSpec.focusTransition, #[_, _, _, _, _, _, inner]) =>
      extractRoutes inner pfx true pfxBad f
    | _ => return []

/-- Find duplicate strings in order, preserving first-occurrence order. -/
private def findDuplicates : List String → List String
  | [] => []
  | x :: xs =>
    let rest := findDuplicates xs
    if xs.contains x && !rest.contains x then x :: rest else rest

/-- Collect non-`none` diagnostics across every ordered pair `(a, b)` with `a` preceding `b`. -/
private def diagnosePairs {α : Type} (f : α → α → Option String) : List α → List String
  | [] => []
  | a :: rest => rest.filterMap (f a) ++ diagnosePairs f rest

/-- Diagnose conflicting `RequestSlot` entries within one route without partial indexing. -/
private def diagnoseSlots (label : String) : List RequestSlot → List String :=
  diagnosePairs fun a b ↦
    if !a.disjoint b then
      some s!"{label}: conflicting request slots\n    {repr a} and {repr b}"
    else none

/-- Diagnose pairwise route collisions within a single route list without partial indexing. -/
private def diagnoseCollisions : List ExtractedRoute → List String :=
  diagnosePairs fun a b ↦
    if routesCollide a b then some s!"route collision: {routeLabel a} overlaps with {routeLabel b}"
    else none

/-- Diagnose all well-formedness violations across a list of extracted routes. -/
private def diagnoseWF (routes : List ExtractedRoute) : List String :=
  routes.flatMap (fun r ↦
    let lbl := routeLabel r
    (if !RequestParts.pathPatternWF r.pathPattern then
      [s!"{lbl}: catch-all segment must appear only in final position"] else []) ++
    (findDuplicates (RequestParts.captureNames r.pathPattern)).map
      (s!"{lbl}: duplicate path capture name \"{·}\"") ++
    r.invalidParts.map (s!"{lbl}: {·}") ++
    diagnoseSlots lbl r.slots) ++
  diagnoseCollisions routes

/-- Diagnose all colliding route pairs between two APIs. -/
private def diagnoseDisjoint (rs1 rs2 : List ExtractedRoute) : List String :=
  rs1.flatMap fun a ↦ rs2.filterMap fun b ↦
    if routesCollide a b then
      some s!"cross-API collision: {routeLabel a} overlaps with {routeLabel b}"
    else none

/-- Diagnose all `.borrow` routes nested inside unlawful `ApiSpec.focusTransition` scopes. -/
private def diagnoseBorrowSafe (routes : List ExtractedRoute) : List String :=
  routes.filterMap fun r ↦
    if r.isBorrow && r.inUnlawfulFocus then
      some s!"{routeLabel r}: `.borrow` endpoint inside unlawful `ApiSpec.focusTransition`\n    \
        (use `focusBorrow` / `focus` or make it `.consume` / `.spawn`)"
    else none

/-- Render bulleted diagnostics into a single tactic error message. -/
private def throwDiagnostics (header : String) (msgs : List String) : TacticM Unit := do
  let body := if msgs.isEmpty then "  - (goal could not be decided by the kernel)"
              else String.intercalate "\n" (msgs.map (s!"  - {·}"))
  throwError "{header}\n{body}"

/-- Extract the LHS application `(fn, args)` from an equality target `lhs = rhs`. -/
private def decodeEqLhs? (tgt : Expr) : Option (Name × Array Expr) :=
  match tgt.getAppFnArgs with
  | (``Eq, #[_, lhs, _]) => some lhs.getAppFnArgs
  | _ => none

/-- Run a kernel fast-path tactic on the main goal only in an isolated state/message log; return
`true` iff it closes the goal completely with no errors, unsolved metavariables, or placeholders. -/
private def tryKernelFast (tac : TSyntax `tactic) : TacticM Bool := do
  let goal :: tail ← getGoals | return false
  let saved ← saveState
  let savedLog ← Core.getMessageLog
  Core.resetMessageLog
  try
    setGoals [goal]
    evalTactic tac
    let specLog ← Core.getMessageLog
    let remaining ← getGoals
    let pf ← instantiateMVars (mkMVar goal)
    if !specLog.hasErrors && remaining.isEmpty && !pf.hasExprMVar && !pf.hasSorry then
      setGoals tail
      Core.setMessageLog (savedLog.append specLog)
      return true
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then
      restoreState saved
      throw ex
  restoreState saved
  return false

/-- Simplify `api_spec_simp` (rethrowing interrupts/runtime errors) and run the kernel fast path;
if it fails, execute `onFail` with the WHNF-reduced main goal target. -/
private def withFastPathOrDiagnose (tac : TSyntax `tactic) (onFail : Expr → TacticM Unit) :
    TacticM Unit := do
  let saved ← saveState
  try
    evalTactic (← `(tactic| dsimp only [api_spec_simp]))
  catch ex =>
    restoreState saved
    if ex.isInterrupt || ex.isRuntime then throw ex
  if ← tryKernelFast tac then
    return
  onFail (← whnf (← getMainTarget))

/-- Elaborator for `api_wf`: runs kernel fast path, emits diagnostics on failure. -/
@[tactic PolyFunServer.Api.tacticApiWf]
def evalApiWf : Tactic := fun _ => do
  let fast ← `(tactic| first
    | decide
    | (intro s; exact ApiSpec.wellFormedAt_of_globallyWellFormed _ (by decide) s)
    | (exact ApiSpec.wellFormedAt_of_globallyWellFormed _ (by decide) _))
  withFastPathOrDiagnose fast fun tgt ↦
    forallBoundedTelescope tgt (some 1) fun _ body ↦ do
      let apiE ← match decodeEqLhs? (← whnf body) with
        | some (``ApiSpec.wellFormedAt, #[_, _, a, _]) => pure a
        | some (``ApiSpec.globallyWellFormed, #[_, _, a]) => pure a
        | _ => throwError "api_wf: expected `api.wellFormedAt s = true` or `globallyWellFormed`"
      throwDiagnostics "api_wf failed:" (diagnoseWF (← extractRoutes apiE [] false))

/-- Elaborator for `api_disjoint`: runs kernel `decide`, emits collisions on failure. -/
@[tactic PolyFunServer.Api.tacticApiDisjoint]
def evalApiDisjoint : Tactic := fun _ => do
  withFastPathOrDiagnose (← `(tactic| decide)) fun tgt ↦ do
    match decodeEqLhs? tgt with
    | some (``ApiSpec.disjointWith, #[_, _, _, _, a1, a2]) =>
      let msgs := diagnoseDisjoint (← extractRoutes a1 [] false) (← extractRoutes a2 [] false)
      throwDiagnostics "api_disjoint failed:" msgs
    | _ => throwError "api_disjoint: expected `api₁.disjointWith api₂ = true`"

/-- Elaborator for `api_borrow_safe`: runs kernel `decide`, reports offending `.borrow` routes. -/
@[tactic PolyFunServer.Api.tacticApiBorrowSafe]
def evalApiBorrowSafe : Tactic := fun _ => do
  withFastPathOrDiagnose (← `(tactic| decide)) fun tgt ↦ do
    match decodeEqLhs? tgt with
    | some (``ApiSpec.borrowSafe, #[_, _, a]) =>
      throwDiagnostics "api_borrow_safe failed:" (diagnoseBorrowSafe (← extractRoutes a [] false))
    | _ => throwError "api_borrow_safe: expected `api.borrowSafe = true`"

end PolyFunServer.Api.Verify
