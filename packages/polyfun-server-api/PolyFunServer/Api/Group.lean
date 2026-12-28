module

public import PolyFunServer.Api.Compile

/-!
# Named record-backed route groups (`ApiGroup`)

Associates a named route-group structure `G` with its compiled `ApiSpec S_in S_out` and a flat
`StateOptic`-indexed record view `Record g F` isomorphic to `(toApiSpec g).MapAlt F`.

Because `ApiSpec` handles `prefixPath`, `focusOptic`, and `focus` as first-class constructors,
`PrefixedPath`, `Focused`, `FocusedBorrow`, and `FocusedOptic` keep `Record` completely flat
with identity `toAlt` / `ofAlt` conversions (zero tree-mapping boilerplate).
-/

@[expose] public section

namespace PolyFunServer.Api

universe v

open PFunctor PolyFunServer.Core

/-- Universe-free compilation from a named route-group structure `G` to `ApiSpec S_in S_out`. -/
class HasApiSpec (G : Type 1) (S_in : outParam Type) (S_out : outParam Type) where
  /-- Compile the route group into an `ApiSpec`. -/
  toApiSpec : G → ApiSpec S_in S_out

attribute [api_spec_simp] HasApiSpec.toApiSpec

/-- A named route-group structure `G` compiling to `ApiSpec S_in S_out` with a field-named
record view `Record g F` isomorphic to `(HasApiSpec.toApiSpec g).MapAlt F`. -/
class ApiGroup.{v'} (G : Type 1) (S_in : outParam Type) (S_out : outParam Type)
    extends HasApiSpec G S_in S_out where
  /-- Field-named record mapping each leaf endpoint (with its composed `StateOptic`) through `F`. -/
  Record : G → (∀ {A B : Type}, StateOptic S_in S_out A B → Endpoint A B → Type v') → Type v'
  /-- Pack a named record into the positional `HandlerAlt` tree. -/
  toAlt : ∀ {g : G} {F : ∀ {A B : Type}, StateOptic S_in S_out A B → Endpoint A B → Type v'},
    Record g F → (HasApiSpec.toApiSpec g).MapAlt F
  /-- Unpack a positional `HandlerAlt` tree into a named record. -/
  ofAlt : ∀ {g : G} {F : ∀ {A B : Type}, StateOptic S_in S_out A B → Endpoint A B → Type v'},
    (HasApiSpec.toApiSpec g).MapAlt F → Record g F
  /-- `toAlt` is a right inverse of `ofAlt`. -/
  toAlt_ofAlt : ∀ {g : G} {F : ∀ {A B : Type}, StateOptic S_in S_out A B → Endpoint A B → Type v'}
    (x : (HasApiSpec.toApiSpec g).MapAlt F), toAlt (ofAlt x) = x
  /-- `ofAlt` is a left inverse of `toAlt`. -/
  ofAlt_toAlt : ∀ {g : G} {F : ∀ {A B : Type}, StateOptic S_in S_out A B → Endpoint A B → Type v'}
    (r : Record g F), ofAlt (toAlt r) = r

attribute [reducible] ApiGroup.Record

/-- Every single `Endpoint S_in S_out` has a trivial `HasApiSpec`. -/
@[api_spec_simp] instance instHasApiSpecEndpoint {S_in S_out : Type} :
    HasApiSpec (Endpoint S_in S_out) S_in S_out where
  toApiSpec := ApiSpec.ep

/-- Every single `Endpoint S_in S_out` is trivially an `ApiGroup`. -/
@[reducible] instance instApiGroupEndpoint {S_in S_out : Type} :
    ApiGroup.{v} (Endpoint S_in S_out) S_in S_out where
  Record ep F := F StateOptic.id ep
  toAlt := id
  ofAlt := id
  toAlt_ofAlt _ := rfl
  ofAlt_toAlt _ := rfl

/-- Every `ApiSpec S_in S_out` has a trivial `HasApiSpec`. -/
@[api_spec_simp] instance instHasApiSpecApiSpec {S_in S_out : Type} :
    HasApiSpec (ApiSpec S_in S_out) S_in S_out where
  toApiSpec := id

/-- Every `ApiSpec S_in S_out` is trivially an `ApiGroup`. -/
@[reducible] instance instApiGroupApiSpec {S_in S_out : Type} :
    ApiGroup.{v} (ApiSpec S_in S_out) S_in S_out where
  Record api F := api.MapAlt F
  toAlt := id
  ofAlt := id
  toAlt_ofAlt _ := rfl
  ofAlt_toAlt _ := rfl

/-! ## Flat-projection wrappers (`PrefixedPath`, `Focused`, `FocusedBorrow`, `FocusedOptic`) -/

/-- Prepend literal path segments `segs` to a route group `inner` while keeping its `Record`
field projection flat. -/
structure PrefixedPath (G : Type 1) : Type 1 where
  /-- Literal path segments prepended in declaration order. -/
  segs : List String
  /-- Inner route group. -/
  inner : G

/-- `HasApiSpec` instance for `PrefixedPath` prepending literal path segments. -/
@[api_spec_simp] instance instHasApiSpecPrefixedPath {G : Type 1} {S_in S_out : Type}
    [inst : HasApiSpec G S_in S_out] : HasApiSpec (PrefixedPath G) S_in S_out where
  toApiSpec w := .prefixPath w.segs (inst.toApiSpec w.inner)

/-- `ApiGroup` instance for `PrefixedPath` preserving the inner flat `Record` view. -/
@[reducible] instance instApiGroupPrefixedPath {G : Type 1} {S_in S_out : Type}
    [inst : ApiGroup.{v} G S_in S_out] : ApiGroup.{v} (PrefixedPath G) S_in S_out where
  Record w F := inst.Record w.inner F
  toAlt := inst.toAlt
  ofAlt := inst.ofAlt
  toAlt_ofAlt := inst.toAlt_ofAlt
  ofAlt_toAlt := inst.ofAlt_toAlt

/-- Focus a transition-only route group along `(preview, update)` with flat `Record` view. -/
structure Focused (S_in S_out P Q : Type) (G : Type 1) : Type 1 where
  /-- Partial state projection. -/
  preview : P → Option S_in
  /-- State update function. -/
  update : P → S_out → Q
  /-- Inner route group. -/
  inner : G

/-- `HasApiSpec` instance for `Focused` wrapping the inner spec in `ApiSpec.focus`. -/
@[api_spec_simp] instance instHasApiSpecFocused {S_in S_out P Q : Type} {G : Type 1}
    [inst : HasApiSpec G S_in S_out] : HasApiSpec (Focused S_in S_out P Q G) P Q where
  toApiSpec w := .focus w.preview w.update (inst.toApiSpec w.inner)

/-- `ApiGroup` instance for `Focused` composing the optic into the flat `Record` view. -/
@[reducible] instance instApiGroupFocused {S_in S_out P Q : Type} {G : Type 1}
    [inst : ApiGroup.{v} G S_in S_out] : ApiGroup.{v} (Focused S_in S_out P Q G) P Q where
  Record w F :=
    inst.Record w.inner fun o e ↦ F (StateOptic.comp (StateOptic.ofPair w.preview w.update) o) e
  toAlt := inst.toAlt
  ofAlt := inst.ofAlt
  toAlt_ofAlt := inst.toAlt_ofAlt
  ofAlt_toAlt := inst.ofAlt_toAlt

/-- Focus an endomorphic route group along a lawful affine optic `(preview, update, getPut)`
with flat `Record` view. -/
structure FocusedOptic (S' S : Type) (G : Type 1) : Type 1 where
  /-- Partial state projection. -/
  preview : S → Option S'
  /-- State update function. -/
  update : S → S' → S
  /-- Affine optic `getPut` law preserving `.borrow` invariance. -/
  getPut : ∀ s s', preview s = some s' → update s s' = s
  /-- Inner route group. -/
  inner : G

/-- `HasApiSpec` instance for `FocusedOptic` wrapping the inner spec in `ApiSpec.focusOptic`. -/
@[api_spec_simp] instance instHasApiSpecFocusedOptic {S' S : Type} {G : Type 1}
    [inst : HasApiSpec G S' S'] : HasApiSpec (FocusedOptic S' S G) S S where
  toApiSpec w := .focusOptic w.preview w.update w.getPut (inst.toApiSpec w.inner)

/-- `ApiGroup` instance for `FocusedOptic` composing the optic into the flat `Record` view. -/
@[reducible] instance instApiGroupFocusedOptic {S' S : Type} {G : Type 1}
    [inst : ApiGroup.{v} G S' S'] : ApiGroup.{v} (FocusedOptic S' S G) S S where
  Record w F :=
    inst.Record w.inner fun o e ↦ F (StateOptic.comp (StateOptic.ofPair w.preview w.update) o) e
  toAlt := inst.toAlt
  ofAlt := inst.ofAlt
  toAlt_ofAlt := inst.toAlt_ofAlt
  ofAlt_toAlt := inst.ofAlt_toAlt

/-- Scope a read-only (`.borrow`) route group over `S'` under `preview : S → Option S'`, leaving
outer state `S` unchanged. -/
structure FocusedBorrow (S' S : Type) (G : Type 1) : Type 1 where
  /-- Partial state projection. -/
  preview : S → Option S'
  /-- Inner route group. -/
  inner : G

/-- `HasApiSpec` instance for `FocusedBorrow` wrapping the inner spec in `ApiSpec.focusBorrow`. -/
@[api_spec_simp] instance instHasApiSpecFocusedBorrow {S' S : Type} {G : Type 1}
    [inst : HasApiSpec G S' S'] : HasApiSpec (FocusedBorrow S' S G) S S where
  toApiSpec w := .focusBorrow w.preview (inst.toApiSpec w.inner)

/-- `ApiGroup` instance for `FocusedBorrow` composing the read-only optic into `Record`. -/
@[reducible] instance instApiGroupFocusedBorrow {S' S : Type} {G : Type 1}
    [inst : ApiGroup.{v} G S' S'] : ApiGroup.{v} (FocusedBorrow S' S G) S S where
  Record w F :=
    inst.Record w.inner fun o e ↦
      F (StateOptic.comp (StateOptic.ofPair w.preview (fun s _ ↦ s)) o) e
  toAlt := inst.toAlt
  ofAlt := inst.ofAlt
  toAlt_ofAlt := inst.toAlt_ofAlt
  ofAlt_toAlt := inst.ofAlt_toAlt

/-- Type-inferring alias for `FocusedBorrow` inferring the inner state `S'` from `HasApiSpec`. -/
@[nolint unusedArguments]
abbrev Borrowed {S' : Type} (S : Type) (G : Type 1) [HasApiSpec G S' S'] : Type 1 :=
  FocusedBorrow S' S G

/-- Type-inferring alias for `Focused` inferring `(S_in, S_out)` from `HasApiSpec`. -/
@[nolint unusedArguments]
abbrev Scoped {S_in S_out : Type} (P Q : Type) (G : Type 1) [HasApiSpec G S_in S_out] : Type 1 :=
  Focused S_in S_out P Q G

/-- Type-inferring alias for `FocusedOptic` inferring `S'` from `HasApiSpec`. -/
@[nolint unusedArguments]
abbrev ScopedOptic {S' : Type} (S : Type) (G : Type 1) [HasApiSpec G S' S'] : Type 1 :=
  FocusedOptic S' S G

/-! ## Named server and client aliases on `ApiGroup` -/

namespace ApiGroup

/-- Named handler record for a route group `g`. -/
abbrev Server {G : Type 1} {S_in S_out : Type} [inst : ApiGroup.{v} G S_in S_out]
    (m : Type → Type v) (g : G) : Type v :=
  inst.Record g fun _ ep ↦ ep.HandlerT m

/-- Named context-aware handler record receiving `ctx : Ctx` on every endpoint. -/
abbrev ServerWithCtx {G : Type 1} {S_in S_out : Type} [inst : ApiGroup.{v} G S_in S_out]
    (Ctx : Type) (m : Type → Type v) (g : G) : Type v :=
  inst.Record g fun _ ep ↦ ep.HandlerWithCtxT Ctx m

/-- Named client record for a stateless route group `g`. -/
abbrev Client {G : Type 1} [inst : ApiGroup.{v} G PUnit PUnit]
    (m : Type → Type v) (err : Type) (g : G) : Type v :=
  inst.Record g fun _ ep ↦ ep.ClientT m err

/-- Compile a named `ApiGroup.Server` into a `Core.Server`. -/
def toServer {G : Type 1} {S_in S_out : Type} [inst : ApiGroup.{v} G S_in S_out]
    {m : Type → Type v} {g : G} (srv : Server m g) :
    Core.Server (HasApiSpec.toApiSpec g).toTransitionSpec m :=
  ApiSpec.ServerT.toServer (inst.toAlt srv)

/-- Compile a named `ApiGroup.ServerWithCtx` into a `WithCtx` `PFunctor.Handler`. -/
def toHandlerWithCtx {G : Type 1} {S_in S_out Ctx : Type} [inst : ApiGroup.{v} G S_in S_out]
    {m : Type → Type v} {g : G} (srv : ServerWithCtx Ctx m g) :
    Handler m (WithCtx Ctx (HasApiSpec.toApiSpec g).toTransitionSpec.toIPFunctor.sigmaPFunctor) :=
  ApiSpec.ServerWithCtxT.toHandler (inst.toAlt srv)

/-- Compile a named stateless `ApiGroup.Server` into a plain `PFunctor.Handler`. -/
def toPFunctorHandler {G : Type 1} [inst : ApiGroup.{v} G PUnit PUnit]
    {m : Type → Type v} {g : G} (srv : Server m g) :
    Handler m (HasApiSpec.toApiSpec g).toPFunctor :=
  ApiSpec.ServerT.toPFunctorHandler (inst.toAlt srv)

/-- Derive a named stateless `ApiGroup.Client` from any typed client handler. -/
def toClient {G : Type 1} [inst : ApiGroup.{v} G PUnit PUnit]
    {m : Type → Type v} {err : Type} (g : G)
    (h : Handler m ((HasApiSpec.toApiSpec g).toPFunctor.withExcept err))
    (hff : (HasApiSpec.toApiSpec g).isFocusFree = true := by rfl) :
    Client m err g :=
  inst.ofAlt ((HasApiSpec.toApiSpec g).toClient h hff)

end ApiGroup

end PolyFunServer.Api
