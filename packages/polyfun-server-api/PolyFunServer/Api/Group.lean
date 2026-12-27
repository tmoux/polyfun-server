module

public import PolyFunServer.Api.Compile

/-!
# Named record-backed route groups (`ApiGroup`)

Eliminates positional `:<|>` destructuring in both servers and derived clients by associating
a named route-group structure `G` with its compiled `ApiSpec S_in S_out` and a generic record
view `Record g F` isomorphic to `(toApiSpec g).MapAlt F`:

* `HasApiSpec G S_in S_out`: universe-free projection from a route-group value to its
  `ApiSpec S_in S_out`.
* `ApiGroup G S_in S_out`: extends `HasApiSpec` with the bijection between `Record g F` and
  `(toApiSpec g).MapAlt F` for any endpoint family `F : Endpoint S_in S_out → Type v`.
* `PrefixedPath G`: prepends literal path segments to a route group while keeping its `Record`
  projection flat (no extra wrapper field).
* `Focused S_in S_out P Q G` and `Focused.guardBorrow`: applies an affine state optic
  `(preview, update)` to a route group while keeping its `Record` projection flat.
* `ApiGroup.Server`, `ApiGroup.ServerWithCtx`, `ApiGroup.Client`, `ApiGroup.toServer`,
  `ApiGroup.toHandlerWithCtx`, `ApiGroup.toPFunctorHandler`, `ApiGroup.toClient`.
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
  /-- Field-named record mapping each route in `g` through endpoint family `F`. -/
  Record : G → (Endpoint S_in S_out → Type v') → Type v'
  /-- Pack a named record into the positional `HandlerAlt` tree. -/
  toAlt : ∀ {g : G} {F : Endpoint S_in S_out → Type v'},
    Record g F → (HasApiSpec.toApiSpec g).MapAlt F
  /-- Unpack a positional `HandlerAlt` tree into a named record. -/
  ofAlt : ∀ {g : G} {F : Endpoint S_in S_out → Type v'},
    (HasApiSpec.toApiSpec g).MapAlt F → Record g F
  /-- `toAlt` is a right inverse of `ofAlt`. -/
  toAlt_ofAlt : ∀ {g : G} {F : Endpoint S_in S_out → Type v'}
    (x : (HasApiSpec.toApiSpec g).MapAlt F), toAlt (ofAlt x) = x
  /-- `ofAlt` is a left inverse of `toAlt`. -/
  ofAlt_toAlt : ∀ {g : G} {F : Endpoint S_in S_out → Type v'}
    (r : Record g F), ofAlt (toAlt r) = r

/-- Every single `Endpoint S_in S_out` has a trivial `HasApiSpec`. -/
@[api_spec_simp] instance instHasApiSpecEndpoint {S_in S_out : Type} :
    HasApiSpec (Endpoint S_in S_out) S_in S_out where
  toApiSpec := ApiSpec.endpoint

/-- Every single `Endpoint S_in S_out` is trivially an `ApiGroup`. -/
instance instApiGroupEndpoint {S_in S_out : Type} :
    ApiGroup.{v} (Endpoint S_in S_out) S_in S_out where
  Record ep F := F ep
  toAlt := id
  ofAlt := id
  toAlt_ofAlt _ := rfl
  ofAlt_toAlt _ := rfl

/-! ## Tree-mapping helpers for `prefixSeg`, `prefixPath`, and `focus` -/

namespace ApiSpec

/-- Map `MapAlt` across `ApiSpec.prefixSeg`. -/
def mapAltPrefixSeg {S_in S_out : Type} (seg : String) {F : Endpoint S_in S_out → Type v} :
    ∀ {api : ApiSpec S_in S_out},
      api.MapAlt (fun ep ↦ F (ep.prependLit seg)) → (api.prefixSeg seg).MapAlt F
  | .empty, _ => PUnit.unit
  | .endpoint _, x => x
  | .alt _ _, ⟨l, r⟩ => ⟨mapAltPrefixSeg seg l, mapAltPrefixSeg seg r⟩

/-- Unmap `MapAlt` across `ApiSpec.prefixSeg`. -/
def unmapAltPrefixSeg {S_in S_out : Type} (seg : String) {F : Endpoint S_in S_out → Type v} :
    ∀ {api : ApiSpec S_in S_out},
      (api.prefixSeg seg).MapAlt F → api.MapAlt (fun ep ↦ F (ep.prependLit seg))
  | .empty, _ => PUnit.unit
  | .endpoint _, x => x
  | .alt _ _, ⟨l, r⟩ => ⟨unmapAltPrefixSeg seg l, unmapAltPrefixSeg seg r⟩

@[simp] theorem mapAltPrefixSeg_unmap {S_in S_out : Type} (seg : String)
    {F : Endpoint S_in S_out → Type v} :
    ∀ {api : ApiSpec S_in S_out} (x : (api.prefixSeg seg).MapAlt F),
      mapAltPrefixSeg seg (unmapAltPrefixSeg seg x) = x
  | .empty, PUnit.unit => rfl
  | .endpoint _, _ => rfl
  | .alt _ _, ⟨l, r⟩ =>
    congrArg₂ HandlerAlt.mk (mapAltPrefixSeg_unmap seg l) (mapAltPrefixSeg_unmap seg r)

@[simp] theorem unmapAltPrefixSeg_map {S_in S_out : Type} (seg : String)
    {F : Endpoint S_in S_out → Type v} :
    ∀ {api : ApiSpec S_in S_out} (x : api.MapAlt (fun ep ↦ F (ep.prependLit seg))),
      unmapAltPrefixSeg seg (mapAltPrefixSeg seg x) = x
  | .empty, PUnit.unit => rfl
  | .endpoint _, _ => rfl
  | .alt _ _, ⟨l, r⟩ =>
    congrArg₂ HandlerAlt.mk (unmapAltPrefixSeg_map seg l) (unmapAltPrefixSeg_map seg r)

/-- Map `MapAlt` across `ApiSpec.prefixPath`. -/
def mapAltPrefixPath {S_in S_out : Type} {F : Endpoint S_in S_out → Type v} :
    ∀ (segs : List String) {api : ApiSpec S_in S_out},
      api.MapAlt (fun ep ↦ F (segs.foldr Endpoint.prependLit ep)) →
      (api.prefixPath segs).MapAlt F
  | [], _, x => x
  | seg :: rest, _, x =>
    mapAltPrefixSeg seg (mapAltPrefixPath rest (F := fun ep ↦ F (ep.prependLit seg)) x)

/-- Unmap `MapAlt` across `ApiSpec.prefixPath`. -/
def unmapAltPrefixPath {S_in S_out : Type} {F : Endpoint S_in S_out → Type v} :
    ∀ (segs : List String) {api : ApiSpec S_in S_out},
      (api.prefixPath segs).MapAlt F →
      api.MapAlt (fun ep ↦ F (segs.foldr Endpoint.prependLit ep))
  | [], _, x => x
  | seg :: rest, _, x =>
    unmapAltPrefixPath rest (F := fun ep ↦ F (ep.prependLit seg)) (unmapAltPrefixSeg seg x)

@[simp] theorem mapAltPrefixPath_unmap {S_in S_out : Type} {F : Endpoint S_in S_out → Type v} :
    ∀ (segs : List String) {api : ApiSpec S_in S_out} (x : (api.prefixPath segs).MapAlt F),
      mapAltPrefixPath segs (unmapAltPrefixPath segs x) = x
  | [], _, _ => rfl
  | seg :: rest, api, x => by
    dsimp only [mapAltPrefixPath, unmapAltPrefixPath]
    rw [mapAltPrefixPath_unmap rest (F := fun ep ↦ F (ep.prependLit seg))]
    exact mapAltPrefixSeg_unmap seg (api := api.prefixPath rest) x

@[simp] theorem unmapAltPrefixPath_map {S_in S_out : Type} {F : Endpoint S_in S_out → Type v} :
    ∀ (segs : List String) {api : ApiSpec S_in S_out}
      (x : api.MapAlt (fun ep ↦ F (segs.foldr Endpoint.prependLit ep))),
      unmapAltPrefixPath segs (mapAltPrefixPath segs x) = x
  | [], _, _ => rfl
  | seg :: rest, api, x => by
    dsimp only [mapAltPrefixPath, unmapAltPrefixPath]
    exact (congrArg (unmapAltPrefixPath rest (F := fun ep ↦ F (ep.prependLit seg)))
      (unmapAltPrefixSeg_map seg (api := api.prefixPath rest) _)).trans
      (unmapAltPrefixPath_map rest (F := fun ep ↦ F (ep.prependLit seg)) x)

/-- Map `MapAlt` across `ApiSpec.focus`. -/
def mapAltFocus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q)
    {F : Endpoint P Q → Type v} :
    ∀ {api : ApiSpec S_in S_out},
      api.MapAlt (fun ep ↦ F (ep.focus preview update)) →
      (api.focus preview update).MapAlt F
  | .empty, _ => PUnit.unit
  | .endpoint _, x => x
  | .alt _ _, ⟨l, r⟩ => ⟨mapAltFocus preview update l, mapAltFocus preview update r⟩

/-- Unmap `MapAlt` across `ApiSpec.focus`. -/
def unmapAltFocus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q)
    {F : Endpoint P Q → Type v} :
    ∀ {api : ApiSpec S_in S_out},
      (api.focus preview update).MapAlt F →
      api.MapAlt (fun ep ↦ F (ep.focus preview update))
  | .empty, _ => PUnit.unit
  | .endpoint _, x => x
  | .alt _ _, ⟨l, r⟩ => ⟨unmapAltFocus preview update l, unmapAltFocus preview update r⟩

@[simp] theorem mapAltFocus_unmap {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q) {F : Endpoint P Q → Type v} :
    ∀ {api : ApiSpec S_in S_out} (x : (api.focus preview update).MapAlt F),
      mapAltFocus preview update (unmapAltFocus preview update x) = x
  | .empty, PUnit.unit => rfl
  | .endpoint _, _ => rfl
  | .alt _ _, ⟨l, r⟩ =>
    congrArg₂ HandlerAlt.mk (mapAltFocus_unmap preview update l)
      (mapAltFocus_unmap preview update r)

@[simp] theorem unmapAltFocus_map {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q) {F : Endpoint P Q → Type v} :
    ∀ {api : ApiSpec S_in S_out} (x : api.MapAlt (fun ep ↦ F (ep.focus preview update))),
      unmapAltFocus preview update (mapAltFocus preview update x) = x
  | .empty, PUnit.unit => rfl
  | .endpoint _, _ => rfl
  | .alt _ _, ⟨l, r⟩ =>
    congrArg₂ HandlerAlt.mk (unmapAltFocus_map preview update l)
      (unmapAltFocus_map preview update r)

end ApiSpec

/-! ## Flat-projection wrappers (`PrefixedPath`, `Focused`) -/

/-- Prepend literal path segments `segs` to a route group `inner` while keeping its `Record`
field projection flat. -/
structure PrefixedPath (G : Type 1) : Type 1 where
  /-- Literal path segments prepended in declaration order. -/
  segs : List String
  /-- Inner route group. -/
  inner : G

@[api_spec_simp] instance instHasApiSpecPrefixedPath {G : Type 1} {S_in S_out : Type}
    [inst : HasApiSpec G S_in S_out] :
    HasApiSpec (PrefixedPath G) S_in S_out where
  toApiSpec w := (inst.toApiSpec w.inner).prefixPath w.segs

instance instApiGroupPrefixedPath {G : Type 1} {S_in S_out : Type}
    [inst : ApiGroup.{v} G S_in S_out] :
    ApiGroup.{v} (PrefixedPath G) S_in S_out where
  Record w F := inst.Record w.inner fun ep ↦ F (w.segs.foldr Endpoint.prependLit ep)
  toAlt {w _} r := ApiSpec.mapAltPrefixPath w.segs (inst.toAlt r)
  ofAlt {w _} x := inst.ofAlt (ApiSpec.unmapAltPrefixPath w.segs x)
  toAlt_ofAlt {w _} x := by
    rw [inst.toAlt_ofAlt, ApiSpec.mapAltPrefixPath_unmap]
  ofAlt_toAlt {w _} r := by
    rw [ApiSpec.unmapAltPrefixPath_map, inst.ofAlt_toAlt]

/-- Focus a route group `inner` along an affine state optic `(preview, update)` while keeping
its `Record` field projection flat. -/
structure Focused (S_in S_out P Q : Type) (G : Type 1) : Type 1 where
  /-- Partial state projection. -/
  preview : P → Option S_in
  /-- State update function. -/
  update : P → S_out → Q
  /-- Inner route group. -/
  inner : G

/-- Convenience constructor scoping a read-only (`.borrow`) route group written over `g.Ctx`
under guard `g`, leaving outer state `S` unchanged. -/
@[api_spec_simp] def Focused.guardBorrow {S : Type} {G : Type 1} (g : StateGuard S) (inner : G) :
    Focused g.Ctx g.Ctx S S G where
  preview := g.check
  update s _ := s
  inner := inner

@[api_spec_simp] instance instHasApiSpecFocused {S_in S_out P Q : Type} {G : Type 1}
    [inst : HasApiSpec G S_in S_out] :
    HasApiSpec (Focused S_in S_out P Q G) P Q where
  toApiSpec w := (inst.toApiSpec w.inner).focus w.preview w.update

instance instApiGroupFocused {S_in S_out P Q : Type} {G : Type 1}
    [inst : ApiGroup.{v} G S_in S_out] :
    ApiGroup.{v} (Focused S_in S_out P Q G) P Q where
  Record w F := inst.Record w.inner fun ep ↦ F (ep.focus w.preview w.update)
  toAlt {w _} r := ApiSpec.mapAltFocus w.preview w.update (inst.toAlt r)
  ofAlt {w _} x := inst.ofAlt (ApiSpec.unmapAltFocus w.preview w.update x)
  toAlt_ofAlt {w _} x := by
    rw [inst.toAlt_ofAlt, ApiSpec.mapAltFocus_unmap]
  ofAlt_toAlt {w _} r := by
    rw [ApiSpec.unmapAltFocus_map, inst.ofAlt_toAlt]

/-! ## Named server and client aliases on `ApiGroup` -/

namespace ApiGroup

/-- Named handler record for a route group `g`. -/
abbrev Server {G : Type 1} {S_in S_out : Type} [inst : ApiGroup.{v} G S_in S_out]
    (m : Type → Type v) (g : G) : Type v :=
  inst.Record g (Endpoint.HandlerT m)

/-- Named context-aware handler record receiving `ctx : Ctx` on every endpoint. -/
abbrev ServerWithCtx {G : Type 1} {S_in S_out : Type} [inst : ApiGroup.{v} G S_in S_out]
    (Ctx : Type) (m : Type → Type v) (g : G) : Type v :=
  inst.Record g (Endpoint.HandlerWithCtxT Ctx m)

/-- Named client record for a stateless route group `g`. -/
abbrev Client {G : Type 1} [inst : ApiGroup.{v} G PUnit PUnit]
    (m : Type → Type v) (err : Type) (g : G) : Type v :=
  inst.Record g (Endpoint.ClientT m err)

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
    (h : Handler m ((HasApiSpec.toApiSpec g).toPFunctor.withExcept err)) :
    Client m err g :=
  inst.ofAlt ((HasApiSpec.toApiSpec g).toClient h)

end ApiGroup

end PolyFunServer.Api
