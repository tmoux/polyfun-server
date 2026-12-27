module

public import PolyFunServer.Api.Endpoint
public meta import Lean.Meta.Tactic.Simp.Attr

/-!
# First-class HTTP API specifications (`ApiSpec`)

Composes `Endpoint S_in S_out` values into coproduct trees `ApiSpec S_in S_out`, providing:

* Affine state optics (`ApiSpec.focus`, `ApiSpec.guardBorrow`).
* Uniform path/part prefixing (`prefixSeg`, `prefixPart`, `prefixPath`).
* Generic tree mapping (`ApiSpec.MapAlt`) backing `ServerT`, `ServerWithCtxT`, `ClientT`, and
  `SessionClientT` with zero duplicated recursion.
* `NeverBorrow` and `BorrowStays` typeclasses plus the `api_borrow_stays` tactic.
* Scoped `:>` and `:<|>` combinator notation across `Endpoint`, `ApiSpec`, and `HandlerAlt`.
-/

@[expose] public section

namespace PolyFunServer.Api

universe u v w

open PolyFunServer.Core

/-- Simp extension collecting `ApiGroup` / `HasApiSpec` unfolding rules so `api_lawful` and
`api_borrow_stays` decompose named route groups automatically. -/
public meta initialize apiSpecSimpExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `api_spec_simp
    "unfolding rules for ApiGroup and HasApiSpec definitions"

/-- First-class inductive specification of an HTTP API transitioning from `S_in` to `S_out`.
Defaults to stateless (`S_in := PUnit`, `S_out := S_in`). -/
inductive ApiSpec (S_in : Type := PUnit) (S_out : Type := S_in) : Type 1 where
  /-- Empty API exposing no endpoints. -/
  | empty : ApiSpec S_in S_out
  /-- A single HTTP endpoint. -/
  | endpoint (ep : Endpoint S_in S_out) : ApiSpec S_in S_out
  /-- Coproduct (route alternation) of two sub-APIs. -/
  | alt (left right : ApiSpec S_in S_out) : ApiSpec S_in S_out

instance {S_in S_out : Type} : Coe (Endpoint S_in S_out) (ApiSpec S_in S_out) :=
  ⟨ApiSpec.endpoint⟩

/-- Pairing wrapper for combining endpoint handlers or client functions with `:<|>`. -/
structure HandlerAlt (α : Type u) (β : Type v) where
  /-- Left alternative. -/
  left : α
  /-- Right alternative. -/
  right : β

namespace ApiSpec

/-- Map a family `F : Endpoint S_in S_out → Type v` over the `:<|>` tree structure of an
`ApiSpec`, producing a right-nested `HandlerAlt` tree. Unifies `ServerT`, `ServerWithCtxT`,
`ClientT`, and `SessionClientT`. -/
@[reducible] def MapAlt {S_in S_out : Type} (F : Endpoint S_in S_out → Type v) :
    ApiSpec S_in S_out → Type v
  | .empty => PUnit
  | .endpoint ep => F ep
  | .alt l r => HandlerAlt (MapAlt F l) (MapAlt F r)

/-- Lift an entire API specification along an affine state focus `(preview, update)`. -/
def focus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q) :
    ApiSpec S_in S_out → ApiSpec P Q
  | .empty => .empty
  | .endpoint ep => .endpoint (ep.focus preview update)
  | .alt l r => .alt (l.focus preview update) (r.focus preview update)

/-- Prepend a single literal path segment to every endpoint in an API. -/
def prefixSeg {S_in S_out : Type} (seg : String) : ApiSpec S_in S_out → ApiSpec S_in S_out
  | .empty => .empty
  | .endpoint ep => .endpoint (ep.prependLit seg)
  | .alt l r => .alt (l.prefixSeg seg) (r.prefixSeg seg)

/-- Prepend a `RoutePart` to every endpoint in an API. -/
def prefixPart {S_in S_out : Type} (part : RoutePart) : ApiSpec S_in S_out → ApiSpec S_in S_out
  | .empty => .empty
  | .endpoint ep => .endpoint (ep.prependPart part)
  | .alt l r => .alt (l.prefixPart part) (r.prefixPart part)

/-- Prepend a list of literal path segments to every endpoint in an API. -/
def prefixPath {S_in S_out : Type} (segs : List String) (api : ApiSpec S_in S_out) :
    ApiSpec S_in S_out :=
  segs.foldr prefixSeg api

/-- Scope a read-only (`.borrow`) sub-API written over context type `g.Ctx` under guard `g`,
leaving the outer state `S` unchanged. Specializes `ApiSpec.focus g.check (fun s _ ↦ s)`. -/
abbrev guardBorrow {S : Type} (g : StateGuard S) (api : ApiSpec g.Ctx) : ApiSpec S :=
  api.focus g.check (fun s _ ↦ s)

/-- Flatten all endpoints in declaration order. -/
def endpoints {S_in S_out : Type} : ApiSpec S_in S_out → List (Endpoint S_in S_out)
  | .empty => []
  | .endpoint ep => [ep]
  | .alt l r => l.endpoints ++ r.endpoints

@[simp] theorem endpoints_focus {S_in S_out P Q : Type} (preview : P → Option S_in)
    (update : P → S_out → Q) (api : ApiSpec S_in S_out) :
    (api.focus preview update).endpoints = api.endpoints.map (Endpoint.focus preview update) := by
  induction api with
  | empty => rfl
  | endpoint _ => rfl
  | alt _ _ ihl ihr => simp [focus, endpoints, ihl, ihr]

@[simp] theorem endpoints_prefixSeg {S_in S_out : Type} (seg : String)
    (api : ApiSpec S_in S_out) :
    (api.prefixSeg seg).endpoints = api.endpoints.map (Endpoint.prependLit seg) := by
  induction api with
  | empty => rfl
  | endpoint _ => rfl
  | alt _ _ ihl ihr => simp [prefixSeg, endpoints, ihl, ihr]

@[simp] theorem endpoints_prefixPart {S_in S_out : Type} (part : RoutePart)
    (api : ApiSpec S_in S_out) :
    (api.prefixPart part).endpoints = api.endpoints.map (Endpoint.prependPart part) := by
  induction api with
  | empty => rfl
  | endpoint _ => rfl
  | alt _ _ ihl ihr => simp [prefixPart, endpoints, ihl, ihr]

/-- Flatten only endpoints whose state guard matches `s`. -/
def activeEndpoints {S_in S_out : Type} (api : ApiSpec S_in S_out) (s : S_in) :
    List (Endpoint S_in S_out) :=
  api.endpoints.filter fun ep ↦ (ep.guard.check s).isSome

/-- Proposition that every endpoint in `api` uses a non-`.borrow` token policy (`.consume` or
`.spawn`). -/
class NeverBorrow {S_in S_out : Type} (api : ApiSpec S_in S_out) : Prop where
  /-- Every endpoint in `api` satisfies `Endpoint.NeverBorrow`. -/
  never : ∀ ep ∈ api.endpoints, ep.NeverBorrow

namespace NeverBorrow

instance instEmpty {S_in S_out : Type} :
    (ApiSpec.empty (S_in := S_in) (S_out := S_out)).NeverBorrow where
  never _ h := by simp [ApiSpec.endpoints] at h

instance instEndpoint {S_in S_out : Type} (ep : Endpoint S_in S_out) [h : ep.NeverBorrow] :
    (ApiSpec.endpoint ep).NeverBorrow where
  never ep' hmem := by
    simp only [ApiSpec.endpoints, List.mem_singleton] at hmem
    exact hmem ▸ h

instance instAlt {S_in S_out : Type} (l r : ApiSpec S_in S_out)
    [hl : l.NeverBorrow] [hr : r.NeverBorrow] :
    (ApiSpec.alt l r).NeverBorrow where
  never ep hmem := by
    simp only [ApiSpec.endpoints, List.mem_append] at hmem
    exact hmem.elim (hl.never ep) (hr.never ep)

instance prefixSeg {S_in S_out : Type} (seg : String) (api : ApiSpec S_in S_out)
    [h : api.NeverBorrow] : (api.prefixSeg seg).NeverBorrow where
  never _ hmem := by
    rcases List.mem_map.mp (endpoints_prefixSeg seg api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact ⟨(h.never ep hep).usage_ne_borrow⟩

instance prefixPart {S_in S_out : Type} (part : RoutePart) (api : ApiSpec S_in S_out)
    [h : api.NeverBorrow] : (api.prefixPart part).NeverBorrow where
  never _ hmem := by
    rcases List.mem_map.mp (endpoints_prefixPart part api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact ⟨fun c p ↦ (h.never ep hep).usage_ne_borrow c _⟩

instance prefixPath {S_in S_out : Type} (segs : List String) (api : ApiSpec S_in S_out)
    [h : api.NeverBorrow] : (api.prefixPath segs).NeverBorrow := by
  induction segs with
  | nil => exact h
  | cons seg rest ih => exact @prefixSeg S_in S_out seg (api.prefixPath rest) ih

instance focus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q)
    (api : ApiSpec S_in S_out) [h : api.NeverBorrow] :
    (api.focus preview update).NeverBorrow where
  never _ hmem := by
    rcases List.mem_map.mp (endpoints_focus preview update api ▸ hmem) with ⟨ep, hep, rfl⟩
    have := h.never ep hep
    infer_instance

end NeverBorrow

/-- Proposition that every `.borrow` endpoint in an endomorphic API preserves state. -/
class BorrowStays {S : Type} (api : ApiSpec S S) : Prop where
  /-- Every endpoint in `api` satisfies `Endpoint.BorrowStays`. -/
  stay : ∀ ep ∈ api.endpoints, ep.BorrowStays

namespace BorrowStays

theorem left {S : Type} {l r : ApiSpec S S} (h : (ApiSpec.alt l r).BorrowStays) : l.BorrowStays :=
  ⟨fun ep he ↦ h.stay ep (by simp [ApiSpec.endpoints, he])⟩

theorem right {S : Type} {l r : ApiSpec S S} (h : (ApiSpec.alt l r).BorrowStays) : r.BorrowStays :=
  ⟨fun ep he ↦ h.stay ep (by simp [ApiSpec.endpoints, he])⟩

theorem ofEndpoint {S : Type} {ep : Endpoint S S} (h : (ApiSpec.endpoint ep).BorrowStays) :
    ep.BorrowStays :=
  h.stay ep (by simp [ApiSpec.endpoints])

instance instEmpty {S : Type} : (ApiSpec.empty (S_in := S) (S_out := S)).BorrowStays where
  stay _ h := by simp [ApiSpec.endpoints] at h

instance instEndpoint {S : Type} (ep : Endpoint S S) [h : ep.BorrowStays] :
    (ApiSpec.endpoint ep).BorrowStays where
  stay ep' hmem := by
    simp only [ApiSpec.endpoints, List.mem_singleton] at hmem
    exact hmem ▸ h

instance instAlt {S : Type} (l r : ApiSpec S S) [hl : l.BorrowStays] [hr : r.BorrowStays] :
    (ApiSpec.alt l r).BorrowStays where
  stay ep hmem := by
    simp only [ApiSpec.endpoints, List.mem_append] at hmem
    exact hmem.elim (hl.stay ep) (hr.stay ep)

instance prefixSeg {S : Type} (seg : String) (api : ApiSpec S S) [h : api.BorrowStays] :
    (api.prefixSeg seg).BorrowStays where
  stay _ hmem := by
    rcases List.mem_map.mp (endpoints_prefixSeg seg api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact Endpoint.BorrowStays.prependLit seg (h.stay ep hep)

instance prefixPart {S : Type} (part : RoutePart) (api : ApiSpec S S) [h : api.BorrowStays] :
    (api.prefixPart part).BorrowStays where
  stay _ hmem := by
    rcases List.mem_map.mp (endpoints_prefixPart part api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact Endpoint.BorrowStays.prependPart part (h.stay ep hep)

instance prefixPath {S : Type} (segs : List String) (api : ApiSpec S S) [h : api.BorrowStays] :
    (api.prefixPath segs).BorrowStays := by
  induction segs with
  | nil => exact h
  | cons seg rest ih => exact @prefixSeg S seg (api.prefixPath rest) ih

theorem focus {S P : Type} (preview : P → Option S) (update : P → S → P)
    (h_restore : ∀ p s, preview p = some s → update p s = p)
    {api : ApiSpec S S} (h : api.BorrowStays) : (api.focus preview update).BorrowStays where
  stay _ hmem := by
    rcases List.mem_map.mp (endpoints_focus preview update api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact Endpoint.BorrowStays.focus preview update h_restore (h.stay ep hep)

instance instFocusConst {S P : Type} (preview : P → Option S)
    (api : ApiSpec S S) [h : api.BorrowStays] :
    (api.focus preview (fun s _ ↦ s)).BorrowStays :=
  focus preview (fun s _ ↦ s) (fun _ _ _ ↦ rfl) h

instance instFocusNeverBorrow {S_in S_out P : Type} (preview : P → Option S_in)
    (update : P → S_out → P) (api : ApiSpec S_in S_out) [hc : api.NeverBorrow] :
    (api.focus preview update).BorrowStays where
  stay _ hmem := by
    rcases List.mem_map.mp (endpoints_focus preview update api ▸ hmem) with ⟨ep, hep, rfl⟩
    have := hc.never ep hep
    infer_instance

end BorrowStays

end ApiSpec

/-- Discharge `ApiSpec.BorrowStays` goals of arbitrary size by decomposing structural `ApiSpec`
combinators so each leaf endpoint runs an independent typeclass search. -/
macro (name := tacticApiBorrowStays) "api_borrow_stays" : tactic =>
  `(tactic| (
    try dsimp only [api_spec_simp]
    repeat first
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.instAlt
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.instFocusConst
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.instFocusNeverBorrow
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.prefixSeg
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.prefixPart
      | apply PolyFunServer.Api.ApiSpec.BorrowStays.prefixPath
    all_goals infer_instance))

/-! ## Scoped DSL combinators -/

/-- Typeclass backing the overloaded `:>` prefix combinator for both endpoints and sub-APIs. -/
class ApiPrefix (Pre : Type u) (Target : Type v) (Out : outParam (Type w)) where
  /-- Prepend `pre` onto `target`. -/
  prepend : Pre → Target → Out

attribute [reducible] ApiPrefix.prepend

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix RoutePart (Endpoint S_in S_out) (Endpoint S_in S_out) where
  prepend := Endpoint.prependPart

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix String (Endpoint S_in S_out) (Endpoint S_in S_out) where
  prepend := Endpoint.prependLit

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix String (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  prepend := ApiSpec.prefixSeg

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix RoutePart (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  prepend := ApiSpec.prefixPart

/-- Typeclass backing the `:<|>` route-alternation combinator across `Endpoint` and `ApiSpec`. -/
class ApiAlt (L : Type u) (R : Type v) (Out : outParam (Type w)) where
  /-- Combine two routes or API specifications as alternatives. -/
  combine : L → R → Out

attribute [reducible] ApiAlt.combine

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (ApiSpec S_in S_out) (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  combine := ApiSpec.alt

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (Endpoint S_in S_out) (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt (.endpoint l) r

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (ApiSpec S_in S_out) (Endpoint S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt l (.endpoint r)

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (Endpoint S_in S_out) (Endpoint S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt (.endpoint l) (.endpoint r)

/-- Low-priority `ApiAlt` instance allowing `:<|>` to combine handlers and clients
via `HandlerAlt` without competing with `Endpoint` / `ApiSpec` route alternation. -/
instance (priority := low) {α : Type u} {β : Type v} : ApiAlt α β (HandlerAlt α β) where
  combine := HandlerAlt.mk

namespace Notation

/-- Prepend a path segment or request extractor onto an endpoint or sub-API. -/
scoped infixr:65 " :> " => ApiPrefix.prepend

/-- Combine two endpoints or APIs as route alternatives. -/
scoped infixr:60 " :<|> " => ApiAlt.combine

end Notation

end PolyFunServer.Api
