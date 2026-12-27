module

public import PolyFun.PFunctor.Handler.Free
public import PolyFun.PFunctor.Handler.Sum
public import PolyFun.PFunctor.Handler.Stateful.Link

/-!
# Middleware as free handlers

A **middleware** implements the API `Outer` that clients see by running programs against the
API `Inner` provided by the next layer down. For each outer request it may make any number of
inner calls, branch on their answers, and then produce an outer answer. That is a free handler
`PFunctor.Handler (PFunctor.FreeM Inner) Outer`, so composition and identity laws are inherited
directly from `PFunctor.Handler`:

* `PFunctor.Handler.comp` is both putting a middleware in front of a server (target monad `m`)
  and chaining two middleware (target monad `FreeM _`); `Middleware.apply` and
  `Middleware.andThen` are abbreviations for it.
* `PFunctor.Handler.comp_assoc`, `id_comp`, `comp_id`, and `liftM_comp` are the category laws.
* `PFunctor.Handler.ofLens` embeds lenses (renaming requests, projecting answers) as middleware
  that make exactly one inner call.

Stateful middleware (caches, client-side token holders, in-memory reference backends) are
state-separating packages `PFunctor.Handler.Stateful`, composed with
`PFunctor.Handler.Stateful.link`.

## Main definitions

* `Middleware Outer Inner`, `StatefulMiddleware Outer Inner S`.
* `Middleware.apply`, `Middleware.andThen`, `Middleware.ofLens`: application, pipeline
  composition, and lens embedding.
* `Middleware.sumMap`, `Middleware.onLeft`, `Middleware.onRight`: apply middleware to summands
  of a coproduct API.
* `WithCtx Ctx Api`: an API whose requests carry request-scoped context, with `forget`,
  `ignoring`, `provide`, `map`, and `curryEquiv`.

## Main statements

* `Middleware.apply_andThen`, `Middleware.liftM_apply`: running through a pipeline.
* `Middleware.sumMap_apply`, `Middleware.sumMap_id`, `Middleware.sumMap_andThen`: functoriality
  and routing of coproduct middleware, specialized to `onLeft` and `onRight`.
-/

@[expose] public section

universe u v uA uA' uA'' uR uR' uC uC₁ uC₂

namespace PolyFunServer.Core

open PFunctor

/-- A middleware implementing the API `Outer` by running programs over the API `Inner`.
The argument order follows `PFunctor.Handler`: the interface first. -/
abbrev Middleware (Outer : PFunctor.{uA, u}) (Inner : PFunctor.{uA', u}) :=
  Handler (FreeM Inner) Outer

/-- A middleware with private state `S`: a state-separating package exporting `Outer` and
importing `Inner`. -/
abbrev StatefulMiddleware (Outer : PFunctor.{uA, u}) (Inner : PFunctor.{uA', u}) (S : Type u) :=
  Handler.Stateful (FreeM Inner) S Outer

namespace Middleware

variable {Outer : PFunctor.{uA, u}} {Inner : PFunctor.{uA', u}} {Core : PFunctor.{uA'', u}}

/-- Put a middleware in front of a server for its inner API. -/
abbrev apply {m : Type u → Type v} [Monad m] (mw : Middleware Outer Inner)
    (server : Handler m Inner) : Handler m Outer :=
  Handler.comp server mw

/-- Pipeline composition in request order: `outer.andThen inner` handles each request with
`outer` first, and `outer`'s inner calls are handled by `inner`. -/
abbrev andThen (outer : Middleware Outer Inner) (inner : Middleware Inner Core) :
    Middleware Outer Core :=
  Handler.comp inner outer

/-- The identity middleware forwards every call unchanged. -/
abbrev id (Api : PFunctor.{uA, u}) : Middleware Api Api := Handler.id Api

/-- Embed a polynomial lens as a single-call middleware. -/
abbrev ofLens (l : Lens Outer Inner) : Middleware Outer Inner := Handler.ofLens l

@[simp] theorem ofLens_apply {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (l : Lens Outer Inner) (server : Handler m Inner) :
    (ofLens l).apply server = server.comapLens l :=
  Handler.comp_ofLens server l

/-- Running a program through `mw.apply server` runs it through `mw` and then through
`server`. -/
theorem liftM_apply {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (mw : Middleware Outer Inner) (server : Handler m Inner) {α : Type u}
    (x : FreeM Outer α) :
    x.liftM (mw.apply server) = (x.liftM mw).liftM server :=
  Handler.liftM_comp server mw x

/-- Applying a pipeline applies its stages from the inside out. -/
theorem apply_andThen {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (outer : Middleware Outer Inner) (inner : Middleware Inner Core) (server : Handler m Core) :
    (outer.andThen inner).apply server = outer.apply (inner.apply server) :=
  (Handler.comp_assoc server inner outer).symm

/-- Pipeline composition is associative. -/
theorem andThen_assoc {Last : PFunctor.{uR, u}} (a : Middleware Outer Inner)
    (b : Middleware Inner Core) (c : Middleware Core Last) :
    (a.andThen b).andThen c = a.andThen (b.andThen c) :=
  (Handler.comp_assoc c b a).symm

theorem id_andThen (mw : Middleware Outer Inner) :
    (Middleware.id Outer).andThen mw = mw :=
  Handler.comp_id mw

theorem andThen_id (mw : Middleware Outer Inner) :
    mw.andThen (Middleware.id Inner) = mw :=
  Handler.id_comp mw

theorem id_apply {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (server : Handler m Outer) : (Middleware.id Outer).apply server = server :=
  Handler.comp_id server

/-- Apply `left` to the left summand and `right` to the right summand of a coproduct API. -/
def sumMap {L₁ : PFunctor.{uA, u}} {L₂ : PFunctor.{uA', u}}
    {R₁ : PFunctor.{uR, u}} {R₂ : PFunctor.{uR', u}}
    (left : Middleware L₁ L₂) (right : Middleware R₁ R₂) :
    Middleware (L₁ + R₁ : PFunctor.{max uA uR, u}) (L₂ + R₂ : PFunctor.{max uA' uR', u}) :=
  Handler.sum
    ⟨fun a ↦ (left a).mapLens Lens.inl⟩
    ⟨fun b ↦ (right b).mapLens Lens.inr⟩

@[simp] theorem sumMap_inl {L₁ : PFunctor.{uA, u}} {L₂ : PFunctor.{uA', u}}
    {R₁ : PFunctor.{uR, u}} {R₂ : PFunctor.{uR', u}}
    (left : Middleware L₁ L₂) (right : Middleware R₁ R₂) (a : L₁.A) :
    sumMap left right (.inl a) = (left a).mapLens Lens.inl := rfl

@[simp] theorem sumMap_inr {L₁ : PFunctor.{uA, u}} {L₂ : PFunctor.{uA', u}}
    {R₁ : PFunctor.{uR, u}} {R₂ : PFunctor.{uR', u}}
    (left : Middleware L₁ L₂) (right : Middleware R₁ R₂) (b : R₁.A) :
    sumMap left right (.inr b) = (right b).mapLens Lens.inr := rfl

/-- `sumMap` applies each middleware to its corresponding component server. -/
theorem sumMap_apply {L₁ : PFunctor.{uA, u}} {L₂ : PFunctor.{uA', u}}
    {R₁ : PFunctor.{uR, u}} {R₂ : PFunctor.{uR', u}}
    {m : Type u → Type v} [Monad m]
    (left : Middleware L₁ L₂) (right : Middleware R₁ R₂)
    (srvL : Handler m L₂) (srvR : Handler m R₂) :
    (sumMap left right).apply (Handler.sum srvL srvR) =
      Handler.sum (left.apply srvL) (right.apply srvR) := by
  ext a
  cases a with
  | inl a => exact Handler.liftM_sum_mapLens_inl srvL srvR (left a)
  | inr b => exact Handler.liftM_sum_mapLens_inr srvL srvR (right b)

@[simp] theorem sumMap_id (L : PFunctor.{uA, u}) (R : PFunctor.{uR, u}) :
    sumMap (Middleware.id L) (Middleware.id R) =
      Middleware.id (L + R : PFunctor.{max uA uR, u}) := by
  ext a
  cases a <;> rfl

theorem sumMap_andThen {L₁ : PFunctor.{uA, u}} {L₂ : PFunctor.{uA', u}}
    {L₃ : PFunctor.{uA'', u}} {R₁ : PFunctor.{uR, u}} {R₂ : PFunctor.{uR', u}}
    {R₃ : PFunctor.{uC, u}}
    (l₁ : Middleware L₁ L₂) (r₁ : Middleware R₁ R₂)
    (l₂ : Middleware L₂ L₃) (r₂ : Middleware R₂ R₃) :
    (sumMap l₁ r₁).andThen (sumMap l₂ r₂) = sumMap (l₁.andThen l₂) (r₁.andThen r₂) := by
  ext a
  cases a with
  | inl a =>
      simp only [Handler.comp_apply, sumMap_inl]
      rw [sumMap, Handler.liftM_sum_mapLens_inl]
      rw [← Handler.liftM_ofLens Lens.inl ((l₁ a).liftM l₂), ← Handler.liftM_comp]
      congr 1; ext x; exact (Handler.liftM_ofLens Lens.inl (l₂ x)).symm
  | inr b =>
      simp only [Handler.comp_apply, sumMap_inr]
      rw [sumMap, Handler.liftM_sum_mapLens_inr]
      rw [← Handler.liftM_ofLens Lens.inr ((r₁ b).liftM r₂), ← Handler.liftM_comp]
      congr 1; ext y; exact (Handler.liftM_ofLens Lens.inr (r₂ y)).symm

/-- Apply `mw` to the left summand of a coproduct API and forward the right summand
unchanged, making the enabled subset of endpoints explicit in the types. -/
abbrev onLeft {R : PFunctor.{uR, u}} (mw : Middleware Outer Inner) :
    Middleware (Outer + R : PFunctor.{max uA uR, u}) (Inner + R : PFunctor.{max uA' uR, u}) :=
  sumMap mw (Middleware.id R)

/-- Apply `mw` to the right summand of a coproduct API and forward the left summand
unchanged. -/
abbrev onRight {L : PFunctor.{uR, u}} (mw : Middleware Outer Inner) :
    Middleware (L + Outer : PFunctor.{max uR uA, u}) (L + Inner : PFunctor.{max uR uA', u}) :=
  sumMap (Middleware.id L) mw

@[simp] theorem onLeft_id {R : PFunctor.{uR, u}} :
    onLeft (R := R) (Middleware.id Outer) =
      Middleware.id (Outer + R : PFunctor.{max uA uR, u}) :=
  sumMap_id Outer R

@[simp] theorem onRight_id {L : PFunctor.{uR, u}} :
    onRight (L := L) (Middleware.id Outer) =
      Middleware.id (L + Outer : PFunctor.{max uR uA, u}) :=
  sumMap_id L Outer

theorem onLeft_apply {R : PFunctor.{uR, u}} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (mw : Middleware Outer Inner) (left : Handler m Inner) (right : Handler m R) :
    (onLeft mw).apply (Handler.sum left right) = Handler.sum (mw.apply left) right := by
  rw [onLeft, sumMap_apply, id_apply]

theorem onRight_apply {L : PFunctor.{uR, u}} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (mw : Middleware Outer Inner) (left : Handler m L) (right : Handler m Inner) :
    (onRight mw).apply (Handler.sum left right) = Handler.sum left (mw.apply right) := by
  rw [onRight, sumMap_apply, id_apply]

theorem onLeft_andThen {R : PFunctor.{uR, u}}
    (outer : Middleware Outer Inner) (inner : Middleware Inner Core) :
    (onLeft (R := R) outer).andThen (onLeft inner) = onLeft (outer.andThen inner) := by
  simp [onLeft, sumMap_andThen]

theorem onRight_andThen {L : PFunctor.{uR, u}}
    (outer : Middleware Outer Inner) (inner : Middleware Inner Core) :
    (onRight (L := L) outer).andThen (onRight inner) = onRight (outer.andThen inner) := by
  simp [onRight, sumMap_andThen]

end Middleware

/-! ## Request-scoped context -/

/-- An API whose requests carry request-scoped context of type `Ctx` (such as an authenticated
principal or client address) while answers are unchanged. Up to the trivial `PUnit` factor in
answers it is the tensor `linear Ctx ⊗ Api`. -/
abbrev WithCtx (Ctx : Type uC) (Api : PFunctor.{uA, u}) : PFunctor.{max uC uA, u} where
  A := Ctx × Api.A
  B a := Api.B a.2

namespace WithCtx

/-- Forget the context of a request. -/
@[simps] def forget (Ctx : Type uC) (Api : PFunctor.{uA, u}) : Lens (WithCtx Ctx Api) Api :=
  Lens.mk Prod.snd fun _ b ↦ b

/-- A server that ignores the context. -/
abbrev ignoring {m : Type u → Type v} [Functor m] (Ctx : Type uC) {Api : PFunctor.{uA, u}}
    (server : Handler m Api) : Handler m (WithCtx Ctx Api) :=
  server.comapLens (forget Ctx Api)

/-- Lens supplying a fixed context value to every request of `Api`. -/
@[simps] def provide {Ctx : Type uC} (Api : PFunctor.{uA, u}) (ctx : Ctx) :
    Lens Api (WithCtx Ctx Api) :=
  Lens.mk (fun a ↦ (ctx, a)) fun _ b ↦ b

/-- Pull back request-scoped context along a function `f : Ctx₁ → Ctx₂`. -/
@[simps] def map {Ctx₁ : Type uC₁} {Ctx₂ : Type uC₂} (Api : PFunctor.{uA, u})
    (f : Ctx₁ → Ctx₂) : Lens (WithCtx Ctx₁ Api) (WithCtx Ctx₂ Api) :=
  Lens.mk (fun p ↦ (f p.1, p.2)) fun _ b ↦ b

/-- Equivalence between handlers accepting request context and context-indexed handler
families. -/
@[simps] def curryEquiv (Ctx : Type uC) (Api : PFunctor.{uA, u}) {m : Type u → Type v} :
    Handler m (WithCtx Ctx Api) ≃ (Ctx → Handler m Api) where
  toFun h ctx := ⟨fun a ↦ h (ctx, a)⟩
  invFun f := ⟨fun p ↦ f p.1 p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end WithCtx

end PolyFunServer.Core
