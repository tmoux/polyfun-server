module

public import PolyFun.PFunctor.Handler.Free
public import PolyFun.PFunctor.Handler.Sum
public import PolyFun.PFunctor.Handler.Stateful.Link

/-!
# Middleware, bridges, and request-scoped context

A **middleware** implements the API `Outer` that clients see by running programs against the
API `Inner` provided by the next layer down. For each outer request it may make any number of
inner calls, branch on their answers, and then produce an outer answer. That is a free handler
`PFunctor.Handler (PFunctor.FreeM Inner) Outer`, so composition and identity laws are inherited
directly from `PFunctor.Handler`:

* `PFunctor.Handler.comp` is both putting a middleware in front of a server (target monad `m`)
  and chaining two middleware (target monad `FreeM _`); `Middleware.wrap` and
  `Middleware.andThen` are abbreviations for it.
* `PFunctor.Handler.comp_assoc`, `id_comp`, `comp_id`, and `liftM_comp` are the category laws.
* `PFunctor.Handler.ofLens` embeds lenses (renaming requests, projecting answers) as middleware
  that make exactly one inner call.

Stateful middleware (caches, client-side token holders, in-memory reference backends) are
state-separating packages `PFunctor.Handler.Stateful`, composed with
`PFunctor.Handler.Stateful.link`.

## Main definitions

* `PFunctor.withContext`: an API whose requests carry request-scoped context, with `forget`,
  `provide`, `map`, `curryEquiv`, and `PFunctor.Handler.ignoreContext`.
* `Middleware Outer Inner`, `StatefulMiddleware Outer Inner S`.
* `Middleware.wrap`, `Middleware.andThen`, `Middleware.ofLens`: wrapping, pipeline
  composition, and lens embedding.
* `Middleware.sumMap`, `Middleware.onLeft`, `Middleware.onRight`: apply middleware to summands
  of a coproduct API.
* `Bridge Front Mid Back S`: a server middleware and a client middleware meeting at `Mid`.

## Main statements

* `Middleware.wrap_andThen`, `Middleware.liftM_wrap`: running through a pipeline.
* `Middleware.sumMap_wrap`, `Middleware.sumMap_id`, `Middleware.sumMap_andThen`: functoriality
  and routing of coproduct middleware, specialized to `onLeft` and `onRight`.
-/

@[expose] public section

universe u v uA uA₁ uA₂ uA' uA'' uW uR uR' uC uC₁ uC₂

namespace PFunctor

/-- An API whose requests carry request-scoped context of type `Context` (such as an authenticated
principal or client address) while answers are unchanged. -/
abbrev withContext (P : PFunctor.{uA, u}) (Context : Type uC) : PFunctor.{max uC uA, u} where
  A := Context × P.A
  B a := P.B a.2

namespace withContext

/-- Forget the context of a request. -/
@[simps] def forget (P : PFunctor.{uA, u}) (Context : Type uC) :
    Lens (P.withContext Context) P :=
  Lens.mk Prod.snd fun _ b ↦ b

/-- Lens supplying a fixed context value to every request of `P`. -/
@[simps] def provide {Context : Type uC} (P : PFunctor.{uA, u}) (ctx : Context) :
    Lens P (P.withContext Context) :=
  Lens.mk (fun a ↦ (ctx, a)) fun _ b ↦ b

/-- Pull back request-scoped context along a function `f : Ctx₁ → Ctx₂`. -/
@[simps] def map {Ctx₁ : Type uC₁} {Ctx₂ : Type uC₂} (P : PFunctor.{uA, u})
    (f : Ctx₁ → Ctx₂) : Lens (P.withContext Ctx₁) (P.withContext Ctx₂) :=
  Lens.mk (fun p ↦ (f p.1, p.2)) fun _ b ↦ b

/-- Equivalence between handlers accepting request context and context-indexed handler
families. -/
@[simps] def curryEquiv (P : PFunctor.{uA, u}) (Context : Type uC) {m : Type u → Type v} :
    Handler m (P.withContext Context) ≃ (Context → Handler m P) where
  toFun h ctx := ⟨fun a ↦ h (ctx, a)⟩
  invFun f := ⟨fun p ↦ f p.1 p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end withContext

/-- Lift a handler to accept and ignore request-scoped context of type `Context`. -/
@[simps] def Handler.ignoreContext {m : Type u → Type v} {P : PFunctor.{uA, u}}
    (srv : Handler m P) (Context : Type uC) : Handler m (P.withContext Context) :=
  ⟨fun p ↦ srv p.2⟩

end PFunctor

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

variable {Outer : PFunctor.{uA, u}} {Inner : PFunctor.{uA', u}} {Inner' : PFunctor.{uA'', u}}

/-- Put a middleware in front of a server for its inner API. -/
abbrev wrap {m : Type u → Type v} [Monad m] (mw : Middleware Outer Inner)
    (server : Handler m Inner) : Handler m Outer :=
  Handler.comp server mw

/-- Pipeline composition in request order: `outer.andThen inner` handles each request with
`outer` first, and `outer`'s inner calls are handled by `inner`. -/
abbrev andThen (outer : Middleware Outer Inner) (inner : Middleware Inner Inner') :
    Middleware Outer Inner' :=
  Handler.comp inner outer

/-- The identity middleware forwards every call unchanged. -/
abbrev id (Api : PFunctor.{uA, u}) : Middleware Api Api := Handler.id Api

/-- Embed a polynomial lens as a single-call middleware. -/
abbrev ofLens (l : Lens Outer Inner) : Middleware Outer Inner := Handler.ofLens l

@[simp] theorem ofLens_wrap {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (l : Lens Outer Inner) (server : Handler m Inner) :
    (ofLens l).wrap server = server.comapLens l :=
  Handler.comp_ofLens server l

/-- Running a program through `mw.wrap server` runs it through `mw` and then through
`server`. -/
theorem liftM_wrap {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (mw : Middleware Outer Inner) (server : Handler m Inner) {α : Type u}
    (x : FreeM Outer α) :
    x.liftM (mw.wrap server) = (x.liftM mw).liftM server :=
  Handler.liftM_comp server mw x

/-- Wrapping a server with a pipeline wraps it from the inside out. -/
theorem wrap_andThen {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (outer : Middleware Outer Inner) (inner : Middleware Inner Inner')
    (server : Handler m Inner') :
    (outer.andThen inner).wrap server = outer.wrap (inner.wrap server) :=
  (Handler.comp_assoc server inner outer).symm

/-- Pipeline composition is associative. -/
theorem andThen_assoc {Last : PFunctor.{uR, u}} (a : Middleware Outer Inner)
    (b : Middleware Inner Inner') (c : Middleware Inner' Last) :
    (a.andThen b).andThen c = a.andThen (b.andThen c) :=
  (Handler.comp_assoc c b a).symm

theorem id_andThen (mw : Middleware Outer Inner) :
    (Middleware.id Outer).andThen mw = mw :=
  Handler.comp_id mw

theorem andThen_id (mw : Middleware Outer Inner) :
    mw.andThen (Middleware.id Inner) = mw :=
  Handler.id_comp mw

theorem id_wrap {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (server : Handler m Outer) : (Middleware.id Outer).wrap server = server :=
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

/-- `sumMap` wraps each component server with its corresponding middleware. -/
theorem sumMap_wrap {L₁ : PFunctor.{uA, u}} {L₂ : PFunctor.{uA', u}}
    {R₁ : PFunctor.{uR, u}} {R₂ : PFunctor.{uR', u}}
    {m : Type u → Type v} [Monad m]
    (left : Middleware L₁ L₂) (right : Middleware R₁ R₂)
    (srvL : Handler m L₂) (srvR : Handler m R₂) :
    (sumMap left right).wrap (Handler.sum srvL srvR) =
      Handler.sum (left.wrap srvL) (right.wrap srvR) := by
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

theorem onLeft_id {R : PFunctor.{uR, u}} :
    onLeft (R := R) (Middleware.id Outer) =
      Middleware.id (Outer + R : PFunctor.{max uA uR, u}) :=
  sumMap_id Outer R

theorem onRight_id {L : PFunctor.{uR, u}} :
    onRight (L := L) (Middleware.id Outer) =
      Middleware.id (L + Outer : PFunctor.{max uR uA, u}) :=
  sumMap_id L Outer

theorem onLeft_wrap {R : PFunctor.{uR, u}} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (mw : Middleware Outer Inner) (left : Handler m Inner) (right : Handler m R) :
    (onLeft mw).wrap (Handler.sum left right) = Handler.sum (mw.wrap left) right := by
  rw [onLeft, sumMap_wrap, id_wrap]

theorem onRight_wrap {L : PFunctor.{uR, u}} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (mw : Middleware Outer Inner) (left : Handler m L) (right : Handler m Inner) :
    (onRight mw).wrap (Handler.sum left right) = Handler.sum left (mw.wrap right) := by
  rw [onRight, sumMap_wrap, id_wrap]

theorem onLeft_andThen {R : PFunctor.{uR, u}}
    (outer : Middleware Outer Inner) (inner : Middleware Inner Inner') :
    (onLeft (R := R) outer).andThen (onLeft inner) = onLeft (outer.andThen inner) := by
  simp [onLeft, sumMap_andThen]

theorem onRight_andThen {L : PFunctor.{uR, u}}
    (outer : Middleware Outer Inner) (inner : Middleware Inner Inner') :
    (onRight (L := L) outer).andThen (onRight inner) = onRight (outer.andThen inner) := by
  simp [onRight, sumMap_andThen]

end Middleware

/-! ## Bridges -/

/-- A **bridge** compiles a front API onto an intermediate API `Mid` and back: a server
middleware implementing `Mid` over the backend API `Back`, and a client middleware with private
state `S` implementing `Front` over `Mid`. -/
structure Bridge (Front : PFunctor.{uA₁, u}) (Mid : PFunctor.{uW, u})
    (Back : PFunctor.{uA₂, u}) (S : Type u) where
  /-- Server side: implements the intermediate API `Mid` over `Back`. -/
  server : Middleware Mid Back
  /-- Client side: implements `Front` over `Mid`, with private state `S`. -/
  client : StatefulMiddleware Front Mid S

namespace Bridge

variable {Front : PFunctor.{uA₁, u}} {Mid : PFunctor.{uW, u}} {Back : PFunctor.{uA₂, u}}
  {S : Type u}

/-- Connect the client side to the server side in front of a backend with state `W`: the
state-separating composite of the two middleware. -/
def link {m : Type u → Type v} [Monad m] {W : Type u} (B : Bridge Front Mid Back S)
    (backend : Handler.Stateful m W Back) : Handler.Stateful m (S × W) Front :=
  B.client.link (backend.reindex B.server)

@[simp] theorem link_apply_run {m : Type u → Type v} [Monad m] {W : Type u}
    (B : Bridge Front Mid Back S) (backend : Handler.Stateful m W Back)
    (a : Front.A) (s : S) (w : W) :
    (B.link backend a).run (s, w) =
      (fun r : (Front.B a × S) × W ↦ (r.1.1, (r.1.2, r.2))) <$>
        (backend.reindex B.server).run ((B.client a).run s) w :=
  rfl

/-- Stack an additional inner server middleware underneath a bridge's server side. -/
@[simps] def andThenServer {Inner' : PFunctor.{uA, u}} (B : Bridge Front Mid Back S)
    (inner : Middleware Back Inner') : Bridge Front Mid Inner' S :=
  ⟨B.server.andThen inner, B.client⟩

end Bridge

end PolyFunServer.Core
