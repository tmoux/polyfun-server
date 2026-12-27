module

public import PolyFun.PFunctor.Handler.Free
public import PolyFun.PFunctor.Handler.Sum
public import PolyFun.PFunctor.Handler.Stateful.Link
public import PolyFun.Control.Monad.Hom

/-!
# Middleware as free handlers

A **middleware** implements the API `Outer` that clients see by running programs against the
API `Inner` provided by the next layer down. For each outer request it may make any number of
inner calls, branch on their answers, and then produce an outer answer. That is exactly a free
handler `PFunctor.Handler (PFunctor.FreeM Inner) Outer`, so this module only names things.
Every law comes from PolyFun:

* `PFunctor.Handler.comp` is both "put a middleware in front of a server" (target monad `m`)
  and "chain two middleware" (target monad `FreeM _`); `Middleware.apply` and
  `Middleware.andThen` are abbreviations for it.
* `PFunctor.Handler.comp_assoc`, `id_comp`, `comp_id`, and `liftM_comp` are the category laws.
* `PFunctor.Handler.ofLens` embeds lenses (renaming requests, projecting answers) as the
  middleware that make exactly one inner call.

Stateful middleware (caches, client-side token holders, in-memory reference backends) are
PolyFun's state-separating packages `PFunctor.Handler.Stateful`, composed with
`PFunctor.Handler.Stateful.link`.

## Main definitions

* `Middleware Outer Inner`, `StatefulMiddleware Outer Inner S`.
* `Middleware.apply`, `Middleware.andThen`: application and pipeline composition.
* `Middleware.onLeft`: apply a middleware to one summand of a coproduct API only.
* `WithCtx Ctx Api`: an API whose requests carry request-scoped context.
* `ServerTransformer`: the WAI-style "function from servers to servers" presentation.

## Main statements

* `Middleware.apply_andThen`, `Middleware.liftM_apply`: running through a pipeline.
* `Middleware.onLeft_apply`: `onLeft` only touches the left summand.
* `ServerTransformer.run_eq_apply`: every monad-natural server transformer is `apply` of a
  middleware (Yoneda / the universal property of `FreeM`), so the free-handler encoding loses
  nothing compared with WAI's function encoding.
-/

@[expose] public section

universe u v w uA uA' uA'' uR uC

namespace PolyFunServer.Core

open PFunctor

/-- Interpreting a node runs its operation and interprets the continuation, in constructor
spelling (cslib states this for `(lift a).bind`, which is `simp`-normal). -/
theorem liftM_liftBind {P : PFunctor.{uA, u}} {m : Type u → Type v} [Monad m] {α : Type u}
    (interp : (a : P.A) → m (P.B a)) (a : P.A) (cont : P.B a → FreeM P α) :
    (FreeM.liftBind a cont).liftM interp = interp a >>= fun b ↦ (cont b).liftM interp :=
  rfl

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

@[simp] theorem id_apply {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (server : Handler m Outer) : (Middleware.id Outer).apply server = server := by
  ext a
  simp

/-- Apply `mw` to the left summand of a coproduct API and forward the right summand
unchanged. This is how a middleware is enabled for a subset of endpoints (WAI's `ifRequest`),
with the choice visible in the types. -/
def onLeft {R : PFunctor.{uR, u}} (mw : Middleware Outer Inner) :
    Middleware (Outer + R : PFunctor.{max uA uR, u}) (Inner + R : PFunctor.{max uA' uR, u}) :=
  Handler.sum ((Handler.ofLens Lens.inl).comp mw) (Handler.ofLens Lens.inr)

@[simp] theorem onLeft_inl {R : PFunctor.{uR, u}} (mw : Middleware Outer Inner) (a : Outer.A) :
    onLeft (R := R) mw (Sum.inl a) = (mw a).liftM (Handler.ofLens Lens.inl) := rfl

@[simp] theorem onLeft_inr {R : PFunctor.{uR, u}} (mw : Middleware Outer Inner) (r : R.A) :
    onLeft (R := R) mw (Sum.inr r) = Handler.ofLens Lens.inr r := rfl

/-- `onLeft mw` in front of a combined server is `mw` in front of the left server, combined
with the untouched right server. -/
theorem onLeft_apply {R : PFunctor.{uR, u}} {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (mw : Middleware Outer Inner) (left : Handler m Inner) (right : Handler m R) :
    (onLeft mw).apply (Handler.sum left right) = Handler.sum (mw.apply left) right := by
  ext a
  cases a with
  | inl a =>
    change ((mw a).liftM (Handler.ofLens Lens.inl)).liftM (Handler.sum left right) =
      (mw a).liftM left
    rw [← Handler.liftM_comp, Handler.comp_ofLens, Handler.sum_comapLens_inl]
  | inr r =>
    change (Handler.ofLens Lens.inr r).liftM (Handler.sum left right) = right r
    rw [← Handler.comp_apply, Handler.comp_ofLens, Handler.sum_comapLens_inr]

end Middleware

/-! ## Request-scoped context -/

/-- An API whose requests carry request-scoped context of type `Ctx` (the authenticated
principal, the client address, ...) while answers are unchanged. This is the typed counterpart
of WAI's `vault`, and of Servant's `BasicAuth r u :> api` turning a handler into
`u → Server api`. Up to the trivial `PUnit` factor in answers it is the tensor
`linear Ctx ⊗ Api`. -/
abbrev WithCtx (Ctx : Type uC) (Api : PFunctor.{uA, u}) : PFunctor.{max uC uA, u} where
  A := Ctx × Api.A
  B a := Api.B a.2

namespace WithCtx

/-- Forget the context of a request. -/
def forget (Ctx : Type uC) (Api : PFunctor.{uA, u}) : Lens (WithCtx Ctx Api) Api :=
  Lens.mk Prod.snd fun _ b ↦ b

/-- A server that ignores the context. -/
abbrev ignoring {m : Type u → Type v} [Functor m] (Ctx : Type uC) {Api : PFunctor.{uA, u}}
    (server : Handler m Api) : Handler m (WithCtx Ctx Api) :=
  server.comapLens (forget Ctx Api)

end WithCtx

/-! ## WAI-style server transformers and the Yoneda argument -/

/-- The WAI-style presentation of middleware: a transformation of servers, uniform in the
target monad. Monads range over the universe of `FreeM Inner`, so that the free monad itself
is among them. -/
structure ServerTransformer (Outer : PFunctor.{uA, u}) (Inner : PFunctor.{uA', u}) where
  /-- Transform a server for `Inner` into a server for `Outer`. -/
  run : ∀ {m : Type u → Type (max uA' u)} [Monad m], Handler m Inner → Handler m Outer
  /-- The transformation does not depend on which monad it runs in: it commutes with every
  monad morphism. -/
  natural : ∀ {m n : Type u → Type (max uA' u)} [Monad m] [Monad n] [LawfulMonad m]
    [LawfulMonad n] (φ : m →ᵐ n) (server : Handler m Inner),
    run (server.mapTarget fun x ↦ φ x) = (run server).mapTarget fun x ↦ φ x

namespace ServerTransformer

variable {Outer : PFunctor.{uA, u}} {Inner : PFunctor.{uA', u}}

/-- The middleware underlying a server transformer: its value on the identity server of the
free monad. -/
def toMiddleware (T : ServerTransformer Outer Inner) : Middleware Outer Inner :=
  T.run (Handler.id Inner)

/-- The WAI-style server transformer of a middleware. -/
def ofMiddleware (mw : Middleware Outer Inner) : ServerTransformer Outer Inner where
  run server := mw.apply server
  natural φ server := by
    ext a
    simp only [Handler.comp_apply, Handler.mapTarget_apply]
    exact (FreeM.liftM_natural φ (mw a) (s := server)).symm

/-- **Yoneda.** A monad-natural server transformer is determined by its middleware: running it
on any server is putting the middleware in front of that server. Hence the free-handler
encoding of middleware loses nothing compared with WAI's `Application → Application`. -/
theorem run_eq_apply (T : ServerTransformer Outer Inner) {m : Type u → Type (max uA' u)}
    [Monad m] [LawfulMonad m] (server : Handler m Inner) :
    T.run server = T.toMiddleware.apply server := by
  have hserver : server = (Handler.id Inner).mapTarget fun x ↦ FreeM.liftMHom server x := by
    ext a
    simp [Handler.id_apply]
  calc T.run server
      = T.run ((Handler.id Inner).mapTarget fun x ↦ FreeM.liftMHom server x) :=
        congrArg T.run hserver
    _ = (T.run (Handler.id Inner)).mapTarget fun x ↦ FreeM.liftMHom server x :=
        T.natural _ _
    _ = T.toMiddleware.apply server := by
        ext a
        simp [toMiddleware]

@[simp] theorem toMiddleware_ofMiddleware (mw : Middleware Outer Inner) :
    (ofMiddleware mw).toMiddleware = mw := by
  ext a
  simp [toMiddleware, ofMiddleware]

end ServerTransformer

end PolyFunServer.Core
