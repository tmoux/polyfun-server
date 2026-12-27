module

public import PolyFun.PFunctor.Free.Basic
public import PolyFun.PFunctor.Handler
public import PolyFun.PFunctor.Handler.Free
public import PolyFun.PFunctor.Handler.Sum
public import PolyFun.PFunctor.Lens.Basic

/-!
# Polynomial effect capabilities without runtime `FreeM` overhead

This module decouples universe-polymorphic polynomial effect signatures
(`E : PFunctor.{uA, u}`) from `PFunctor.FreeM` syntax trees. Servers written
against `[HasEffect E m]` run directly in `IO` or `ReaderT Env IO` with zero
free-monad tree allocation, yet automatically instantiate at
`m := PFunctor.FreeM BigE` whenever `SubEffect E BigE` holds.

Effect capabilities compose automatically across binary sums (`HasEffect (E₁ + E₂) m`)
and lift across `MonadLift` transformers.
-/

@[expose] public section

universe u uA uA₁ uA₂ v w

/-- Constructor-spelled node unfolding equation for `PFunctor.FreeM.liftM`,
requiring only `[Pure m] [Bind m]`. -/
@[freeM_unfold] theorem _root_.PFunctor.FreeM.liftM_liftBind
    {P : PFunctor.{uA, u}} {m : Type u → Type v} [Pure m] [Bind m] {α : Type u}
    (interp : (a : P.A) → m (P.B a)) (a : P.A) (cont : P.B a → PFunctor.FreeM P α) :
    (PFunctor.FreeM.liftBind a cont).liftM interp = interp a >>= fun b ↦ (cont b).liftM interp :=
  rfl

namespace PolyFunServer.Core

/-- Structural lens inclusion `E ⊆ F` for concrete polynomial effect sums.
Instances recurse strictly into `F`, keeping typeclass synthesis terminating. -/
class SubEffect (E : PFunctor.{uA₁, u}) (F : PFunctor.{uA₂, u}) where
  /-- Polynomial lens injecting requests of `E` into `F` and projecting answers. -/
  lens : PFunctor.Lens E F

instance (priority := 100) subEffectSelf (E : PFunctor.{uA, u}) : SubEffect E E :=
  ⟨PFunctor.Lens.id E⟩

instance (priority := 50) subEffectLeft
    {E : PFunctor.{uA, u}} {F₁ : PFunctor.{uA₁, u}} {F₂ : PFunctor.{uA₂, u}}
    [s : SubEffect E F₁] :
    SubEffect E (F₁ + F₂ : PFunctor.{max uA₁ uA₂, u}) :=
  ⟨PFunctor.Lens.comp PFunctor.Lens.inl s.lens⟩

instance (priority := 25) subEffectRight
    {E : PFunctor.{uA, u}} {F₁ : PFunctor.{uA₁, u}} {F₂ : PFunctor.{uA₂, u}}
    [s : SubEffect E F₂] :
    SubEffect E (F₁ + F₂ : PFunctor.{max uA₁ uA₂, u}) :=
  ⟨PFunctor.Lens.comp PFunctor.Lens.inr s.lens⟩

/-- Monad-polymorphic capability providing a `PFunctor.Handler m E`.
For `m := IO`, calls dispatch directly to the handler closure without building
an intermediate `PFunctor.FreeM` tree. -/
class HasEffect (E : PFunctor.{uA, u}) (m : Type u → Type v) where
  /-- Handler implementing every operation of `E` in `m`. -/
  handler : PFunctor.Handler m E

/-- Perform an operation of polynomial effect `E` using its capability in `m`. -/
@[always_inline, inline]
def perform (E : PFunctor.{uA, u}) {m : Type u → Type v} [inst : HasEffect E m]
    (op : E.A) : m (E.B op) :=
  inst.handler op

@[simp] theorem perform_eq (E : PFunctor.{uA, u}) {m : Type u → Type v} [inst : HasEffect E m]
    (op : E.A) : perform E op = inst.handler op := rfl

/-- Pull back a capability for `F` along a lens `l : PFunctor.Lens E F` to
obtain a capability for `E` in any functor `m`. -/
@[instance_reducible]
def HasEffect.ofLens {E : PFunctor.{uA₁, u}} {F : PFunctor.{uA₂, u}}
    {m : Type u → Type v} [Functor m]
    (l : PFunctor.Lens E F) [inst : HasEffect F m] : HasEffect E m where
  handler := inst.handler.comapLens l

/-- Any structural sub-effect `E ⊆ BigE` is automatically handled inside
`PFunctor.FreeM BigE` by lifting along its lens. -/
instance hasEffectFreeM {E : PFunctor.{uA₁, u}} {BigE : PFunctor.{uA₂, u}}
    [sub : SubEffect E BigE] :
    HasEffect E (PFunctor.FreeM BigE) where
  handler := PFunctor.Handler.ofLens sub.lens

/-- Change the target monad of an effect capability along a natural map. -/
@[instance_reducible]
def HasEffect.mapTarget {E : PFunctor.{uA, u}}
    {m : Type u → Type v} {n : Type u → Type w}
    (transform : ∀ {α : Type u}, m α → n α)
    [inst : HasEffect E m] : HasEffect E n where
  handler := inst.handler.mapTarget transform

/-- Automatically handle a sum of effects `E₁ + E₂` when each summand has a
capability in `m`, delegating to `PFunctor.Handler.sum`. -/
instance hasEffectSum {E₁ : PFunctor.{uA₁, u}} {E₂ : PFunctor.{uA₂, u}}
    {m : Type u → Type v} [h₁ : HasEffect E₁ m] [h₂ : HasEffect E₂ m] :
    HasEffect (E₁ + E₂ : PFunctor.{max uA₁ uA₂, u}) m where
  handler := h₁.handler + h₂.handler

/-- Automatically lift an effect capability along any `MonadLift m n` transformer
(such as `ReaderT Env m`, `StateT σ m`, or `ExceptT ε m`). -/
instance (priority := low) hasEffectMonadLift {E : PFunctor.{uA, u}}
    {m : Type u → Type v} {n : Type u → Type w}
    [MonadLift m n] [h : HasEffect E m] : HasEffect E n where
  handler := h.handler.mapTarget fun x ↦ monadLift x

end PolyFunServer.Core
