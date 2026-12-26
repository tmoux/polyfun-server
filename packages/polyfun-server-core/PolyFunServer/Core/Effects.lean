/-
Copyright (c) 2026 polyfun-server Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PolyFun.PFunctor.Handler
public import PolyFun.PFunctor.Handler.Free
public import PolyFun.PFunctor.Lens.Basic

/-!
# Polynomial effect capabilities without runtime `FreeM` overhead

This module decouples polynomial effect signatures (`E : PFunctor`) from
`PFunctor.FreeM` syntax trees. Servers written against `[HasEffect E m]` run
directly in `IO` or `ReaderT Env IO` with zero free-monad tree allocation, yet
automatically instantiate at `m := PFunctor.FreeM BigE` whenever `SubEffect E BigE`
holds.

## Main definitions

* `PolyFunServer.Core.SubEffect`: structural lens inclusion into a sum of effects.
* `PolyFunServer.Core.HasEffect`: monad-polymorphic capability handler for `E`.
* `PolyFunServer.Core.perform`: invoke an operation of `E` via `[HasEffect E m]`.
* `PolyFunServer.Core.HasEffect.ofLens`: pull back an effect capability along a lens.
-/

@[expose] public section

universe v

namespace PolyFunServer.Core

/-- Structural lens inclusion `E ⊆ F` for concrete polynomial effect sums.
Instances recurse strictly into `F`, keeping typeclass synthesis terminating. -/
class SubEffect (E F : PFunctor.{0, 0}) where
  /-- Polynomial lens injecting requests of `E` into `F` and projecting answers. -/
  lens : PFunctor.Lens E F

instance (priority := 100) subEffectSelf (E : PFunctor.{0, 0}) : SubEffect E E :=
  ⟨PFunctor.Lens.id E⟩

instance (priority := 50) subEffectLeft {E F₁ F₂ : PFunctor.{0, 0}} [s : SubEffect E F₁] :
    SubEffect E (F₁ + F₂) :=
  ⟨PFunctor.Lens.comp PFunctor.Lens.inl s.lens⟩

instance (priority := 25) subEffectRight {E F₁ F₂ : PFunctor.{0, 0}} [s : SubEffect E F₂] :
    SubEffect E (F₁ + F₂) :=
  ⟨PFunctor.Lens.comp PFunctor.Lens.inr s.lens⟩

/-- Monad-polymorphic capability providing a `PFunctor.Handler m E`.
For `m := IO`, calls dispatch directly to the handler closure without building
an intermediate `PFunctor.FreeM` tree. -/
class HasEffect (E : PFunctor.{0, 0}) (m : Type → Type v) where
  /-- Handler implementing every operation of `E` in `m`. -/
  handler : PFunctor.Handler m E

/-- Perform an operation of polynomial effect `E` using its capability in `m`. -/
@[always_inline, inline]
def perform (E : PFunctor.{0, 0}) {m : Type → Type v} [inst : HasEffect E m]
    (op : E.A) : m (E.B op) :=
  inst.handler op

/-- Pull back a capability for `F` along a lens `l : PFunctor.Lens E F` to
obtain a capability for `E` in any functor `m`. -/
@[instance_reducible]
def HasEffect.ofLens {E F : PFunctor.{0, 0}} {m : Type → Type v} [Functor m]
    (l : PFunctor.Lens E F) [inst : HasEffect F m] : HasEffect E m where
  handler := inst.handler.comapLens l

/-- Any structural sub-effect `E ⊆ BigE` is automatically handled inside
`PFunctor.FreeM BigE` by lifting along its lens. -/
instance hasEffectFreeM {E BigE : PFunctor.{0, 0}} [sub : SubEffect E BigE] :
    HasEffect E (PFunctor.FreeM BigE) where
  handler := PFunctor.Handler.ofLens sub.lens

/-- Change the target monad of an effect capability along a natural map. -/
@[instance_reducible]
def HasEffect.mapTarget {E : PFunctor.{0, 0}}
    {m : Type → Type v} {n : Type → Type v}
    (transform : ∀ {α : Type}, m α → n α)
    [inst : HasEffect E m] : HasEffect E n where
  handler := inst.handler.mapTarget transform

end PolyFunServer.Core
