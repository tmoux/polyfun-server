/-
Copyright (c) 2026 polyfun-server Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PolyFun.IPFunctor.Basic
public import PolyFun.IPFunctor.Free.Reindex
public import PolyFun.PFunctor.Lens.Basic

/-!
# Focus optics and sigma-erasure lenses for indexed polynomial functors

This module extends `PolyFun.IPFunctor` with the general affine state-focus
combinator `IPFunctor.focus`, which lifts an indexed polynomial functor
`F : IPFunctor I J` to new index types `I'`, `J'` given a partial preview
`preview : J' → Option J` and a state update `update : J' → I → I'`.

This single construction unifies:

* Prisms (mounting a sub-protocol active only on selected constructors of a sum
  state type),
* Lenses (threading ambient outer state such as a principal or tenant id across
  transitions), and
* Cross-phase handoffs (when `I ≠ J`, wiring exit states into new outer states).

We also provide canonical lenses relating `sigmaPFunctor` with `focus` and
`IPFunctor.sum`, allowing servers and clients to lift directly via
`PFunctor.Handler.comapLens`, `PFunctor.Handler.sum`, and `IPFunctor.IFreeM.reindex`.

## Main definitions

* `IPFunctor.focus`: lift an `IPFunctor` along `(preview, update)`.
* `IPFunctor.focusSigmaLens`: lens from `(F.focus preview update).sigmaPFunctor`
  to `F.sigmaPFunctor`.
* `IPFunctor.focusReindexing`: reindexing from an endomorphic `F` into
  `F.focus preview update` given a compatible embedding `embed : I → J`.
* `IPFunctor.sumSigmaLens`, `IPFunctor.sumSigmaLensInv`, `IPFunctor.sumSigmaEquiv`:
  lens equivalence between `(IPFunctor.sum F G).sigmaPFunctor` and
  `F.sigmaPFunctor + G.sigmaPFunctor`.
-/

@[expose] public section

universe uI uJ uI' uJ' uA uA₁ uA₂ uB

namespace IPFunctor

/-- Lift an indexed polynomial functor `F : IPFunctor I J` to indices `(I', J')`
along a partial state projection `preview : J' → Option J` and a state update
`update : J' → I → I'`.

At outer index `j'`, a shape consists of a witness `w : { j // preview j' = some j }`
together with an `F`-shape at `w.1`. When `preview j' = none`, no shapes exist at `j'`. -/
def focus {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J) :
    IPFunctor.{uI', uJ', max uJ uA, uB} I' J' where
  A j' := Σ w : { j : J // preview j' = some j }, F.A w.val
  B _ x := F.B x.1.val x.2
  src j' x b := update j' (F.src x.1.val x.2 b)

/-- Canonical lens erasing the outer index of `F.focus preview update` back to
`F.sigmaPFunctor`. Pulls back inner handlers via `PFunctor.Handler.comapLens`. -/
def focusSigmaLens {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J) :
    PFunctor.Lens (F.focus preview update).sigmaPFunctor F.sigmaPFunctor where
  toFunA x := ⟨x.2.1.val, x.2.2⟩
  toFunB _ b := b

@[simp] theorem focusSigmaLens_toFunA {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J)
    (x : (F.focus preview update).sigmaPFunctor.A) :
    (focusSigmaLens preview update F).toFunA x = ⟨x.2.1.val, x.2.2⟩ := rfl

@[simp] theorem focusSigmaLens_toFunB {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J)
    (x : (F.focus preview update).sigmaPFunctor.A)
    (b : F.sigmaPFunctor.B ((focusSigmaLens preview update F).toFunA x)) :
    (focusSigmaLens preview update F).toFunB x b = b := rfl

/-- Canonical reindexing embedding an endomorphic `F : IPFunctor.Endo I` into
`F.focus preview update` along `embed : I → J` when `(preview, update)` forms a
section over `embed`. Lifts inner `IFreeM` client trees via `IFreeM.reindex`. -/
def focusReindexing {I : Type uI} {J : Type uJ}
    (preview : J → Option I) (update : J → I → J) (embed : I → J)
    (h_preview : ∀ i, preview (embed i) = some i)
    (h_update : ∀ i i', update (embed i) i' = embed i')
    (F : Endo.{uI, uA, uB} I) :
    Reindexing F (F.focus preview update) embed where
  op i a := ⟨⟨i, h_preview i⟩, a⟩
  arg _ _ b := b
  source i a b := (h_update i (F.src i a b)).symm

@[simp] theorem focusReindexing_op {I : Type uI} {J : Type uJ}
    (preview : J → Option I) (update : J → I → J) (embed : I → J)
    (h_preview : ∀ i, preview (embed i) = some i)
    (h_update : ∀ i i', update (embed i) i' = embed i')
    (F : Endo.{uI, uA, uB} I) (i : I) (a : F.A i) :
    (focusReindexing preview update embed h_preview h_update F).op i a =
      ⟨⟨i, h_preview i⟩, a⟩ := rfl

@[simp] theorem focusReindexing_arg {I : Type uI} {J : Type uJ}
    (preview : J → Option I) (update : J → I → J) (embed : I → J)
    (h_preview : ∀ i, preview (embed i) = some i)
    (h_update : ∀ i i', update (embed i) i' = embed i')
    (F : Endo.{uI, uA, uB} I) (i : I) (a : F.A i)
    (b : (F.focus preview update).B (embed i)
      ((focusReindexing preview update embed h_preview h_update F).op i a)) :
    (focusReindexing preview update embed h_preview h_update F).arg i a b = b := rfl

/-- Canonical lens splitting `(IPFunctor.sum F G).sigmaPFunctor` into
`F.sigmaPFunctor.add G.sigmaPFunctor`. -/
def sumSigmaLens {I : Type uI} {J : Type uJ}
    (F : IPFunctor.{uI, uJ, uA₁, uB} I J)
    (G : IPFunctor.{uI, uJ, uA₂, uB} I J) :
    PFunctor.Lens (sum F G).sigmaPFunctor (F.sigmaPFunctor.add G.sigmaPFunctor) where
  toFunA
    | ⟨j, .inl a⟩ => .inl ⟨j, a⟩
    | ⟨j, .inr a⟩ => .inr ⟨j, a⟩
  toFunB
    | ⟨_, .inl _⟩, b => b
    | ⟨_, .inr _⟩, b => b

/-- Inverse lens merging `F.sigmaPFunctor.add G.sigmaPFunctor` back into
`(IPFunctor.sum F G).sigmaPFunctor`. -/
def sumSigmaLensInv {I : Type uI} {J : Type uJ}
    (F : IPFunctor.{uI, uJ, uA₁, uB} I J)
    (G : IPFunctor.{uI, uJ, uA₂, uB} I J) :
    PFunctor.Lens (F.sigmaPFunctor.add G.sigmaPFunctor) (sum F G).sigmaPFunctor where
  toFunA
    | .inl ⟨j, a⟩ => ⟨j, .inl a⟩
    | .inr ⟨j, a⟩ => ⟨j, .inr a⟩
  toFunB
    | .inl ⟨_, _⟩, b => b
    | .inr ⟨_, _⟩, b => b

/-- Lens equivalence identifying `(IPFunctor.sum F G).sigmaPFunctor` with
`F.sigmaPFunctor.add G.sigmaPFunctor`. -/
def sumSigmaEquiv {I : Type uI} {J : Type uJ}
    (F : IPFunctor.{uI, uJ, uA₁, uB} I J)
    (G : IPFunctor.{uI, uJ, uA₂, uB} I J) :
    PFunctor.Lens.Equiv (sum F G).sigmaPFunctor (F.sigmaPFunctor.add G.sigmaPFunctor) where
  toLens := sumSigmaLens F G
  invLens := sumSigmaLensInv F G
  left_inv := PFunctor.Lens.ext _ _
    (fun ⟨_, a⟩ ↦ by cases a <;> rfl)
    (fun ⟨_, a⟩ ↦ by cases a <;> rfl)
  right_inv := PFunctor.Lens.ext _ _
    (fun a ↦ by cases a <;> rfl)
    (fun a ↦ by cases a <;> rfl)

end IPFunctor
