module

public import PolyFun.IPFunctor.Basic
public import PolyFun.IPFunctor.Free.Reindex
public import PolyFun.PFunctor.Lens.Basic

/-!
# Focus optics and sigma-erasure lenses for indexed polynomial functors

This module defines the general affine state-focus combinator `IPFunctor.focus`
(re-exported in `PolyFunServer.Core`), which lifts an indexed polynomial functor
`F : IPFunctor I J` to new index types `I'`, `J'` given a partial preview
`preview : J' → Option J` and a state update `update : J' → I → I'`.

This single construction unifies:

* Prisms (mounting a sub-protocol active only on selected constructors of a sum
  state type),
* Lenses (threading ambient outer state such as a principal or tenant id across
  transitions), and
* Cross-stage handoffs (when `I ≠ J`, wiring exit states into new outer states).

We also bridge `IPFunctor.Lens`, `IPFunctor.Reindexing`, `IPFunctor.focus`,
and `IPFunctor.sum` to `sigmaPFunctor` (reusing `_root_.Equiv.sigmaSumDistrib`
and `PFunctor.Equiv.toLensEquiv`), so servers and clients compose directly via
`PFunctor.Handler.comapLens`, `PFunctor.Handler.sum`, and `IPFunctor.IFreeM.reindex`.
-/

@[expose] public section

universe uI uJ uI' uJ' uA uA₁ uA₂ uB uB₁ uB₂ v

namespace IPFunctor

/-- Lift an indexed polynomial functor `F : IPFunctor I J` to indices `(I', J')`
along a partial state projection `preview : J' → Option J` and a state update
`update : J' → I → I'`.

At outer index `j'`, a shape consists of a witness `w : { j // preview j' = some j }`
together with an `F`-shape at `w.val`. When `preview j' = none`, no shapes exist at `j'`. -/
def focus {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J) :
    IPFunctor.{uI', uJ', max uJ uA, uB} I' J' where
  A j' := Σ w : { j : J // preview j' = some j }, F.A w.val
  B _ x := F.B x.1.val x.2
  src j' x b := update j' (F.src x.1.val x.2 b)

@[simp] theorem focus_A {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J) (j' : J') :
    (focus preview update F).A j' = Σ w : { j : J // preview j' = some j }, F.A w.val := rfl

@[simp] theorem focus_B {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J) (j' : J')
    (x : (focus preview update F).A j') :
    (focus preview update F).B j' x = F.B x.1.val x.2 := rfl

@[simp] theorem focus_src {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J) (j' : J')
    (x : (focus preview update F).A j') (b : F.B x.1.val x.2) :
    (focus preview update F).src j' x b = update j' (F.src x.1.val x.2 b) := rfl

/-- Erase the index of an `IPFunctor.Lens` to obtain a `PFunctor.Lens` between
the corresponding `sigmaPFunctor`s. -/
def Lens.toSigmaLens {I : Type uI} {J : Type uJ}
    {F : IPFunctor.{uI, uJ, uA₁, uB₁} I J}
    {G : IPFunctor.{uI, uJ, uA₂, uB₂} I J}
    (l : Lens F G) : PFunctor.Lens F.sigmaPFunctor G.sigmaPFunctor where
  toFunA x := ⟨x.1, l.toFunA x.1 x.2⟩
  toFunB x b := l.toFunB x.1 x.2 b

@[simp] theorem Lens.toSigmaLens_toFunA {I : Type uI} {J : Type uJ}
    {F : IPFunctor.{uI, uJ, uA₁, uB₁} I J}
    {G : IPFunctor.{uI, uJ, uA₂, uB₂} I J}
    (l : Lens F G) (x : F.sigmaPFunctor.A) :
    l.toSigmaLens.toFunA x = ⟨x.1, l.toFunA x.1 x.2⟩ := rfl

@[simp] theorem Lens.toSigmaLens_toFunB {I : Type uI} {J : Type uJ}
    {F : IPFunctor.{uI, uJ, uA₁, uB₁} I J}
    {G : IPFunctor.{uI, uJ, uA₂, uB₂} I J}
    (l : Lens F G) (x : F.sigmaPFunctor.A) (b : G.sigmaPFunctor.B (l.toSigmaLens.toFunA x)) :
    l.toSigmaLens.toFunB x b = l.toFunB x.1 x.2 b := rfl

/-- Erase the indices of an `IPFunctor.Reindexing` to obtain a `PFunctor.Lens`
between the corresponding `sigmaPFunctor`s. -/
def Reindexing.toSigmaLens {I : Type uI} {J : Type uJ}
    {P : Endo.{uI, uA₁, uB₁} I} {Q : Endo.{uJ, uA₂, uB₂} J} {f : I → J}
    (h : Reindexing P Q f) : PFunctor.Lens P.sigmaPFunctor Q.sigmaPFunctor where
  toFunA x := ⟨f x.1, h.op x.1 x.2⟩
  toFunB x b := h.arg x.1 x.2 b

@[simp] theorem Reindexing.toSigmaLens_toFunA {I : Type uI} {J : Type uJ}
    {P : Endo.{uI, uA₁, uB₁} I} {Q : Endo.{uJ, uA₂, uB₂} J} {f : I → J}
    (h : Reindexing P Q f) (x : P.sigmaPFunctor.A) :
    h.toSigmaLens.toFunA x = ⟨f x.1, h.op x.1 x.2⟩ := rfl

@[simp] theorem Reindexing.toSigmaLens_toFunB {I : Type uI} {J : Type uJ}
    {P : Endo.{uI, uA₁, uB₁} I} {Q : Endo.{uJ, uA₂, uB₂} J} {f : I → J}
    (h : Reindexing P Q f) (x : P.sigmaPFunctor.A)
    (b : Q.sigmaPFunctor.B (h.toSigmaLens.toFunA x)) :
    h.toSigmaLens.toFunB x b = h.arg x.1 x.2 b := rfl

/-- Canonical lens erasing the outer index of `focus preview update F` back to
`F.sigmaPFunctor`. Pulls back inner handlers via `PFunctor.Handler.comapLens`. -/
def focusSigmaLens {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J) :
    PFunctor.Lens (focus preview update F).sigmaPFunctor F.sigmaPFunctor where
  toFunA x := ⟨x.2.1.val, x.2.2⟩
  toFunB _ b := b

@[simp] theorem focusSigmaLens_toFunA {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J)
    (x : (focus preview update F).sigmaPFunctor.A) :
    (focusSigmaLens preview update F).toFunA x = ⟨x.2.1.val, x.2.2⟩ := rfl

@[simp] theorem focusSigmaLens_toFunB {I : Type uI} {J : Type uJ} {I' : Type uI'} {J' : Type uJ'}
    (preview : J' → Option J) (update : J' → I → I')
    (F : IPFunctor.{uI, uJ, uA, uB} I J)
    (x : (focus preview update F).sigmaPFunctor.A)
    (b : F.sigmaPFunctor.B ((focusSigmaLens preview update F).toFunA x)) :
    (focusSigmaLens preview update F).toFunB x b = b := rfl

/-- Canonical reindexing embedding an endomorphic `F : IPFunctor.Endo I` into
`focus preview update F` along `embed : I → J` when `(preview, update)` forms a
section over `embed`. Lifts inner `IFreeM` client trees via `IFreeM.reindex`. -/
def focusReindexing {I : Type uI} {J : Type uJ}
    (preview : J → Option I) (update : J → I → J) (embed : I → J)
    (h_preview : ∀ i, preview (embed i) = some i)
    (h_update : ∀ i i', update (embed i) i' = embed i')
    (F : Endo.{uI, uA, uB} I) :
    Reindexing F (focus preview update F) embed where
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
    (b : (focus preview update F).B (embed i)
      ((focusReindexing preview update embed h_preview h_update F).op i a)) :
    (focusReindexing preview update embed h_preview h_update F).arg i a b = b := rfl

end IPFunctor

namespace PolyFunServer.Core

open IPFunctor

export IPFunctor (focus focusSigmaLens focusReindexing)

/-- Index transport on an `IFreeM` tree disappears under index erasure `IFreeM.toSigmaFreeM`. -/
@[simp] theorem toSigmaFreeM_cast {I : Type uI} {Q : Endo.{uI, uA, uB} I}
    {Y : I → Type v} {i j : I} (e : i = j) (u : IFreeM Q Y i) :
    IFreeM.toSigmaFreeM Q (e ▸ u) = IFreeM.toSigmaFreeM Q u := by
  cases e; rfl

/-- Reindexing commutes with index erasure `IFreeM.toSigmaFreeM` via
`PFunctor.FreeM.mapLens` along `IPFunctor.Reindexing.toSigmaLens`. -/
theorem toSigmaFreeM_reindex {I : Type uI} {J : Type uJ}
    {P : Endo.{uI, uA₁, uB₁} I} {Q : Endo.{uJ, uA₂, uB₂} J} {f : I → J}
    {X : I → Type v} {Y : J → Type v}
    (h : Reindexing P Q f) (leaf : ∀ s, X s → Y (f s))
    {s : I} (t : IFreeM P X s) :
    IFreeM.toSigmaFreeM Q (t.reindex h leaf) =
      PFunctor.FreeM.map (fun p : Σ s', X s' ↦ ⟨f p.1, leaf p.1 p.2⟩)
        ((IFreeM.toSigmaFreeM P t).mapLens h.toSigmaLens) := by
  induction t using IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind s' a r ih =>
      simp only [IFreeM.reindex_liftBind, IFreeM.toSigmaFreeM_liftBind,
        PFunctor.FreeM.mapLens_liftBind, PFunctor.FreeM.map_liftBind, Reindexing.toSigmaLens]
      congr 1
      funext b
      rw [toSigmaFreeM_cast]
      exact ih (h.arg s' a b)

/-- Object-level polynomial equivalence identifying `(IPFunctor.sum F G).sigmaPFunctor`
with `F.sigmaPFunctor.add G.sigmaPFunctor`, reusing `_root_.Equiv.sigmaSumDistrib`. -/
def sumSigmaEquiv {I : Type uI} {J : Type uJ}
    (F : IPFunctor.{uI, uJ, uA₁, uB} I J)
    (G : IPFunctor.{uI, uJ, uA₂, uB} I J) :
    PFunctor.Equiv (sum F G).sigmaPFunctor (F.sigmaPFunctor.add G.sigmaPFunctor) where
  equivA := _root_.Equiv.sigmaSumDistrib F.A G.A
  equivB x := by rcases x with ⟨_, a | a⟩ <;> exact _root_.Equiv.refl _

/-- Lens equivalence identifying `(IPFunctor.sum F G).sigmaPFunctor` with
`F.sigmaPFunctor.add G.sigmaPFunctor`, derived from `sumSigmaEquiv`. -/
def sumSigmaLensEquiv {I : Type uI} {J : Type uJ}
    (F : IPFunctor.{uI, uJ, uA₁, uB} I J)
    (G : IPFunctor.{uI, uJ, uA₂, uB} I J) :
    PFunctor.Lens.Equiv (sum F G).sigmaPFunctor (F.sigmaPFunctor.add G.sigmaPFunctor) :=
  (sumSigmaEquiv F G).toLensEquiv

/-- Forward lens splitting `(IPFunctor.sum F G).sigmaPFunctor` into
`F.sigmaPFunctor.add G.sigmaPFunctor`. -/
abbrev sumSigmaLens {I : Type uI} {J : Type uJ}
    (F : IPFunctor.{uI, uJ, uA₁, uB} I J)
    (G : IPFunctor.{uI, uJ, uA₂, uB} I J) :
    PFunctor.Lens (sum F G).sigmaPFunctor (F.sigmaPFunctor.add G.sigmaPFunctor) :=
  (sumSigmaLensEquiv F G).toLens

end PolyFunServer.Core
