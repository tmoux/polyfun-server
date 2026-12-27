module

public import PolyFunServer.Api.Response

/-!
# State availability guards

Defines `StateGuard S_in` — a predicate (`.pred`, no extra handler argument) or partial
projection (`.prism C`, passing extracted context `C` to handlers) — together with constructors
(`any`, `id`, `when`, `ofPrism`, `eq`, `or`) and affine focus pullback (`preimage`).
-/

@[expose] public section

namespace PolyFunServer.Api

/-- Availability predicate on input state `S_in`. `.pred` gates an endpoint by a boolean
predicate without passing an extra context argument to handlers; `.prism` extracts a typed
context `Ctx` passed as the leading handler argument. -/
inductive StateGuard (S_in : Type) : Type 1 where
  /-- Boolean state predicate; handlers receive no extra context argument (`Ctx = PUnit`). -/
  | pred (allow : S_in → Bool)
  /-- Partial projection extracting typed context `Ctx` passed to handlers. -/
  | prism (Ctx : Type) (extract : S_in → Option Ctx)

namespace StateGuard

/-- Context type exposed to response refinements and token usage policies. -/
@[reducible] def Ctx {S_in : Type} : StateGuard S_in → Type
  | .pred _ => PUnit
  | .prism C _ => C

/-- Evaluate the guard on state `s`, returning `some ctx` iff the endpoint is active. -/
def check {S_in : Type} : (g : StateGuard S_in) → S_in → Option g.Ctx
  | .pred allow, s => if allow s then some PUnit.unit else none
  | .prism _ extract, s => extract s

/-- Guard that matches every state without passing an extra context argument. -/
@[reducible] def any (S : Type) : StateGuard S :=
  .pred fun _ ↦ true

/-- Guard that matches every state and passes the state itself as context. -/
@[reducible] def id (S : Type) : StateGuard S :=
  .prism S some

/-- Guard that matches states satisfying a decidable predicate `p` without extra context. -/
@[reducible] def when {S : Type} (p : S → Bool) : StateGuard S :=
  .pred p

/-- Guard matching states through a partial projection `f : S → Option C`. -/
@[reducible] def ofPrism {S C : Type} (f : S → Option C) : StateGuard S :=
  .prism C f

/-- Guard matching a single concrete state value `target` without passing extra context. -/
@[reducible] def eq {S : Type} [BEq S] (target : S) : StateGuard S :=
  .pred (· == target)

/-- Combine two guards with the same context type `Ctx`: matches whenever either `g₁` or `g₂`
matches, preferring `g₁` when both match. -/
@[reducible] def or {S : Type} (g₁ g₂ : StateGuard S) (h : g₁.Ctx = g₂.Ctx := by rfl) :
    StateGuard S :=
  match g₁, g₂, h with
  | .pred p₁, .pred p₂, _ => .pred fun s ↦ p₁ s || p₂ s
  | .prism C₁ f₁, .prism _ f₂, h =>
    .prism C₁ fun s ↦ (f₁ s).orElse fun _ ↦ (f₂ s).map (cast h.symm)
  | .pred p₁, .prism _ f₂, _ =>
    .pred fun s ↦ p₁ s || (f₂ s).isSome
  | .prism C₁ f₁, .pred p₂, h =>
    .prism C₁ fun s ↦ (f₁ s).orElse fun _ ↦ if p₂ s then some (cast h.symm PUnit.unit) else none

/-- Pull a guard back along an affine focus preview `P → Option S_in`, preserving
constructor shape and `Ctx` definitionally. -/
@[reducible] def preimage {P S_in : Type} (preview : P → Option S_in) :
    StateGuard S_in → StateGuard P
  | .pred allow => .pred fun p ↦ (preview p).any allow
  | .prism C extract => .prism C fun p ↦ (preview p).bind extract

@[simp] theorem preimage_Ctx {P S_in : Type} (preview : P → Option S_in) (g : StateGuard S_in) :
    (g.preimage preview).Ctx = g.Ctx := by
  cases g <;> rfl

theorem preimage_check_eq_none {P S_in : Type} (preview : P → Option S_in)
    (g : StateGuard S_in) {p : P} (hp : preview p = none) :
    (g.preimage preview).check p = none := by
  cases g <;> simp [preimage, check, hp]

theorem preimage_check_eq_some_iff {P S_in : Type} (preview : P → Option S_in)
    (g : StateGuard S_in) {p : P} {sIn : S_in} (hp : preview p = some sIn)
    (c : (g.preimage preview).Ctx) :
    (g.preimage preview).check p = some c ↔
      g.check sIn = some (preimage_Ctx preview g ▸ c) := by
  cases g <;> simp [preimage, check, hp]

/-- Extract the underlying inner state witnessed by `(g.preimage preview).check p = some c`. -/
def preimagePreview {P S_in : Type} (preview : P → Option S_in) (g : StateGuard S_in)
    {p : P} {c : (g.preimage preview).Ctx} (hc : (g.preimage preview).check p = some c) :
    { sIn : S_in // preview p = some sIn } :=
  match hp : preview p with
  | none => absurd ((preimage_check_eq_none preview g hp).symm.trans hc) (by simp)
  | some sIn => ⟨sIn, rfl⟩

@[simp] theorem preimagePreview_val_of_eq {P S_in : Type} (preview : P → Option S_in)
    (g : StateGuard S_in) {p : P} {sIn : S_in} (hp : preview p = some sIn)
    {c : (g.preimage preview).Ctx} (hc : (g.preimage preview).check p = some c) :
    (preimagePreview preview g hc).val = sIn :=
  Option.some.inj ((preimagePreview preview g hc).property.symm.trans hp)

end StateGuard

end PolyFunServer.Api
