module

public import Mathlib.Logic.Relation
public import PolyFunServer.Core.Focus
public import PolyFunServer.Core.Usage

/-!
# Open protocols and rooted session protocols

This module defines universe-polymorphic `OpenProtocol S₁ S₂` (an open
indexed protocol fragment over `IPFunctor S₂ S₁` annotated with `Usage`), its
operational step relations (`OpenProtocol.Step` and `OpenProtocol.Steps`), and
`Protocol S` (a rooted endomorphic session protocol with an enforced
`next_eq_of_borrow` invariant).

Composition combinators delegate directly to `IPFunctor.sum` and
`IPFunctor.focus`.
-/

@[expose] public section

universe u uS uS₁ uS₂ uA uA₁ uA₂ uB uC uD

namespace PolyFunServer.Core

/-- Open two-indexed protocol fragment from input state type `S₁` to output
state type `S₂`. Wraps `IPFunctor S₂ S₁` together with a `Usage` policy for
every request. -/
structure OpenProtocol (S₁ : Type uS₁) (S₂ : Type uS₂) :
    Type (max uS₁ uS₂ (uA + 1) (uB + 1)) where
  /-- Underlying indexed polynomial functor (source index `S₂`, output `S₁`). -/
  toIPFunctor : IPFunctor.{uS₂, uS₁, uA, uB} S₂ S₁
  /-- Token lifecycle policy for each request available at state `s`. -/
  usage : (s : S₁) → toIPFunctor.A s → Usage := fun _ _ ↦ .borrow

set_option linter.checkUnivs false in
/-- Endomorphic open protocol over a single state type `S`. -/
abbrev OpenProtocol.Endo (S : Type uS) := OpenProtocol.{uS, uS, uA, uB} S S

namespace OpenProtocol

/-- Request type available at state `s`. -/
abbrev Req {S₁ : Type uS₁} {S₂ : Type uS₂}
    (spec : OpenProtocol.{uS₁, uS₂, uA, uB} S₁ S₂) (s : S₁) : Type uA :=
  spec.toIPFunctor.A s

/-- Response type for request `r` at state `s`. -/
abbrev Resp {S₁ : Type uS₁} {S₂ : Type uS₂}
    (spec : OpenProtocol.{uS₁, uS₂, uA, uB} S₁ S₂) (s : S₁) (r : spec.Req s) : Type uB :=
  spec.toIPFunctor.B s r

/-- Successor state after request `r` in state `s` produces response `resp`. -/
abbrev next {S₁ : Type uS₁} {S₂ : Type uS₂}
    (spec : OpenProtocol.{uS₁, uS₂, uA, uB} S₁ S₂)
    (s : S₁) (r : spec.Req s) (resp : spec.Resp s r) : S₂ :=
  spec.toIPFunctor.src s r resp

/-- Coproduct of two open protocols over shared state indices, delegating to `IPFunctor.sum`. -/
def sum {S₁ : Type uS₁} {S₂ : Type uS₂}
    (P : OpenProtocol.{uS₁, uS₂, uA₁, uB} S₁ S₂)
    (Q : OpenProtocol.{uS₁, uS₂, uA₂, uB} S₁ S₂) :
    OpenProtocol.{uS₁, uS₂, max uA₁ uA₂, uB} S₁ S₂ where
  toIPFunctor := IPFunctor.sum P.toIPFunctor Q.toIPFunctor
  usage s := @Sum.rec _ _ (fun _ ↦ Usage) (P.usage s) (Q.usage s)

/-- Affine state focus lifting `spec : OpenProtocol S₁ S₂` to outer
indices `(T₁, T₂)`, delegating directly to `IPFunctor.focus`. -/
def focus {S₁ : Type uS₁} {S₂ : Type uS₂} {T₁ : Type uC} {T₂ : Type uD}
    (preview : T₁ → Option S₁)
    (update : T₁ → S₂ → T₂)
    (spec : OpenProtocol.{uS₁, uS₂, uA, uB} S₁ S₂) :
    OpenProtocol.{uC, uD, max uS₁ uA, uB} T₁ T₂ where
  toIPFunctor := IPFunctor.focus preview update spec.toIPFunctor
  usage _ x := spec.usage x.1.val x.2

@[simp] theorem sum_usage_inl {S₁ : Type uS₁} {S₂ : Type uS₂}
    (P : OpenProtocol.{uS₁, uS₂, uA₁, uB} S₁ S₂)
    (Q : OpenProtocol.{uS₁, uS₂, uA₂, uB} S₁ S₂)
    (s : S₁) (a : P.Req s) :
    (P.sum Q).usage s (.inl a) = P.usage s a := rfl

@[simp] theorem sum_usage_inr {S₁ : Type uS₁} {S₂ : Type uS₂}
    (P : OpenProtocol.{uS₁, uS₂, uA₁, uB} S₁ S₂)
    (Q : OpenProtocol.{uS₁, uS₂, uA₂, uB} S₁ S₂)
    (s : S₁) (a : Q.Req s) :
    (P.sum Q).usage s (.inr a) = Q.usage s a := rfl

@[simp] theorem focus_usage {S₁ : Type uS₁} {S₂ : Type uS₂} {T₁ : Type uC} {T₂ : Type uD}
    (preview : T₁ → Option S₁) (update : T₁ → S₂ → T₂)
    (spec : OpenProtocol.{uS₁, uS₂, uA, uB} S₁ S₂) (t : T₁)
    (x : (IPFunctor.focus preview update spec.toIPFunctor).A t) :
    (spec.focus preview update).usage t x = spec.usage x.1.val x.2 := rfl

/-- Single legal transition step of an endomorphic `OpenProtocol`. -/
inductive Step {S : Type uS} (spec : OpenProtocol.Endo.{uS, uA, uB} S) : S → S → Prop where
  /-- Taking request `r` at state `s` and receiving `resp` steps to `spec.next s r resp`. -/
  | mk {s : S} (r : spec.Req s) (resp : spec.Resp s r) : Step spec s (spec.next s r resp)

/-- Reflexive-transitive closure of `OpenProtocol.Step`. -/
abbrev Steps {S : Type uS} (spec : OpenProtocol.Endo.{uS, uA, uB} S) : S → S → Prop :=
  Relation.ReflTransGen spec.Step

/-- Transport a single step forward along an `IPFunctor.Reindexing` whose
backward response map `h.arg` is surjective. -/
theorem Step.reindex {S : Type uS₁} {T : Type uS₂}
    {P : OpenProtocol.Endo.{uS₁, uA₁, uB} S}
    {Q : OpenProtocol.Endo.{uS₂, uA₂, uB} T}
    {f : S → T} (h : IPFunctor.Reindexing P.toIPFunctor Q.toIPFunctor f)
    (hsurj : ∀ s r resp, ∃ resp', h.arg s r resp' = resp)
    {s₁ s₂ : S} (hs : P.Step s₁ s₂) :
    Q.Step (f s₁) (f s₂) := by
  cases hs with
  | mk r resp =>
      obtain ⟨resp', rfl⟩ := hsurj _ r resp
      rw [h.source _ r resp']
      exact .mk (h.op _ r) resp'

/-- Transport a multi-step path forward along any `IPFunctor.Reindexing` whose
backward response map `h.arg` is surjective. -/
theorem Steps.reindex {S : Type uS₁} {T : Type uS₂}
    {P : OpenProtocol.Endo.{uS₁, uA₁, uB} S}
    {Q : OpenProtocol.Endo.{uS₂, uA₂, uB} T}
    {f : S → T} (h : IPFunctor.Reindexing P.toIPFunctor Q.toIPFunctor f)
    (hsurj : ∀ s r resp, ∃ resp', h.arg s r resp' = resp)
    {s₁ s₂ : S} (hs : P.Steps s₁ s₂) :
    Q.Steps (f s₁) (f s₂) :=
  Relation.ReflTransGen.lift f (fun _ _ s ↦ Step.reindex h hsurj s) s₁ s₂ hs

end OpenProtocol

/-- Any `IPFunctor` into a `Unique` target state space (such as `Unit` or `PUnit`)
has deterministic transitions, enabling `IPFunctor.Notation.Deterministic`
`do`-notation on every stateless `Protocol Unit`. -/
instance instDeterministicTransitionsOfUnique {I : Type uS₁} {J : Type uS₂} [Unique I]
    (F : IPFunctor.{uS₁, uS₂, uA, uB} I J) :
    IPFunctor.DeterministicTransitions F where
  next _ _ := default
  spec _ _ _ := Unique.eq_default _

/-- A complete rooted endomorphic session protocol over state space `S`.
Every `.borrow` transition is required to preserve the current state `s` so
read-only observations never require issuing a fresh token. -/
structure Protocol (S : Type uS) : Type (max uS (uA + 1) (uB + 1))
    extends OpenProtocol.Endo.{uS, uA, uB} S where
  /-- Initial protocol state for unauthenticated or fresh sessions. -/
  init : S
  /-- Every `.borrow` operation preserves the current state. -/
  next_eq_of_borrow : ∀ (s : S) (r : toOpenProtocol.Req s) (resp : toOpenProtocol.Resp s r),
    usage s r = .borrow → toOpenProtocol.next s r resp = s

namespace Protocol

/-- Embed any plain `PFunctor` as a stateless 1-state `Protocol PUnit`
(`Protocol Unit` when `u = 0`). -/
def ofPFunctor (F : PFunctor.{uA, u}) (usage : F.A → Usage := fun _ ↦ .borrow) :
    Protocol.{u, uA, u} PUnit.{u + 1} where
  init := PUnit.unit
  toIPFunctor := { A := fun _ ↦ F.A, B := fun _ a ↦ F.B a, src := fun _ _ _ ↦ PUnit.unit }
  usage := fun _ a ↦ usage a
  next_eq_of_borrow := fun _ _ _ _ ↦ rfl

/-- Multi-step operational transition relation on `P`. -/
abbrev Steps {S : Type uS} (P : Protocol.{uS, uA, uB} S) : S → S → Prop :=
  P.toOpenProtocol.Steps

/-- Predicate stating that every request in `P` uses `.borrow` (neither consuming nor issuing
tokens). -/
abbrev AllBorrow {S : Type uS} (P : Protocol.{uS, uA, uB} S) : Prop :=
  ∀ s r, P.usage s r = .borrow

/-- States reachable from `P.init` in zero or more legal transitions. -/
abbrev Reachable {S : Type uS} (P : Protocol.{uS, uA, uB} S) (s : S) : Prop :=
  P.Steps P.init s

/-- The initial state is always reachable. -/
theorem Reachable.init {S : Type uS} {P : Protocol.{uS, uA, uB} S} : P.Reachable P.init :=
  .refl

/-- Taking a valid transition from a reachable state yields a reachable state. -/
theorem Reachable.step {S : Type uS} {P : Protocol.{uS, uA, uB} S}
    {s : S} (r : P.Req s) (resp : P.Resp s r) (hs : P.Reachable s) :
    P.Reachable (P.next s r resp) :=
  hs.tail (.mk r resp)

/-- Following any multi-step path from a reachable state preserves reachability. -/
theorem Reachable.steps {S : Type uS} {P : Protocol.{uS, uA, uB} S}
    {s₁ s₂ : S} (hs : P.Reachable s₁) (hpath : P.Steps s₁ s₂) :
    P.Reachable s₂ :=
  hs.trans hpath

/-- Build a protocol from two protocols sharing the same state type and `init`. -/
def sum {S : Type uS}
    (P : Protocol.{uS, uA₁, uB} S)
    (Q : Protocol.{uS, uA₂, uB} S)
    (_hinit : P.init = Q.init := by rfl) :
    Protocol.{uS, max uA₁ uA₂, uB} S where
  toOpenProtocol := P.toOpenProtocol.sum Q.toOpenProtocol
  init := P.init
  next_eq_of_borrow
    | s, .inl r₁, resp, hu => P.next_eq_of_borrow s r₁ resp hu
    | s, .inr r₂, resp, hu => Q.next_eq_of_borrow s r₂ resp hu

/-- Lift a sub-protocol `P : Protocol S` into an outer state space `T` via
`IPFunctor.focus` whenever `update` preserves the outer state on unchanged inner
states. -/
def focus {S : Type uS₁} {T : Type uS₂} (init : T)
    (preview : T → Option S) (update : T → S → T)
    (hupdate : ∀ t s, preview t = some s → update t s = t)
    (P : Protocol.{uS₁, uA, uB} S) :
    Protocol.{uS₂, max uS₁ uA, uB} T where
  toOpenProtocol := P.toOpenProtocol.focus preview update
  init := init
  next_eq_of_borrow t := fun ⟨⟨s, hs⟩, r⟩ resp hu ↦ by
    simpa [OpenProtocol.next, OpenProtocol.focus, IPFunctor.focus,
      P.next_eq_of_borrow s r resp hu] using hupdate t s hs

end Protocol

end PolyFunServer.Core
