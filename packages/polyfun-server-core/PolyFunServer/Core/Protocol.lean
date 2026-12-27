module

public import Mathlib.Logic.Relation
public import PolyFunServer.Core.Focus
public import PolyFunServer.Core.TokenUsage

/-!
# Transition specifications and rooted session protocols

This module defines universe-polymorphic `TransitionSpec S_in S_out` (an open
indexed protocol fragment over `IPFunctor S_out S_in` annotated with
`TokenUsage`), its operational step relations (`TransitionSpec.Step` and
`TransitionSpec.Steps`), and `Protocol S` (a rooted endomorphic session protocol
with an enforced `borrow_stays` invariant).

Composition combinators delegate directly to `IPFunctor.sum` and
`IPFunctor.focus`.
-/

@[expose] public section

universe u uS uS₁ uS₂ uA uA₁ uA₂ uB uC uD

namespace PolyFunServer.Core

/-- Open two-indexed protocol fragment from input state type `S_in` to output
state type `S_out`. Wraps `IPFunctor S_out S_in` together with a `TokenUsage`
policy for every request. -/
structure TransitionSpec (S_in : Type uS₁) (S_out : Type uS₂) :
    Type (max uS₁ uS₂ (uA + 1) (uB + 1)) where
  /-- Underlying indexed polynomial functor (source index `S_out`, output `S_in`). -/
  toIPFunctor : IPFunctor.{uS₂, uS₁, uA, uB} S_out S_in
  /-- Token lifecycle policy for each request available at state `s`. -/
  usage : (s : S_in) → toIPFunctor.A s → TokenUsage := fun _ _ ↦ .borrow

namespace TransitionSpec

/-- Request type available at state `s`. -/
abbrev Req {S_in : Type uS₁} {S_out : Type uS₂}
    (spec : TransitionSpec.{uS₁, uS₂, uA, uB} S_in S_out) (s : S_in) : Type uA :=
  spec.toIPFunctor.A s

/-- Response type for request `r` at state `s`. -/
abbrev Resp {S_in : Type uS₁} {S_out : Type uS₂}
    (spec : TransitionSpec.{uS₁, uS₂, uA, uB} S_in S_out) (s : S_in) (r : spec.Req s) : Type uB :=
  spec.toIPFunctor.B s r

/-- Successor state after request `r` in state `s` produces response `resp`. -/
abbrev next {S_in : Type uS₁} {S_out : Type uS₂}
    (spec : TransitionSpec.{uS₁, uS₂, uA, uB} S_in S_out)
    (s : S_in) (r : spec.Req s) (resp : spec.Resp s r) : S_out :=
  spec.toIPFunctor.src s r resp

/-- Coproduct of two transition specifications over shared state indices,
delegating to `IPFunctor.sum`. -/
def sum {S_in : Type uS₁} {S_out : Type uS₂}
    (P : TransitionSpec.{uS₁, uS₂, uA₁, uB} S_in S_out)
    (Q : TransitionSpec.{uS₁, uS₂, uA₂, uB} S_in S_out) :
    TransitionSpec.{uS₁, uS₂, max uA₁ uA₂, uB} S_in S_out where
  toIPFunctor := IPFunctor.sum P.toIPFunctor Q.toIPFunctor
  usage s := @Sum.rec _ _ (fun _ ↦ TokenUsage) (P.usage s) (Q.usage s)

/-- Affine state focus lifting `spec : TransitionSpec S_in S_out` to outer
indices `(P, Q)`, delegating directly to `IPFunctor.focus` and
`IPFunctor.focusSigmaLens`. -/
def focus {S_in : Type uS₁} {S_out : Type uS₂} {P : Type uC} {Q : Type uD}
    (preview : P → Option S_in)
    (update : P → S_out → Q)
    (spec : TransitionSpec.{uS₁, uS₂, uA, uB} S_in S_out) :
    TransitionSpec.{uC, uD, max uS₁ uA, uB} P Q where
  toIPFunctor := IPFunctor.focus preview update spec.toIPFunctor
  usage p x :=
    let mapped := (IPFunctor.focusSigmaLens preview update spec.toIPFunctor).toFunA ⟨p, x⟩
    spec.usage mapped.1 mapped.2

@[simp] theorem sum_usage_inl {S_in : Type uS₁} {S_out : Type uS₂}
    (P : TransitionSpec.{uS₁, uS₂, uA₁, uB} S_in S_out)
    (Q : TransitionSpec.{uS₁, uS₂, uA₂, uB} S_in S_out)
    (s : S_in) (a : P.Req s) :
    (P.sum Q).usage s (.inl a) = P.usage s a := rfl

@[simp] theorem sum_usage_inr {S_in : Type uS₁} {S_out : Type uS₂}
    (P : TransitionSpec.{uS₁, uS₂, uA₁, uB} S_in S_out)
    (Q : TransitionSpec.{uS₁, uS₂, uA₂, uB} S_in S_out)
    (s : S_in) (a : Q.Req s) :
    (P.sum Q).usage s (.inr a) = Q.usage s a := rfl

@[simp] theorem focus_usage {S_in : Type uS₁} {S_out : Type uS₂} {P : Type uC} {Q : Type uD}
    (preview : P → Option S_in) (update : P → S_out → Q)
    (spec : TransitionSpec.{uS₁, uS₂, uA, uB} S_in S_out) (p : P)
    (x : (IPFunctor.focus preview update spec.toIPFunctor).A p) :
    (spec.focus preview update).usage p x = spec.usage x.1.val x.2 := rfl

/-- Single legal transition step of an endomorphic `TransitionSpec`. -/
inductive Step {S : Type uS} (spec : TransitionSpec.{uS, uS, uA, uB} S S) : S → S → Prop where
  /-- Taking request `r` at state `s` and receiving `resp` steps to `spec.next s r resp`. -/
  | mk {s : S} (r : spec.Req s) (resp : spec.Resp s r) : Step spec s (spec.next s r resp)

/-- Reflexive-transitive closure of `TransitionSpec.Step`. -/
abbrev Steps {S : Type uS} (spec : TransitionSpec.{uS, uS, uA, uB} S S) : S → S → Prop :=
  Relation.ReflTransGen spec.Step

/-- Transport a single step forward along an `IPFunctor.Reindexing` whose
backward response map `h.arg` is surjective. -/
theorem Step.mapReindexing {S : Type uS₁} {T : Type uS₂}
    {P : TransitionSpec.{uS₁, uS₁, uA₁, uB} S S}
    {Q : TransitionSpec.{uS₂, uS₂, uA₂, uB} T T}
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
theorem Steps.mapReindexing {S : Type uS₁} {T : Type uS₂}
    {P : TransitionSpec.{uS₁, uS₁, uA₁, uB} S S}
    {Q : TransitionSpec.{uS₂, uS₂, uA₂, uB} T T}
    {f : S → T} (h : IPFunctor.Reindexing P.toIPFunctor Q.toIPFunctor f)
    (hsurj : ∀ s r resp, ∃ resp', h.arg s r resp' = resp)
    {s₁ s₂ : S} (hs : P.Steps s₁ s₂) :
    Q.Steps (f s₁) (f s₂) :=
  Relation.ReflTransGen.lift f (fun _ _ s ↦ Step.mapReindexing h hsurj s) s₁ s₂ hs

end TransitionSpec

/-- A complete rooted endomorphic session protocol over state space `S`.
Every `.borrow` transition is required to preserve the current state `s` so
read-only observations never require minting a fresh token. -/
structure Protocol (S : Type uS) : Type (max uS (uA + 1) (uB + 1))
    extends TransitionSpec.{uS, uS, uA, uB} S S where
  /-- Initial protocol state for unauthenticated or fresh sessions. -/
  init : S
  /-- Every `.borrow` operation preserves the current state. -/
  borrow_stays : ∀ (s : S) (r : toIPFunctor.A s) (resp : toIPFunctor.B s r),
    usage s r = .borrow → toIPFunctor.src s r resp = s

namespace Protocol

/-- Embed any plain `PFunctor` as a stateless 1-state `Protocol PUnit`
(`Protocol Unit` when `u = 0`). -/
def ofPFunctor (F : PFunctor.{uA, u}) (uPolicy : F.A → TokenUsage := fun _ ↦ .borrow) :
    Protocol.{u, uA, u} PUnit.{u + 1} where
  init := PUnit.unit
  toIPFunctor := { A := fun _ ↦ F.A, B := fun _ a ↦ F.B a, src := fun _ _ _ ↦ PUnit.unit }
  usage := fun _ a ↦ uPolicy a
  borrow_stays := fun _ _ _ _ ↦ rfl

/-- Any `IPFunctor` into a `Unique` target state space (such as `Unit` or `PUnit`)
has deterministic transitions, enabling `IPFunctor.Notation.Deterministic`
`do`-notation on every stateless `Protocol Unit`. -/
instance instDeterministicUnique {I : Type uS₁} {J : Type uS₂} [Unique I]
    (F : IPFunctor.{uS₁, uS₂, uA, uB} I J) :
    IPFunctor.DeterministicTransitions F where
  next _ _ := default
  spec _ _ _ := Unique.eq_default _

/-- States reachable from `P.init` in zero or more legal transitions. -/
abbrev Reachable {S : Type uS} (P : Protocol.{uS, uA, uB} S) (s : S) : Prop :=
  P.toTransitionSpec.Steps P.init s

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
    {s₁ s₂ : S} (hs : P.Reachable s₁) (hpath : P.toTransitionSpec.Steps s₁ s₂) :
    P.Reachable s₂ :=
  hs.trans hpath

/-- Build a protocol from two protocols sharing the same state type and `init`. -/
def sum {S : Type uS}
    (P : Protocol.{uS, uA₁, uB} S)
    (Q : Protocol.{uS, uA₂, uB} S)
    (_hinit : P.init = Q.init := by rfl) :
    Protocol.{uS, max uA₁ uA₂, uB} S where
  toTransitionSpec := P.toTransitionSpec.sum Q.toTransitionSpec
  init := P.init
  borrow_stays
    | s, .inl r₁, resp, hu => P.borrow_stays s r₁ resp hu
    | s, .inr r₂, resp, hu => Q.borrow_stays s r₂ resp hu

/-- Lift a sub-protocol `P : Protocol S` into an outer state space `T` via
`IPFunctor.focus` whenever `update` preserves the outer state on unchanged inner
states. -/
def focus {S : Type uS₁} {T : Type uS₂} (init : T)
    (preview : T → Option S) (update : T → S → T)
    (h_restore : ∀ t s, preview t = some s → update t s = t)
    (P : Protocol.{uS₁, uA, uB} S) :
    Protocol.{uS₂, max uS₁ uA, uB} T where
  toTransitionSpec := P.toTransitionSpec.focus preview update
  init := init
  borrow_stays t := fun ⟨⟨s, hs⟩, r⟩ resp hu ↦ by
    simpa [TransitionSpec.focus, IPFunctor.focus, P.borrow_stays s r resp hu] using
      h_restore t s hs

end Protocol

end PolyFunServer.Core
