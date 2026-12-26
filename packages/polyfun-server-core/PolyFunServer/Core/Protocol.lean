/-
Copyright (c) 2026 polyfun-server Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PolyFunServer.Core.Focus
public import PolyFunServer.Core.TokenUsage

/-!
# Transition specifications and rooted session protocols

This module defines `TransitionSpec S_in S_out` (an open indexed protocol
fragment over `PolyFun.IPFunctor S_out S_in` annotated with `TokenUsage`) and
`Protocol S` (a rooted endomorphic session protocol with an enforced
`borrow_stays` invariant).

Composition combinators delegate directly to `IPFunctor.sum` and
`IPFunctor.focus`.

## Main definitions

* `PolyFunServer.Core.TransitionSpec`: open two-indexed transition specification.
* `PolyFunServer.Core.TransitionSpec.sum`: coproduct over shared state indices.
* `PolyFunServer.Core.TransitionSpec.focus`: affine state focus delegating to
  `IPFunctor.focus`.
* `PolyFunServer.Core.Protocol`: rooted endomorphic protocol with `borrow_stays`.
* `PolyFunServer.Core.Protocol.ofPFunctor`: stateless 1-state specialization.
* `PolyFunServer.Core.Protocol.Reachable`: inductive reachability from `init`.
-/

@[expose] public section

namespace PolyFunServer.Core

/-- Open two-indexed protocol fragment from input state type `S_in` to output
state type `S_out`. Under the hood this wraps `IPFunctor S_out S_in` together
with a `TokenUsage` policy for every request. -/
structure TransitionSpec (S_in : Type) (S_out : Type := S_in) : Type 1 where
  /-- Underlying indexed polynomial functor (source index `S_out`, output `S_in`). -/
  toIPFunctor : IPFunctor.{0, 0, 0, 0} S_out S_in
  /-- Token lifecycle policy for each request available at state `s`. -/
  usage : (s : S_in) → toIPFunctor.A s → TokenUsage := fun _ _ ↦ .borrow

namespace TransitionSpec

/-- Coproduct of two transition specifications over shared state indices,
delegating to `IPFunctor.sum`. -/
def sum {S_in S_out : Type}
    (P Q : TransitionSpec S_in S_out) : TransitionSpec S_in S_out where
  toIPFunctor := IPFunctor.sum P.toIPFunctor Q.toIPFunctor
  usage s := @Sum.rec _ _ (fun _ ↦ TokenUsage) (P.usage s) (Q.usage s)

/-- Affine state focus lifting `spec : TransitionSpec S_in S_out` to outer
indices `(P, Q)`, delegating directly to `IPFunctor.focus` and
`IPFunctor.focusSigmaLens`. -/
def focus {S_in S_out P Q : Type}
    (preview : P → Option S_in)
    (update : P → S_out → Q)
    (spec : TransitionSpec S_in S_out) : TransitionSpec P Q where
  toIPFunctor := IPFunctor.focus preview update spec.toIPFunctor
  usage p x :=
    let mapped := (IPFunctor.focusSigmaLens preview update spec.toIPFunctor).toFunA ⟨p, x⟩
    spec.usage mapped.1 mapped.2

@[simp] theorem sum_usage_inl {S_in S_out : Type}
    (P Q : TransitionSpec S_in S_out) (s : S_in) (a : P.toIPFunctor.A s) :
    (P.sum Q).usage s (.inl a) = P.usage s a := rfl

@[simp] theorem sum_usage_inr {S_in S_out : Type}
    (P Q : TransitionSpec S_in S_out) (s : S_in) (a : Q.toIPFunctor.A s) :
    (P.sum Q).usage s (.inr a) = Q.usage s a := rfl

@[simp] theorem focus_usage {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q)
    (spec : TransitionSpec S_in S_out) (p : P)
    (x : (IPFunctor.focus preview update spec.toIPFunctor).A p) :
    (spec.focus preview update).usage p x = spec.usage x.1.val x.2 := rfl

end TransitionSpec

/-- A complete rooted endomorphic session protocol over state space `S`.
Every `.borrow` transition is required to preserve the current state `s` so
read-only observations never require minting a fresh token. -/
structure Protocol (S : Type) : Type 1 extends TransitionSpec S S where
  /-- Initial protocol state for unauthenticated or fresh sessions. -/
  init : S
  /-- Every `.borrow` operation preserves the current state. -/
  borrow_stays : ∀ (s : S) (r : toIPFunctor.A s) (resp : toIPFunctor.B s r),
    usage s r = .borrow → toIPFunctor.src s r resp = s

namespace Protocol

/-- Request type available at state `s`. -/
abbrev Req {S : Type} (P : Protocol S) (s : S) : Type := P.toIPFunctor.A s

/-- Response type for request `r` at state `s`. -/
abbrev Resp {S : Type} (P : Protocol S) (s : S) (r : P.Req s) : Type := P.toIPFunctor.B s r

/-- Successor state after request `r` in state `s` produces response `resp`. -/
abbrev next {S : Type} (P : Protocol S) (s : S) (r : P.Req s) (resp : P.Resp s r) : S :=
  P.toIPFunctor.src s r resp

/-- Stateless 1-state protocol (`Protocol Unit`) induced by any `PFunctor`. -/
def ofPFunctor (F : PFunctor.{0, 0}) (u : F.A → TokenUsage := fun _ ↦ .borrow) :
    Protocol Unit where
  init := ()
  toIPFunctor := { A := fun _ ↦ F.A, B := fun _ a ↦ F.B a, src := fun _ _ _ ↦ () }
  usage := fun _ a ↦ u a
  borrow_stays := fun _ _ _ _ ↦ rfl

/-- Inductive reachability closure of states attainable from `P.init`. -/
inductive Reachable {S : Type} (P : Protocol S) : S → Prop where
  /-- The initial state is always reachable. -/
  | init : P.Reachable P.init
  /-- Any valid step from a reachable state yields a reachable state. -/
  | step {s : S} (r : P.Req s) (resp : P.Resp s r) :
      P.Reachable s → P.Reachable (P.next s r resp)

/-- Build a protocol from two protocols sharing the same state type and `init`. -/
def sum {S : Type} (P Q : Protocol S) (_hinit : P.init = Q.init := by rfl) : Protocol S where
  toTransitionSpec := P.toTransitionSpec.sum Q.toTransitionSpec
  init := P.init
  borrow_stays := by
    intro s r resp hu
    cases r with
    | inl r₁ => exact P.borrow_stays s r₁ resp hu
    | inr r₂ => exact Q.borrow_stays s r₂ resp hu

/-- Lift a sub-protocol `P : Protocol S` into an outer state space `T` via
`IPFunctor.focus` whenever `update` preserves the outer state on unchanged inner
states. -/
def focus {S T : Type} (init : T)
    (preview : T → Option S) (update : T → S → T)
    (h_restore : ∀ t s, preview t = some s → update t s = t)
    (P : Protocol S) : Protocol T where
  toTransitionSpec := P.toTransitionSpec.focus preview update
  init := init
  borrow_stays := by
    intro t ⟨⟨s, hs⟩, r⟩ resp hu
    have hstay := P.borrow_stays s r resp hu
    change update t (P.toIPFunctor.src s r resp) = t
    rw [hstay]
    exact h_restore t s hs

end Protocol

end PolyFunServer.Core
