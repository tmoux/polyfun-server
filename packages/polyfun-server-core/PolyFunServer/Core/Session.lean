/-
Copyright (c) 2026 polyfun-server Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PolyFun.IPFunctor.Free.Family
public import PolyFun.IPFunctor.Free.Indexed
public import PolyFun.PFunctor.Handler.Sum
public import PolyFunServer.Core.Protocol

/-!
# Servers, clients, and local session execution

This module pairs explicit 1-step Mealy coalgebra servers (`Server P m`) with
`PolyFun`'s inductive indexed free-monad clients (`ClientFamily`, `Client`,
`ClientIndexed`), reusing `IPFunctor.IFreeM.mapM`, `IPFunctor.IFreeM.toSigmaFreeM`,
`PFunctor.Handler.comapLens`, and `PFunctor.Handler.sum`.

## Main definitions

* `PolyFunServer.Core.Server`: explicit 1-step coalgebra handler for `P`.
* `PolyFunServer.Core.Server.sum`: combine servers over `TransitionSpec.sum`.
* `PolyFunServer.Core.Server.focus`: lift a server via `IPFunctor.focusSigmaLens`.
* `PolyFunServer.Core.ClientFamily`, `Client`, `ClientIndexed`: client aliases.
* `PolyFunServer.Core.runSession`, `runSessionVal`: structurally recursive runners.

## Main statements

* `PolyFunServer.Core.runSession_eq_liftM_toSigmaFreeM`: agrees with `PFunctor.FreeM.liftM`.
* `PolyFunServer.Core.runSessionId_reachable`: preserves `Protocol.Reachable`.
-/

@[expose] public section

universe v

namespace PolyFunServer.Core

/-- An explicit 1-step Mealy coalgebra server for `P` in monad `m`, represented
directly as a `PFunctor.Handler` over `P.toIPFunctor.sigmaPFunctor`. -/
abbrev Server {S : Type} (P : Protocol S) (m : Type → Type v) :=
  PFunctor.Handler m P.toIPFunctor.sigmaPFunctor

namespace Server

/-- Construct a server from a curried handler function
`(s : S) → (r : P.Req s) → m (P.Resp s r)`. -/
def mkCurried {S : Type} {P : Protocol S} {m : Type → Type v}
    (f : (s : S) → (r : P.Req s) → m (P.Resp s r)) : Server P m where
  toFun x := f x.1 x.2

@[simp] theorem mkCurried_apply {S : Type} {P : Protocol S} {m : Type → Type v}
    (f : (s : S) → (r : P.Req s) → m (P.Resp s r)) (s : S) (r : P.Req s) :
    mkCurried f ⟨s, r⟩ = f s r := rfl

/-- Combine two handlers over `TransitionSpec.sum`, delegating to
`PFunctor.Handler.sum` and `IPFunctor.sumSigmaLens`. -/
def sum {S_in S_out : Type} {P Q : TransitionSpec S_in S_out} {m : Type → Type v} [Functor m]
    (hP : PFunctor.Handler m P.toIPFunctor.sigmaPFunctor)
    (hQ : PFunctor.Handler m Q.toIPFunctor.sigmaPFunctor) :
    PFunctor.Handler m (P.sum Q).toIPFunctor.sigmaPFunctor :=
  (PFunctor.Handler.sum hP hQ).comapLens (IPFunctor.sumSigmaLens P.toIPFunctor Q.toIPFunctor)

/-- Lift a handler over `spec : TransitionSpec S_in S_out` into
`spec.focus preview update` via `PFunctor.Handler.comapLens` and
`IPFunctor.focusSigmaLens`. -/
def focus {S_in S_out P Q : Type} {spec : TransitionSpec S_in S_out}
    {m : Type → Type v} [Functor m]
    (preview : P → Option S_in) (update : P → S_out → Q)
    (h : PFunctor.Handler m spec.toIPFunctor.sigmaPFunctor) :
    PFunctor.Handler m (spec.focus preview update).toIPFunctor.sigmaPFunctor :=
  h.comapLens (IPFunctor.focusSigmaLens preview update spec.toIPFunctor)

/-- Convert a protocol server into a stateful Mealy transition returning the
updated protocol state paired with the response. -/
def toCoalgebra {S : Type} {P : Protocol S} {m : Type → Type v} [Functor m]
    (srv : Server P m) (s : S) (r : P.Req s) : m (P.Resp s r × S) :=
  (fun resp ↦ (resp, P.next s r resp)) <$> srv ⟨s, r⟩

end Server

/-- State-dependent client program over `P` starting at state `s` with leaf
return family `X : S → Type`. -/
abbrev ClientFamily {S : Type} (P : Protocol S) (X : S → Type) (s : S) : Type :=
  IPFunctor.IFreeM P.toIPFunctor X s

/-- Client program over `P` starting at state `s` with constant return type `α`. -/
abbrev Client {S : Type} (P : Protocol S) (s : S) (α : Type) : Type :=
  IPFunctor.FreeM P.toIPFunctor s α

/-- Client program over `P` statically tracking both start state `s₁` and end
state `s₂`. -/
abbrev ClientIndexed {S : Type} (P : Protocol S) (s₁ s₂ : S) (α : Type) : Type :=
  IPFunctor.FreeM₂ P.toIPFunctor s₁ s₂ α

/-- Single-request client step in `ClientFamily` returning the response value
indexed by the resulting successor state. -/
def Protocol.step {S : Type} (P : Protocol S) {s : S} (r : P.Req s) :
    ClientFamily P (fun s' ↦ { resp : P.Resp s r // P.next s r resp = s' }) s :=
  IPFunctor.IFreeM.liftBind r (fun resp ↦ IPFunctor.IFreeM.pure ⟨resp, rfl⟩)

/-- Single-request client step in `Client P s (P.Resp s r)`. -/
def Protocol.callFree {S : Type} (P : Protocol S) {s : S} (r : P.Req s) :
    Client P s (P.Resp s r) :=
  IPFunctor.IFreeM.liftBind r (fun resp ↦ IPFunctor.IFreeM.pure resp)

/-- Execute a client session against a server coalgebra by structural recursion
on the inductive client tree via `IPFunctor.IFreeM.mapM`. -/
def runSession {S : Type} {P : Protocol S} {m : Type → Type v} [Pure m] [Bind m]
    {X : S → Type} (srv : Server P m) {s : S}
    (client : ClientFamily P X s) : m (Σ s', X s') :=
  client.mapM (fun s' r ↦ srv ⟨s', r⟩) (fun s' x ↦ pure ⟨s', x⟩)

/-- Execute a constant-return client session, discarding the final state. -/
def runSessionVal {S : Type} {P : Protocol S} {m : Type → Type v} [Monad m]
    {α : Type} (srv : Server P m) {s : S}
    (client : Client P s α) : m α :=
  Sigma.snd <$> runSession srv client

/-- Interpreting a client through `runSession` agrees with erasing its state
indices via `IPFunctor.IFreeM.toSigmaFreeM` and folding with `PFunctor.FreeM.liftM`. -/
theorem runSession_eq_liftM_toSigmaFreeM {S : Type} {P : Protocol S}
    {m : Type → Type v} [Monad m] [LawfulMonad m] {X : S → Type}
    (srv : Server P m) {s : S} (client : ClientFamily P X s) :
    runSession srv client = (client.toSigmaFreeM).liftM srv := by
  induction client using IPFunctor.IFreeM.inductionOn with
  | pure s' x =>
      simp [runSession, IPFunctor.IFreeM.toSigmaFreeM, IPFunctor.IFreeM.mapM_pure]
  | liftBind s' r k ih =>
      simp only [runSession, IPFunctor.IFreeM.mapM_liftBind,
        IPFunctor.IFreeM.toSigmaFreeM_liftBind]
      change srv ⟨s', r⟩ >>= (fun resp ↦ runSession srv (k resp)) =
        srv ⟨s', r⟩ >>= (fun resp ↦ (k resp).toSigmaFreeM.liftM srv)
      congr 1
      funext resp
      exact ih resp

/-- Pure (`Id`) execution of any client starting from a reachable state ends in
a reachable state. -/
theorem runSessionId_reachable {S : Type} {P : Protocol S} {X : S → Type}
    (srv : Server P Id) {s : S} (client : ClientFamily P X s)
    (hs : P.Reachable s) :
    P.Reachable (runSession srv client).1 := by
  induction client using IPFunctor.IFreeM.inductionOn with
  | pure _ _ => exact hs
  | liftBind s' r k ih =>
      exact ih (srv ⟨s', r⟩) (.step r (srv ⟨s', r⟩) hs)

end PolyFunServer.Core
