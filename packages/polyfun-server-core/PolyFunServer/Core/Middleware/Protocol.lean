module

public import PolyFun.IPFunctor.Free.Substitution
public import PolyFun.PFunctor.Free.Except
public import PolyFunServer.Core.Middleware.Basic
public import PolyFunServer.Core.Session

/-!
# Middleware for session protocols

A `Protocol S` is served by a handler of its Σ-erased interface
`P.toIPFunctor.sigmaPFunctor` (`Server`), so every `Middleware` applies to protocol servers
as is. This module adds the protocol-specific pieces:

* `Protocol.withError`: a protocol whose answers may also be errors that leave the state
  unchanged. Its Σ-erased interface is PolyFun's `PFunctor.withExcept` (by `rfl`).
* `CommandSubstitution.toMiddleware`: PolyFun's indexed substitutions
  (`IPFunctor.CommandSubstitution`) are the middleware that respect protocol states *by
  construction*: each leaf of a substituted tree carries a proof that its answer leads to the
  same next state. This bridges them to Σ-level middleware.
* `Adapter`: a server middleware and a client middleware that meet at a wire API.
* `runSession_simulate`: the generic simulation lemma behind "an adapter is invisible to
  honest clients".

## Main statements

* `CommandSubstitution.toSigmaFreeM_substitute`, `CommandSubstitution.runSession_toMiddleware`:
  running a session through the bridged middleware is running the substituted session.
* `runSession_simulate`: if a stateful handler answers every request at a state satisfying an
  invariant exactly as a server does (and re-establishes the invariant at the next protocol
  state), then any client session run through it returns what it returns against the server.
-/

@[expose] public section

universe u v uA uA₁ uA₂ uW uB uS

namespace PolyFunServer.Core

open PFunctor

/-! ## Protocols with an error channel -/

namespace Protocol

/-- The protocol `P` whose answers may also be errors of type `ε`. An error leaves the
protocol state unchanged; usage policies are inherited from `P`. -/
def withError {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uB) :
    Protocol.{uS, uA, uB} S where
  toIPFunctor :=
    { A := P.toIPFunctor.A
      B := fun s a ↦ Except ε (P.toIPFunctor.B s a)
      src := fun s a b ↦ match b with
        | .error _ => s
        | .ok b => P.toIPFunctor.src s a b }
  usage := P.usage
  init := P.init
  borrow_stays := by
    intro s r resp hu
    cases resp with
    | error _ => rfl
    | ok b => exact P.borrow_stays s r b hu

/-- The Σ-erased interface of `P.withError ε` is PolyFun's `withExcept` of `P`'s. -/
theorem withError_sigmaPFunctor {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uB) :
    (P.withError ε).toIPFunctor.sigmaPFunctor = P.toIPFunctor.sigmaPFunctor.withExcept ε :=
  rfl

end Protocol

/-! ## Indexed substitutions as middleware -/

namespace CommandSubstitution

variable {I : Type u} {P : IPFunctor.Endo.{u, uA₁, u} I} {Q : IPFunctor.Endo.{u, uA₂, u} I}

/-- The Σ-level middleware of an indexed substitution: a request `⟨s, a⟩` runs the erased
tree assigned to `a` and returns its answer. -/
def toMiddleware (h : IPFunctor.CommandSubstitution P Q) :
    Middleware P.sigmaPFunctor Q.sigmaPFunctor where
  toFun x := (fun y ↦ y.2.val) <$> IPFunctor.IFreeM.toSigmaFreeM Q (h x.1 x.2)

private theorem toSigmaFreeM_cast {X : I → Type u} {s t : I} (hst : s = t)
    (y : IPFunctor.IFreeM Q X s) :
    IPFunctor.IFreeM.toSigmaFreeM Q (hst ▸ y) = IPFunctor.IFreeM.toSigmaFreeM Q y := by
  subst hst
  rfl

/-- Erasing a substituted tree is interpreting the erased tree through the bridged
middleware. -/
theorem toSigmaFreeM_substitute (h : IPFunctor.CommandSubstitution P Q) {X : I → Type u}
    {s : I} (x : IPFunctor.IFreeM P X s) :
    (IPFunctor.IFreeM.toSigmaFreeM P x).liftM (toMiddleware h) =
      IPFunctor.IFreeM.toSigmaFreeM Q (x.substitute h) := by
  induction x using IPFunctor.IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind s a k ih =>
    rw [IPFunctor.IFreeM.toSigmaFreeM_liftBind, IPFunctor.IFreeM.substitute_liftBind,
      IPFunctor.IFreeM.toSigmaFreeM_bind, liftM_liftBind]
    change ((fun y ↦ y.2.val) <$> IPFunctor.IFreeM.toSigmaFreeM Q (h s a)) >>= _ = _
    rw [map_eq_pure_bind, bind_assoc]
    change FreeM.bind _ _ = FreeM.bind _ _
    congr 1
    funext y
    obtain ⟨t, b, hb⟩ := y
    change (IPFunctor.IFreeM.toSigmaFreeM P (k b)).liftM (toMiddleware h) = _
    rw [ih b, toSigmaFreeM_cast]

/-- Running a session through the bridged middleware runs the substituted session. -/
theorem runSession_toMiddleware {S : Type u} {P Q : Protocol.{u, uA, u} S}
    (h : IPFunctor.CommandSubstitution P.toIPFunctor Q.toIPFunctor)
    {m : Type u → Type v} [Monad m] [LawfulMonad m] (srv : Q.Server m)
    {X : S → Type u} {s : S} (client : ClientFamily P X s) :
    runSession (P := P) ((toMiddleware h).apply srv) client =
      runSession srv (client.substitute h) := by
  rw [runSession_eq_liftM_toSigmaFreeM, runSession_eq_liftM_toSigmaFreeM,
    Middleware.liftM_apply, toSigmaFreeM_substitute]

end CommandSubstitution

/-! ## Adapters -/

/-- An **adapter** compiles a front API onto a wire API and back: a server middleware
implementing `Wire` over the backend API `Back`, and a client middleware with private state
`S` implementing `Front` over `Wire`. Its correctness ("honest clients cannot tell") is a
simulation theorem relating `link` to a direct server; see `runSession_simulate`. -/
structure Adapter (Front : PFunctor.{uA₁, u}) (Wire : PFunctor.{uW, u})
    (Back : PFunctor.{uA₂, u}) (S : Type u) where
  /-- Server side: implements the wire API over the backend API. -/
  server : Middleware Wire Back
  /-- Client side: implements the front API over the wire API, with private state `S`. -/
  client : StatefulMiddleware Front Wire S

namespace Adapter

variable {Front : PFunctor.{uA₁, u}} {Wire : PFunctor.{uW, u}} {Back : PFunctor.{uA₂, u}}
  {S : Type u}

/-- Connect the client side to the server side in front of a backend with state `W`: the
state-separating composite of the two middleware. -/
abbrev link {m : Type u → Type v} [Monad m] {W : Type u} (A : Adapter Front Wire Back S)
    (backend : Handler.Stateful m W Back) : Handler.Stateful m (S × W) Front :=
  A.client.link (A.server.apply backend)

end Adapter

/-! ## The generic simulation lemma -/

/-- **Simulation.** Let `H` be a stateful handler of the error-extended interface of `P` with
state `σ`, and `srv` a server for `P`. Suppose that at every protocol state `s` and handler
state `t` related by `Inv`, `H` answers request `r` by running `srv` and returning its answer
as `.ok`, moving to a handler state related to the next protocol state. Then every client
session started in a related pair of states returns, through `H`, exactly what it returns
against `srv`. -/
theorem runSession_simulate {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ ε : Type u}
    (H : Handler.Stateful m σ (P.toIPFunctor.sigmaPFunctor.withExcept ε))
    (srv : P.Server m) (Inv : S → σ → Prop)
    (next : (s : S) → σ → (r : P.Req s) → P.Resp s r → σ)
    (hstep : ∀ s t (r : P.Req s), Inv s t →
      (H ⟨s, r⟩).run t = (fun b ↦ (Except.ok b, next s t r b)) <$> srv ⟨s, r⟩)
    (hinv : ∀ s t (r : P.Req s) b, Inv s t → Inv (P.next s r b) (next s t r b))
    {X : S → Type u} {s : S} (client : ClientFamily P X s) {t : σ} (ht : Inv s t) :
    Prod.fst <$> ((FreeM.withExcept (ε := ε)
        (IPFunctor.IFreeM.toSigmaFreeM P.toIPFunctor client)).liftM H).run t =
      Except.ok <$> runSession srv client := by
  induction client using IPFunctor.IFreeM.inductionOn generalizing t with
  | pure s x =>
    simp [runSession, IPFunctor.IFreeM.mapM]
  | liftBind s r k ih =>
    rw [IPFunctor.IFreeM.toSigmaFreeM_liftBind, FreeM.withExcept_liftBind,
      liftM_liftBind, StateT.run_bind, hstep s t r ht]
    simp only [bind_map_left, map_bind, runSession, IPFunctor.IFreeM.mapM_liftBind]
    refine bind_congr fun b ↦ ?_
    exact ih b (hinv s t r b ht)

end PolyFunServer.Core
