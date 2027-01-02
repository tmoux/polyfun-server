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

* `OpenProtocol.withExcept` and `Protocol.withExcept`: answers may also be errors that leave
  the state unchanged. The Σ-erased interface is `PFunctor.withExcept` (by `rfl`).
* `IPFunctor.CommandSubstitution.toMiddleware`: indexed substitutions are the middleware that
  respect protocol states *by construction*: each leaf of a substituted tree carries a proof that
  its answer leads to the same next state.
* `ISession.runExcept`, `Session.runExcept`, `Session₂.runExcept`,
  `ISession.runExcept_simulate`, `Session.runExcept_simulate`: error-aware session execution and
  the generic simulation lemmas behind bridge transparency.
-/

@[expose] public section

universe u v uA uA₁ uA₂ uB uS uS₁ uS₂ uI uε

namespace PolyFunServer.Core

open PFunctor

/-! ## Open and rooted protocols with an error channel -/

namespace OpenProtocol

/-- Open protocol `spec` whose answers may also be errors of type `ε` leaving the state
unchanged; usage policies are inherited from `spec`. -/
def withExcept {S : Type uS} (spec : OpenProtocol.Endo.{uS, uA, uB} S) (ε : Type uε) :
    OpenProtocol.Endo.{uS, uA, max uε uB} S where
  toIPFunctor :=
    { A := spec.toIPFunctor.A
      B := fun s a ↦ Except ε (spec.toIPFunctor.B s a)
      src := fun s a b ↦ match b with
        | .error _ => s
        | .ok b => spec.toIPFunctor.src s a b }
  usage := spec.usage

@[simp] theorem withExcept_A {S : Type uS} (spec : OpenProtocol.Endo.{uS, uA, uB} S) (ε : Type uε)
    (s : S) : (spec.withExcept ε).toIPFunctor.A s = spec.toIPFunctor.A s := rfl

@[simp] theorem withExcept_B {S : Type uS} (spec : OpenProtocol.Endo.{uS, uA, uB} S) (ε : Type uε)
    (s : S) (a : spec.Req s) :
    (spec.withExcept ε).toIPFunctor.B s a = Except ε (spec.toIPFunctor.B s a) := rfl

@[simp] theorem withExcept_src_error {S : Type uS} (spec : OpenProtocol.Endo.{uS, uA, uB} S)
    (ε : Type uε) (s : S) (a : spec.Req s) (e : ε) :
    (spec.withExcept ε).toIPFunctor.src s a (.error e) = s := rfl

@[simp] theorem withExcept_src_ok {S : Type uS} (spec : OpenProtocol.Endo.{uS, uA, uB} S)
    (ε : Type uε) (s : S) (a : spec.Req s) (b : spec.Resp s a) :
    (spec.withExcept ε).toIPFunctor.src s a (.ok b) = spec.toIPFunctor.src s a b := rfl

@[simp] theorem withExcept_usage {S : Type uS} (spec : OpenProtocol.Endo.{uS, uA, uB} S)
    (ε : Type uε) : (spec.withExcept ε).usage = spec.usage := rfl

end OpenProtocol

namespace Protocol

/-- The protocol `P` whose answers may also be errors of type `ε`. An error leaves the
protocol state unchanged; usage policies are inherited from `P`. -/
def withExcept {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε) :
    Protocol.{uS, uA, max uε uB} S where
  toOpenProtocol := P.toOpenProtocol.withExcept ε
  init := P.init
  next_eq_of_borrow
    | _, _, .error _, _ => rfl
    | s, r, .ok b, hu => P.next_eq_of_borrow s r b hu

@[simp] theorem withExcept_A {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε) (s : S) :
    (P.withExcept ε).toIPFunctor.A s = P.toIPFunctor.A s := rfl

@[simp] theorem withExcept_B {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε)
    (s : S) (a : P.Req s) :
    (P.withExcept ε).toIPFunctor.B s a = Except ε (P.toIPFunctor.B s a) := rfl

@[simp] theorem withExcept_src_error {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε)
    (s : S) (a : P.Req s) (e : ε) :
    (P.withExcept ε).toIPFunctor.src s a (.error e) = s := rfl

@[simp] theorem withExcept_src_ok {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε)
    (s : S) (a : P.Req s) (b : P.Resp s a) :
    (P.withExcept ε).toIPFunctor.src s a (.ok b) = P.toIPFunctor.src s a b := rfl

@[simp] theorem withExcept_usage {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε) :
    (P.withExcept ε).usage = P.usage := rfl

@[simp] theorem withExcept_init {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε) :
    (P.withExcept ε).init = P.init := rfl

/-- The Σ-erased interface of `P.withExcept ε` is `PFunctor.withExcept` of `P`'s. -/
theorem withExcept_sigmaPFunctor {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε) :
    (P.withExcept ε).toIPFunctor.sigmaPFunctor = P.toIPFunctor.sigmaPFunctor.withExcept ε :=
  rfl

end Protocol

/-- Lift a server returning errors in `ExceptT ε m` to a server for `spec.withExcept ε` in `m`,
delegating to `PFunctor.Handler.exceptAnswers`. -/
abbrev Server.ofExceptT {S : Type uS} {spec : OpenProtocol.Endo.{uS, uA, u} S} {ε : Type u}
    {m : Type u → Type v} (srv : Server spec (ExceptT ε m)) : Server (spec.withExcept ε) m :=
  PFunctor.Handler.exceptAnswers srv

end PolyFunServer.Core

/-! ## Indexed substitutions as middleware -/

namespace IPFunctor.CommandSubstitution

open PFunctor PolyFunServer.Core

/-- The Σ-level middleware of an indexed substitution: a request `⟨s, a⟩` runs the erased
tree assigned to `a` and returns its answer. -/
@[simps] def toMiddleware {I : Type uI} {P : Endo.{uI, uA₁, u} I} {Q : Endo.{uI, uA₂, u} I}
    (h : CommandSubstitution P Q) : Middleware P.sigmaPFunctor Q.sigmaPFunctor where
  toFun x := PFunctor.FreeM.map (fun y ↦ y.2.val) (IFreeM.toSigmaFreeM Q (h x.1 x.2))

/-- Bridging a lens substitution yields the one-call middleware of the erased sigma lens. -/
@[simp] theorem toMiddleware_toSubstitution {I : Type uI}
    {P : Endo.{uI, uA₁, u} I} {Q : Endo.{uI, uA₂, u} I} (l : IPFunctor.Lens P Q) :
    toMiddleware l.toSubstitution = Handler.ofLens l.toSigmaLens :=
  rfl

/-- Erasing a substituted tree is interpreting the erased tree through the bridged
middleware. -/
theorem toSigmaFreeM_substitute {I : Type u} {P : Endo.{u, uA₁, u} I} {Q : Endo.{u, uA₂, u} I}
    (h : CommandSubstitution P Q) {X : I → Type u} {s : I} (x : IFreeM P X s) :
    (IFreeM.toSigmaFreeM P x).liftM (toMiddleware h) =
      IFreeM.toSigmaFreeM Q (x.substitute h) := by
  induction x using IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind s a k ih =>
    simp only [IFreeM.toSigmaFreeM_liftBind, IFreeM.substitute_liftBind,
      IFreeM.toSigmaFreeM_bind, PFunctor.FreeM.liftM_liftBind, toMiddleware_apply]
    rw [← PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind_map]
    congr 1; funext ⟨_, b, rfl⟩
    exact ih b

/-- Running a session through the bridged middleware runs the substituted session. -/
theorem run_toMiddleware {S : Type u} {P : Protocol.{u, uA₁, u} S}
    {Q : Protocol.{u, uA₂, u} S} (h : CommandSubstitution P.toIPFunctor Q.toIPFunctor)
    {m : Type u → Type v} [Monad m] [LawfulMonad m] (srv : Q.Server m)
    {X : S → Type u} {s : S} (sess : ISession P X s) :
    ISession.run (P := P) ((toMiddleware h).wrap srv) sess =
      ISession.run srv (sess.substitute h) := by
  rw [ISession.run_eq_liftM_toSigmaFreeM, ISession.run_eq_liftM_toSigmaFreeM,
    Middleware.liftM_wrap, toSigmaFreeM_substitute]

end IPFunctor.CommandSubstitution

namespace PolyFunServer.Core

open PFunctor

/-! ## Error-aware session execution and simulation -/

/-- Execute a state-dependent session against a handler with explicit errors of type `ε`,
aborting on the first error response. -/
abbrev ISession.runExcept {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {ε : Type u} {X : S → Type u}
    (H : Handler m (P.toIPFunctor.sigmaPFunctor.withExcept ε))
    {s : S} (sess : ISession P X s) : m (Except ε (Σ s', X s')) :=
  (FreeM.withExcept (ε := ε) (IPFunctor.IFreeM.toSigmaFreeM P.toIPFunctor sess)).liftM H

/-- Execute a constant-return session against a handler with explicit errors of type `ε`,
aborting on the first error response. -/
abbrev Session.runExcept {S : Type uS} {P : Protocol.{uS, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {ε α : Type u}
    (H : Handler m (P.toIPFunctor.sigmaPFunctor.withExcept ε))
    {s : S} (sess : Session P s α) : m (Except ε α) :=
  (FreeM.withExcept (ε := ε) (IPFunctor.FreeM.toSigmaFreeM P.toIPFunctor sess)).liftM H

/-- Execute a two-index session against a handler with explicit errors of type `ε`,
aborting on the first error response. -/
abbrev Session₂.runExcept {S : Type uS} {P : Protocol.{uS, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {ε α : Type u}
    (H : Handler m (P.toIPFunctor.sigmaPFunctor.withExcept ε))
    {s₁ s₂ : S} (sess : Session₂ P s₁ s₂ α) : m (Except ε α) :=
  (FreeM.withExcept (ε := ε) (IPFunctor.FreeM.toSigmaFreeM P.toIPFunctor sess.toFreeM)).liftM H

/-- **Simulation.** Let `H` be a stateful handler of the error-extended interface of `P` with
state `σ`, and `srv` a server for `P`. Suppose that at every protocol state `s` and handler
state `t` related by `Inv`, `H` answers request `r` by running `srv` and returning its answer
as `.ok`, moving to a handler state related to the next protocol state. Then every session
started in a related pair of states returns, through `H`, exactly what it returns against `srv`. -/
theorem ISession.runExcept_simulate {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ ε : Type u}
    (H : Handler.Stateful m σ (P.toIPFunctor.sigmaPFunctor.withExcept ε))
    (srv : P.Server m) (Inv : S → σ → Prop)
    (next : (s : S) → σ → (r : P.Req s) → P.Resp s r → σ)
    (hstep : ∀ s t (r : P.Req s), Inv s t →
      (H ⟨s, r⟩).run t = (fun b ↦ (Except.ok b, next s t r b)) <$> srv ⟨s, r⟩)
    (hinv : ∀ s t (r : P.Req s) b, Inv s t → Inv (P.next s r b) (next s t r b))
    {X : S → Type u} {s : S} (sess : ISession P X s) {t : σ} (ht : Inv s t) :
    Prod.fst <$> (ISession.runExcept H sess).run t =
      Except.ok <$> ISession.run srv sess := by
  induction sess using IPFunctor.IFreeM.inductionOn generalizing t with
  | pure s x =>
    simp [ISession.runExcept, ISession.run, IPFunctor.IFreeM.mapM]
  | liftBind s r k ih =>
    rw [ISession.runExcept, IPFunctor.IFreeM.toSigmaFreeM_liftBind, FreeM.withExcept_liftBind,
      PFunctor.FreeM.liftM_liftBind, StateT.run_bind, hstep s t r ht]
    simp only [bind_map_left, map_bind, ISession.run, IPFunctor.IFreeM.mapM_liftBind]
    exact bind_congr fun b ↦ ih b (hinv s t r b ht)

/-- Constant-return counterpart of `ISession.runExcept_simulate`. -/
theorem Session.runExcept_simulate {S : Type uS} {P : Protocol.{uS, uA, u} S}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ ε α : Type u}
    (H : Handler.Stateful m σ (P.toIPFunctor.sigmaPFunctor.withExcept ε))
    (srv : P.Server m) (Inv : S → σ → Prop)
    (next : (s : S) → σ → (r : P.Req s) → P.Resp s r → σ)
    (hstep : ∀ s t (r : P.Req s), Inv s t →
      (H ⟨s, r⟩).run t = (fun b ↦ (Except.ok b, next s t r b)) <$> srv ⟨s, r⟩)
    (hinv : ∀ s t (r : P.Req s) b, Inv s t → Inv (P.next s r b) (next s t r b))
    {s : S} (sess : Session P s α) {t : σ} (ht : Inv s t) :
    Prod.fst <$> (Session.runExcept H sess).run t =
      Except.ok <$> Session.run srv sess := by
  induction sess using IPFunctor.FreeM.inductionOn generalizing t with
  | pure _ _ =>
    simp [Session.runExcept, Session.run, IPFunctor.FreeM.toSigmaFreeM_pure,
      IPFunctor.FreeM.mapM_pure]
  | liftBind s r k ih =>
    rw [Session.runExcept, IPFunctor.FreeM.toSigmaFreeM_liftBind, FreeM.withExcept_liftBind,
      PFunctor.FreeM.liftM_liftBind, StateT.run_bind, hstep s t r ht]
    simp only [bind_map_left, map_bind, Session.run, IPFunctor.FreeM.mapM_liftBind]
    exact bind_congr fun b ↦ ih b (hinv s t r b ht)

end PolyFunServer.Core
