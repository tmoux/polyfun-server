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
  unchanged. Its Σ-erased interface is `PFunctor.withExcept` (by `rfl`).
* `CommandSubstitution.toMiddleware`: indexed substitutions
  (`IPFunctor.CommandSubstitution`) are the middleware that respect protocol states *by
  construction*: each leaf of a substituted tree carries a proof that its answer leads to the
  same next state. This bridges them to Σ-level middleware.
* `Adapter`: a server middleware and a client middleware that meet at a wire API.
* `runSessionExcept`, `runSessionValExcept`, `runSession_simulate`, `runSessionVal_simulate`:
  error-aware session execution and the generic simulation lemmas behind adapter transparency.

## Main statements

* `CommandSubstitution.toSigmaFreeM_substitute`,
  `CommandSubstitution.runSession_toMiddleware`: running a session through the bridged
  middleware is running the substituted session.
* `runSession_simulate`, `runSessionVal_simulate`: if a stateful handler answers every request
  at a state satisfying an invariant exactly as a server does (and re-establishes the invariant
  at the next protocol state), then any client session run through it returns what it returns
  against the server.
-/

@[expose] public section

universe u v uA uA₁ uA₂ uW uB uS uI uε

namespace PolyFunServer.Core

open PFunctor

/-! ## Protocols with an error channel -/

namespace Protocol

/-- The protocol `P` whose answers may also be errors of type `ε`. An error leaves the
protocol state unchanged; usage policies are inherited from `P`. -/
def withError {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε) :
    Protocol.{uS, uA, max uε uB} S where
  toIPFunctor :=
    { A := P.toIPFunctor.A
      B := fun s a ↦ Except ε (P.toIPFunctor.B s a)
      src := fun s a b ↦ match b with
        | .error _ => s
        | .ok b => P.toIPFunctor.src s a b }
  usage := P.usage
  init := P.init
  borrow_stays
    | _, _, .error _, _ => rfl
    | s, r, .ok b, hu => P.borrow_stays s r b hu

@[simp] theorem withError_A {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε) (s : S) :
    (P.withError ε).toIPFunctor.A s = P.toIPFunctor.A s := rfl

@[simp] theorem withError_B {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε)
    (s : S) (a : P.Req s) :
    (P.withError ε).toIPFunctor.B s a = Except ε (P.toIPFunctor.B s a) := rfl

@[simp] theorem withError_src_error {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε)
    (s : S) (a : P.Req s) (e : ε) :
    (P.withError ε).toIPFunctor.src s a (.error e) = s := rfl

@[simp] theorem withError_src_ok {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε)
    (s : S) (a : P.Req s) (b : P.Resp s a) :
    (P.withError ε).toIPFunctor.src s a (.ok b) = P.toIPFunctor.src s a b := rfl

@[simp] theorem withError_usage {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε) :
    (P.withError ε).usage = P.usage := rfl

@[simp] theorem withError_init {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε) :
    (P.withError ε).init = P.init := rfl

/-- The Σ-erased interface of `P.withError ε` is `PFunctor.withExcept` of `P`'s. -/
theorem withError_sigmaPFunctor {S : Type uS} (P : Protocol.{uS, uA, uB} S) (ε : Type uε) :
    (P.withError ε).toIPFunctor.sigmaPFunctor = P.toIPFunctor.sigmaPFunctor.withExcept ε :=
  rfl

end Protocol

/-- Lift a server returning errors in `ExceptT ε m` to a server for `P.withError ε` in `m`,
delegating to `PFunctor.Handler.exceptAnswers`. -/
abbrev Server.ofExceptT {S : Type uS} {P : Protocol.{uS, uA, u} S} {ε : Type u}
    {m : Type u → Type v} (srv : P.Server (ExceptT ε m)) : (P.withError ε).Server m :=
  PFunctor.Handler.exceptAnswers srv

end PolyFunServer.Core

/-! ## Indexed substitutions as middleware -/

namespace PolyFunServer.Core.CommandSubstitution

open IPFunctor PFunctor

/-- The Σ-level middleware of an indexed substitution: a request `⟨s, a⟩` runs the erased
tree assigned to `a` and returns its answer. -/
@[simps] def toMiddleware {I : Type uI} {P : Endo.{uI, uA₁, u} I} {Q : Endo.{uI, uA₂, u} I}
    (h : IPFunctor.CommandSubstitution P Q) : Middleware P.sigmaPFunctor Q.sigmaPFunctor where
  toFun x := PFunctor.FreeM.map (fun y ↦ y.2.val) (IFreeM.toSigmaFreeM Q (h x.1 x.2))

/-- Bridging a lens substitution yields the one-call middleware of the erased sigma lens. -/
@[simp] theorem toMiddleware_toSubstitution {I : Type uI}
    {P : Endo.{uI, uA₁, u} I} {Q : Endo.{uI, uA₂, u} I} (l : IPFunctor.Lens P Q) :
    toMiddleware l.toSubstitution = Handler.ofLens (lensSigmaLens l) :=
  rfl

/-- Erasing a substituted tree is interpreting the erased tree through the bridged
middleware. -/
theorem toSigmaFreeM_substitute {I : Type u} {P : Endo.{u, uA₁, u} I} {Q : Endo.{u, uA₂, u} I}
    (h : IPFunctor.CommandSubstitution P Q) {X : I → Type u} {s : I} (x : IFreeM P X s) :
    (IFreeM.toSigmaFreeM P x).liftM (toMiddleware h) =
      IFreeM.toSigmaFreeM Q (x.substitute h) := by
  induction x using IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind s a k ih =>
    simp only [IFreeM.toSigmaFreeM_liftBind, IFreeM.substitute_liftBind,
      IFreeM.toSigmaFreeM_bind, freeM_liftM_liftBind, toMiddleware_apply]
    rw [← PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.bind_map]
    congr 1; funext ⟨_, b, rfl⟩
    exact ih b

/-- Running a session through the bridged middleware runs the substituted session. -/
theorem runSession_toMiddleware {S : Type u} {P : Protocol.{u, uA₁, u} S}
    {Q : Protocol.{u, uA₂, u} S} (h : IPFunctor.CommandSubstitution P.toIPFunctor Q.toIPFunctor)
    {m : Type u → Type v} [Monad m] [LawfulMonad m] (srv : Q.Server m)
    {X : S → Type u} {s : S} (client : ClientFamily P X s) :
    runSession (P := P) ((toMiddleware h).apply srv) client =
      runSession srv (client.substitute h) := by
  rw [runSession_eq_liftM_toSigmaFreeM, runSession_eq_liftM_toSigmaFreeM,
    Middleware.liftM_apply, toSigmaFreeM_substitute]

end PolyFunServer.Core.CommandSubstitution

namespace PolyFunServer.Core

open PFunctor

/-! ## Adapters -/

/-- An **adapter** compiles a front API onto a wire API and back: a server middleware
implementing `Wire` over the backend API `Back`, and a client middleware with private state
`S` implementing `Front` over `Wire`. Its correctness is a simulation theorem relating `link`
to a direct server; see `runSession_simulate`. -/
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
def link {m : Type u → Type v} [Monad m] {W : Type u} (A : Adapter Front Wire Back S)
    (backend : Handler.Stateful m W Back) : Handler.Stateful m (S × W) Front :=
  A.client.link (backend.reindex A.server)

@[simp] theorem link_apply_run {m : Type u → Type v} [Monad m] {W : Type u}
    (A : Adapter Front Wire Back S) (backend : Handler.Stateful m W Back)
    (a : Front.A) (s : S) (w : W) :
    (A.link backend a).run (s, w) =
      (fun r : (Front.B a × S) × W ↦ (r.1.1, (r.1.2, r.2))) <$>
        (backend.reindex A.server).run ((A.client a).run s) w :=
  rfl

/-- Stack an additional inner server middleware underneath an adapter's server side. -/
@[simps] def andThenServer {Core : PFunctor.{uA, u}} (A : Adapter Front Wire Back S)
    (inner : Middleware Back Core) : Adapter Front Wire Core S :=
  ⟨A.server.andThen inner, A.client⟩

end Adapter

/-! ## Error-aware session execution and simulation -/

/-- Execute a state-dependent client session against a handler with explicit errors of type `ε`,
aborting on the first error response. -/
abbrev runSessionExcept {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {ε : Type u} {X : S → Type u}
    (H : Handler m (P.toIPFunctor.sigmaPFunctor.withExcept ε))
    {s : S} (client : ClientFamily P X s) : m (Except ε (Σ s', X s')) :=
  (FreeM.withExcept (ε := ε) (IPFunctor.IFreeM.toSigmaFreeM P.toIPFunctor client)).liftM H

/-- Execute a constant-return client session against a handler with explicit errors of type `ε`,
aborting on the first error response. -/
abbrev runSessionValExcept {S : Type uS} {P : Protocol.{uS, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {ε α : Type u}
    (H : Handler m (P.toIPFunctor.sigmaPFunctor.withExcept ε))
    {s : S} (client : Client P s α) : m (Except ε α) :=
  (FreeM.withExcept (ε := ε) (IPFunctor.FreeM.toSigmaFreeM P.toIPFunctor client)).liftM H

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
    Prod.fst <$> (runSessionExcept H client).run t =
      Except.ok <$> runSession srv client := by
  induction client using IPFunctor.IFreeM.inductionOn generalizing t with
  | pure s x =>
    simp [runSessionExcept, runSession, IPFunctor.IFreeM.mapM]
  | liftBind s r k ih =>
    rw [runSessionExcept, IPFunctor.IFreeM.toSigmaFreeM_liftBind, FreeM.withExcept_liftBind,
      freeM_liftM_liftBind, StateT.run_bind, hstep s t r ht]
    simp only [bind_map_left, map_bind, runSession, IPFunctor.IFreeM.mapM_liftBind]
    exact bind_congr fun b ↦ ih b (hinv s t r b ht)

/-- Constant-return counterpart of `runSession_simulate`. -/
theorem runSessionVal_simulate {S : Type uS} {P : Protocol.{uS, uA, u} S}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {σ ε α : Type u}
    (H : Handler.Stateful m σ (P.toIPFunctor.sigmaPFunctor.withExcept ε))
    (srv : P.Server m) (Inv : S → σ → Prop)
    (next : (s : S) → σ → (r : P.Req s) → P.Resp s r → σ)
    (hstep : ∀ s t (r : P.Req s), Inv s t →
      (H ⟨s, r⟩).run t = (fun b ↦ (Except.ok b, next s t r b)) <$> srv ⟨s, r⟩)
    (hinv : ∀ s t (r : P.Req s) b, Inv s t → Inv (P.next s r b) (next s t r b))
    {s : S} (client : Client P s α) {t : σ} (ht : Inv s t) :
    Prod.fst <$> (runSessionValExcept H client).run t =
      Except.ok <$> runSessionVal srv client := by
  induction client using IPFunctor.FreeM.inductionOn generalizing t with
  | pure _ _ =>
    simp [runSessionValExcept, runSessionVal, IPFunctor.FreeM.toSigmaFreeM_pure,
      IPFunctor.FreeM.mapM_pure]
  | liftBind s r k ih =>
    rw [runSessionValExcept, IPFunctor.FreeM.toSigmaFreeM_liftBind, FreeM.withExcept_liftBind,
      freeM_liftM_liftBind, StateT.run_bind, hstep s t r ht]
    simp only [bind_map_left, map_bind, runSessionVal, IPFunctor.FreeM.mapM_liftBind]
    exact bind_congr fun b ↦ ih b (hinv s t r b ht)

end PolyFunServer.Core
