module

public import PolyFun.IPFunctor.Free.Basic
public import PolyFun.IPFunctor.Free.Family
public import PolyFun.IPFunctor.Free.Indexed
public import PolyFun.IPFunctor.Notation
public import PolyFun.IPFunctor.Notation.Indexed
public import PolyFun.IPFunctor.Notation.Deterministic
public import PolyFun.PFunctor.Handler.Free
public import PolyFunServer.Core.Protocol

/-!
# Servers, sessions, and local execution

This module pairs explicit 1-step Mealy coalgebra servers (`Server spec m`,
generalized over any `OpenProtocol`) with indexed free-monad sessions
(`ISession`, `Session`, `Session₂`) and re-exports their `do`-notation
elaborators.

Session runners delegate directly to `IPFunctor.IFreeM.mapM`,
`IPFunctor.FreeM.mapM`, and `IPFunctor.FreeM₂.mapM`, minimizing monad
assumptions and avoiding unnecessary `Sigma` allocations.
-/

@[expose] public section

universe u uS uS₁ uS₂ uA uA₁ uA₂ uB uC uD v

/-- Constructor-spelled unfolding equation for `PFunctor.FreeM.liftM`. -/
theorem PFunctor.FreeM.liftM_liftBind {P : PFunctor.{uA, u}} {m : Type u → Type v}
    [Pure m] [Bind m] {α : Type u} (interp : (a : P.A) → m (P.B a)) (a : P.A)
    (cont : P.B a → PFunctor.FreeM P α) :
    (PFunctor.FreeM.liftBind a cont).liftM interp = interp a >>= fun b ↦ (cont b).liftM interp :=
  rfl

namespace PolyFunServer.Core

/-- An explicit 1-step Mealy coalgebra server for any `OpenProtocol` (and, via
projection, any `Protocol`) in monad `m`, represented directly as a
`PFunctor.Handler` over `spec.toIPFunctor.sigmaPFunctor`. -/
abbrev Server {S₁ : Type uS₁} {S₂ : Type uS₂}
    (spec : OpenProtocol.{uS₁, uS₂, uA, uB} S₁ S₂) (m : Type uB → Type v) :=
  PFunctor.Handler m spec.toIPFunctor.sigmaPFunctor

namespace Server

/-- Construct a server from a curried handler function
`(s : S₁) → (r : spec.Req s) → m (spec.Resp s r)`. -/
def ofCurried {S₁ : Type uS₁} {S₂ : Type uS₂}
    {spec : OpenProtocol.{uS₁, uS₂, uA, uB} S₁ S₂} {m : Type uB → Type v}
    (f : (s : S₁) → (r : spec.Req s) → m (spec.Resp s r)) : Server spec m where
  toFun x := f x.1 x.2

@[simp] theorem ofCurried_apply {S₁ : Type uS₁} {S₂ : Type uS₂}
    {spec : OpenProtocol.{uS₁, uS₂, uA, uB} S₁ S₂} {m : Type uB → Type v}
    (f : (s : S₁) → (r : spec.Req s) → m (spec.Resp s r)) (s : S₁) (r : spec.Req s) :
    ofCurried f ⟨s, r⟩ = f s r := rfl

/-- Combine two servers over `OpenProtocol.sum`. -/
def sum {S₁ : Type uS₁} {S₂ : Type uS₂}
    {P : OpenProtocol.{uS₁, uS₂, uA₁, uB} S₁ S₂}
    {Q : OpenProtocol.{uS₁, uS₂, uA₂, uB} S₁ S₂}
    {m : Type uB → Type v}
    (hP : Server P m) (hQ : Server Q m) : Server (P.sum Q) m where
  toFun
    | ⟨s, .inl r⟩ => hP ⟨s, r⟩
    | ⟨s, .inr r⟩ => hQ ⟨s, r⟩

@[simp] theorem sum_inl {S₁ : Type uS₁} {S₂ : Type uS₂}
    {P : OpenProtocol.{uS₁, uS₂, uA₁, uB} S₁ S₂}
    {Q : OpenProtocol.{uS₁, uS₂, uA₂, uB} S₁ S₂}
    {m : Type uB → Type v} (hP : Server P m) (hQ : Server Q m) (s : S₁) (r : P.Req s) :
    sum hP hQ ⟨s, .inl r⟩ = hP ⟨s, r⟩ := rfl

@[simp] theorem sum_inr {S₁ : Type uS₁} {S₂ : Type uS₂}
    {P : OpenProtocol.{uS₁, uS₂, uA₁, uB} S₁ S₂}
    {Q : OpenProtocol.{uS₁, uS₂, uA₂, uB} S₁ S₂}
    {m : Type uB → Type v} (hP : Server P m) (hQ : Server Q m) (s : S₁) (r : Q.Req s) :
    sum hP hQ ⟨s, .inr r⟩ = hQ ⟨s, r⟩ := rfl

/-- Lift a server over `spec : OpenProtocol S₁ S₂` into `spec.focus preview update`. -/
@[simps] def focus {S₁ : Type uS₁} {S₂ : Type uS₂} {T₁ : Type uC} {T₂ : Type uD}
    {spec : OpenProtocol.{uS₁, uS₂, uA, uB} S₁ S₂}
    {m : Type uB → Type v}
    (preview : T₁ → Option S₁) (update : T₁ → S₂ → T₂)
    (srv : Server spec m) : Server (spec.focus preview update) m where
  toFun x := srv ⟨x.2.1.val, x.2.2⟩

/-- Pull back a server along an `IPFunctor.Lens`. -/
def comapLens {S₁ : Type uS₁} {S₂ : Type uS₂}
    {P : OpenProtocol.{uS₁, uS₂, uA₁, uB} S₁ S₂}
    {Q : OpenProtocol.{uS₁, uS₂, uA₂, uB} S₁ S₂}
    {m : Type uB → Type v} [Functor m]
    (srv : Server Q m)
    (l : IPFunctor.Lens P.toIPFunctor Q.toIPFunctor) : Server P m :=
  PFunctor.Handler.comapLens srv l.toSigmaLens

/-- Pull back a server along an `IPFunctor.Reindexing`. -/
def comapReindexing {S : Type uS₁} {T : Type uS₂}
    {P : OpenProtocol.Endo.{uS₁, uA₁, uB} S}
    {Q : OpenProtocol.Endo.{uS₂, uA₂, uB} T}
    {f : S → T} {m : Type uB → Type v} [Functor m]
    (srv : Server Q m)
    (r : IPFunctor.Reindexing P.toIPFunctor Q.toIPFunctor f) : Server P m :=
  PFunctor.Handler.comapLens srv r.toSigmaLens

/-- Execute one Mealy step returning the response paired with the updated state. -/
def step {S₁ : Type uS₁} {S₂ : Type uB}
    {spec : OpenProtocol.{uS₁, uB, uA, uB} S₁ S₂}
    {m : Type uB → Type v} [Functor m]
    (srv : Server spec m) (s : S₁) (r : spec.Req s) : m (spec.Resp s r × S₂) :=
  (fun resp ↦ (resp, spec.next s r resp)) <$> srv ⟨s, r⟩

end Server

/-- Server coalgebra alias scoped to a `Protocol` (projecting to `P.toOpenProtocol`). -/
abbrev Protocol.Server {S : Type uS₁} (P : Protocol.{uS₁, uA, uB} S) (m : Type uB → Type v) :=
  Core.Server P.toOpenProtocol m

/-- State-dependent session program over `P` starting at state `s` with leaf
return family `X : S → Type v`. -/
abbrev ISession {S : Type uS} (P : Protocol.{uS, uA, uB} S) (X : S → Type v) (s : S) :=
  IPFunctor.IFreeM P.toIPFunctor X s

/-- Session program over `P` starting at state `s` with constant return type.
Eta-reduced so Lean's `do` elaborator unfolds `Session P s` to `IPFunctor.FreeM`. -/
abbrev Session {S : Type uS} (P : Protocol.{uS, uA, uB} S) (s : S) :
    Type v → Type (max uS uA uB v) :=
  IPFunctor.FreeM P.toIPFunctor s

/-- Session program over `P` statically tracking both start state `s₁` and end
state `s₂`. Eta-reduced so Lean's `do` elaborator unfolds `Session₂ P s₁ s₂`
to `IPFunctor.FreeM₂`. -/
abbrev Session₂ {S : Type uS} (P : Protocol.{uS, uA, uB} S) (s₁ s₂ : S) :
    Type v → Type (max uS uA uB v) :=
  IPFunctor.FreeM₂ P.toIPFunctor s₁ s₂

/-- Single-request step in `ISession` returning the response value indexed by the
resulting successor state. -/
def ISession.lift {S : Type uS} (P : Protocol.{uS, uA, uB} S) {s : S} (r : P.Req s) :
    ISession P (fun s' ↦ { resp : P.Resp s r // P.next s r resp = s' }) s :=
  IPFunctor.IFreeM.liftBind r (fun resp ↦ IPFunctor.IFreeM.pure ⟨resp, rfl⟩)

/-- Single-request step delegating to `IPFunctor.FreeM.lift`, enabling
`IPFunctor.Notation.Deterministic` `do`-notation over `Session`. -/
@[reducible] def Session.lift {S : Type uS} (P : Protocol.{uS, uA, uB} S) (s : S) (r : P.Req s) :
    Session P s (P.Resp s r) :=
  IPFunctor.FreeM.lift s r

/-- Execute a state-dependent session against a server coalgebra via `IPFunctor.IFreeM.mapM`. -/
def ISession.run {S : Type u} {P : Protocol.{u, uA, u} S} {m : Type u → Type v} [Pure m] [Bind m]
    {X : S → Type u} (srv : P.Server m) {s : S}
    (sess : ISession P X s) : m (Σ s', X s') :=
  sess.mapM (fun s' r ↦ srv ⟨s', r⟩) (fun s' x ↦ pure ⟨s', x⟩)

@[simp] theorem ISession.run_pure {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {X : S → Type u}
    (srv : P.Server m) {s : S} (x : X s) :
    ISession.run srv (IPFunctor.IFreeM.pure x) = pure ⟨s, x⟩ := rfl

@[simp] theorem ISession.run_liftBind {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {X : S → Type u}
    (srv : P.Server m) {s : S} (r : P.Req s)
    (k : (b : P.Resp s r) → ISession P X (P.next s r b)) :
    ISession.run srv (IPFunctor.IFreeM.liftBind r k) =
      srv ⟨s, r⟩ >>= fun resp ↦ ISession.run srv (k resp) := rfl

/-- Execute a constant-return session directly via `IPFunctor.FreeM.mapM`,
avoiding intermediate `Sigma` allocation and needing only `[Pure m] [Bind m]`. -/
def Session.run {S : Type uS} {P : Protocol.{uS, uA, u} S} {m : Type u → Type v} [Pure m] [Bind m]
    {α : Type u} (srv : P.Server m) {s : S}
    (sess : Session P s α) : m α :=
  sess.mapM (fun s' r ↦ srv ⟨s', r⟩)

/-- Execute a two-index session directly via `IPFunctor.FreeM₂.mapM`. -/
def Session₂.run {S : Type uS} {P : Protocol.{uS, uA, u} S} {m : Type u → Type v}
    [Pure m] [Bind m] {α : Type u} (srv : P.Server m) {s₁ s₂ : S}
    (sess : Session₂ P s₁ s₂ α) : m α :=
  sess.mapM (fun s' r ↦ srv ⟨s', r⟩)

/-- Interpreting a session through `ISession.run` agrees with erasing its state
indices via `IPFunctor.IFreeM.toSigmaFreeM` and folding with `PFunctor.FreeM.liftM`. -/
theorem ISession.run_eq_liftM_toSigmaFreeM {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {X : S → Type u}
    (srv : P.Server m) {s : S} (sess : ISession P X s) :
    ISession.run srv sess = (IPFunctor.IFreeM.toSigmaFreeM P.toIPFunctor sess).liftM srv := by
  induction sess using IPFunctor.IFreeM.inductionOn with
  | pure s' x => rfl
  | liftBind s' r k ih =>
      simp only [ISession.run_liftBind,
        IPFunctor.IFreeM.toSigmaFreeM_liftBind, PFunctor.FreeM.liftM_liftBind]
      congr 1; funext resp; exact ih resp

/-- Interpreting a constant-return session through `Session.run` agrees with
erasing its state indices via `IPFunctor.FreeM.toSigmaFreeM` and folding with
`PFunctor.FreeM.liftM`. -/
theorem Session.run_eq_liftM_toSigmaFreeM {S : Type uS} {P : Protocol.{uS, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {α : Type u}
    (srv : P.Server m) {s : S} (sess : Session P s α) :
    Session.run srv sess = (IPFunctor.FreeM.toSigmaFreeM P.toIPFunctor sess).liftM srv := by
  induction sess using IPFunctor.IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind s' r k ih =>
      simp only [Session.run, IPFunctor.FreeM.mapM, IPFunctor.IFreeM.mapM_liftBind,
        IPFunctor.FreeM.toSigmaFreeM]
      congr 1; funext resp; exact ih resp

/-- Running a leaf-mapped session maps the resulting sigma pair. -/
@[simp] theorem ISession.run_imap {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {X Y : S → Type u}
    (srv : P.Server m) (f : ∀ s, X s → Y s) {s : S}
    (sess : ISession P X s) :
    ISession.run srv (sess.imap f) =
      (fun res : Σ s', X s' ↦ (⟨res.1, f res.1 res.2⟩ : Σ s', Y s')) <$> ISession.run srv sess := by
  rw [ISession.run_eq_liftM_toSigmaFreeM, ISession.run_eq_liftM_toSigmaFreeM,
    IPFunctor.IFreeM.toSigmaFreeM_imap]
  exact PFunctor.FreeM.liftM_map (fun res : Σ s', X s' ↦ (⟨res.1, f res.1 res.2⟩ : Σ s', Y s'))
    srv (IPFunctor.IFreeM.toSigmaFreeM P.toIPFunctor sess)

/-- Annotate every leaf of a session program with a proof that its terminal state
is attainable from the starting state `s` via `P.Steps`. -/
def ISession.attachSteps {S : Type u} {P : Protocol.{u, uA, u} S} {X : S → Type u} :
    {s : S} → ISession P X s →
      ISession P (fun s' ↦ PLift (P.Steps s s') × X s') s
  | _, .pure x => .pure (⟨.refl⟩, x)
  | _, .liftBind r k =>
      .liftBind r fun resp ↦
        (ISession.attachSteps (k resp)).imap fun _ p ↦
          (⟨.head (.mk r resp) p.1.down⟩, p.2)

/-- Running `sess.attachSteps` in any lawful monad `m` produces the exact same
trace and result distribution as `ISession.run`, while witnessing `P.Steps s s'` on
every outcome. -/
theorem ISession.run_attachSteps {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {X : S → Type u}
    (srv : P.Server m) {s : S} (sess : ISession P X s) :
    (fun res : Σ s', PLift (P.Steps s s') × X s' ↦
        (⟨res.1, res.2.2⟩ : Σ s', X s')) <$> ISession.run srv sess.attachSteps =
      ISession.run srv sess := by
  induction sess using IPFunctor.IFreeM.inductionOn with
  | pure _ _ => simp [ISession.attachSteps]
  | liftBind s' r k ih =>
      simp only [ISession.attachSteps, ISession.run_liftBind, map_bind, ISession.run_imap,
        Functor.map_map]
      exact bind_congr ih

/-- Pure (`Id`) execution of any session produces a terminal state reachable in
zero or more steps from its starting state `s`. -/
theorem ISession.steps_run_id {S : Type u} {P : Protocol.{u, uA, u} S} {X : S → Type u}
    (srv : P.Server Id) {s : S} (sess : ISession P X s) :
    P.Steps s (ISession.run srv sess).1 := by
  have heq := ISession.run_attachSteps srv sess
  have hfst : (ISession.run srv sess.attachSteps).1 = (ISession.run srv sess).1 :=
    congrArg Sigma.fst heq
  exact hfst ▸ (ISession.run srv sess.attachSteps).2.1.down

/-- Pure (`Id`) execution of any session starting from a reachable state ends in
a reachable state. -/
theorem ISession.reachable_run_id {S : Type u} {P : Protocol.{u, uA, u} S} {X : S → Type u}
    (srv : P.Server Id) {s : S} (sess : ISession P X s)
    (hs : P.Reachable s) :
    P.Reachable (ISession.run srv sess).1 :=
  hs.steps (ISession.steps_run_id srv sess)

end PolyFunServer.Core
