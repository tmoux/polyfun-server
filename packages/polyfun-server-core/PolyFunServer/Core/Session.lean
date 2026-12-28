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
# Servers, clients, and local session execution

This module pairs explicit 1-step Mealy coalgebra servers (`Server spec m`,
generalized over any `TransitionSpec`) with indexed free-monad clients
(`ClientFamily`, `Client`, `ClientIndexed`) and re-exports their
`do`-notation elaborators.

Session runners delegate directly to `IPFunctor.IFreeM.mapM`,
`IPFunctor.FreeM.mapM`, and `IPFunctor.FreeM₂.mapM`, minimizing monad
assumptions and avoiding unnecessary `Sigma` allocations.
-/

@[expose] public section

universe u uS uS₁ uS₂ uA uA₁ uA₂ uB uC uD v

namespace PolyFunServer.Core

/-- An explicit 1-step Mealy coalgebra server for any `TransitionSpec` (and, via
coercion, any `Protocol`) in monad `m`, represented directly as a
`PFunctor.Handler` over `spec.toIPFunctor.sigmaPFunctor`. -/
abbrev Server {S_in : Type uS₁} {S_out : Type uS₂}
    (spec : TransitionSpec.{uS₁, uS₂, uA, uB} S_in S_out) (m : Type uB → Type v) :=
  PFunctor.Handler m spec.toIPFunctor.sigmaPFunctor

namespace Server

/-- Construct a server from a curried handler function
`(s : S_in) → (r : spec.Req s) → m (spec.Resp s r)`. -/
def mkCurried {S_in : Type uS₁} {S_out : Type uS₂}
    {spec : TransitionSpec.{uS₁, uS₂, uA, uB} S_in S_out} {m : Type uB → Type v}
    (f : (s : S_in) → (r : spec.Req s) → m (spec.Resp s r)) : Server spec m where
  toFun x := f x.1 x.2

@[simp] theorem mkCurried_apply {S_in : Type uS₁} {S_out : Type uS₂}
    {spec : TransitionSpec.{uS₁, uS₂, uA, uB} S_in S_out} {m : Type uB → Type v}
    (f : (s : S_in) → (r : spec.Req s) → m (spec.Resp s r)) (s : S_in) (r : spec.Req s) :
    mkCurried f ⟨s, r⟩ = f s r := rfl

/-- Combine two servers over `TransitionSpec.sum`. -/
def sum {S_in : Type uS₁} {S_out : Type uS₂}
    {P : TransitionSpec.{uS₁, uS₂, uA₁, uB} S_in S_out}
    {Q : TransitionSpec.{uS₁, uS₂, uA₂, uB} S_in S_out}
    {m : Type uB → Type v}
    (hP : Server P m) (hQ : Server Q m) : Server (P.sum Q) m where
  toFun
    | ⟨s, .inl r⟩ => hP ⟨s, r⟩
    | ⟨s, .inr r⟩ => hQ ⟨s, r⟩

@[simp] theorem sum_apply_inl {S_in : Type uS₁} {S_out : Type uS₂}
    {P : TransitionSpec.{uS₁, uS₂, uA₁, uB} S_in S_out}
    {Q : TransitionSpec.{uS₁, uS₂, uA₂, uB} S_in S_out}
    {m : Type uB → Type v} (hP : Server P m) (hQ : Server Q m) (s : S_in) (r : P.Req s) :
    sum hP hQ ⟨s, .inl r⟩ = hP ⟨s, r⟩ := rfl

@[simp] theorem sum_apply_inr {S_in : Type uS₁} {S_out : Type uS₂}
    {P : TransitionSpec.{uS₁, uS₂, uA₁, uB} S_in S_out}
    {Q : TransitionSpec.{uS₁, uS₂, uA₂, uB} S_in S_out}
    {m : Type uB → Type v} (hP : Server P m) (hQ : Server Q m) (s : S_in) (r : Q.Req s) :
    sum hP hQ ⟨s, .inr r⟩ = hQ ⟨s, r⟩ := rfl

/-- Lift a server over `spec : TransitionSpec S_in S_out` into
`spec.focus preview update`. -/
@[simps] def focus {S_in : Type uS₁} {S_out : Type uS₂} {P : Type uC} {Q : Type uD}
    {spec : TransitionSpec.{uS₁, uS₂, uA, uB} S_in S_out}
    {m : Type uB → Type v}
    (preview : P → Option S_in) (update : P → S_out → Q)
    (h : Server spec m) : Server (spec.focus preview update) m where
  toFun x := h ⟨x.2.1.val, x.2.2⟩

/-- Pull back a server along an `IPFunctor.Lens`. -/
def comapLens {S_in : Type uS₁} {S_out : Type uS₂}
    {P : TransitionSpec.{uS₁, uS₂, uA₁, uB} S_in S_out}
    {Q : TransitionSpec.{uS₁, uS₂, uA₂, uB} S_in S_out}
    {m : Type uB → Type v} [Functor m]
    (l : IPFunctor.Lens P.toIPFunctor Q.toIPFunctor)
    (h : Server Q m) : Server P m :=
  PFunctor.Handler.comapLens h (lensSigmaLens l)

/-- Pull back a server along an `IPFunctor.Reindexing`. -/
def comapReindexing {S : Type uS₁} {T : Type uS₂}
    {P : TransitionSpec.{uS₁, uS₁, uA₁, uB} S S}
    {Q : TransitionSpec.{uS₂, uS₂, uA₂, uB} T T}
    {f : S → T} {m : Type uB → Type v} [Functor m]
    (r : IPFunctor.Reindexing P.toIPFunctor Q.toIPFunctor f)
    (h : Server Q m) : Server P m :=
  PFunctor.Handler.comapLens h (reindexingSigmaLens r)

/-- Convert a server into a stateful Mealy transition returning the response
paired with the updated state. -/
def toCoalgebra {S_in : Type uS₁} {S_out : Type uB}
    {spec : TransitionSpec.{uS₁, uB, uA, uB} S_in S_out}
    {m : Type uB → Type v} [Functor m]
    (srv : Server spec m) (s : S_in) (r : spec.Req s) : m (spec.Resp s r × S_out) :=
  (fun resp ↦ (resp, spec.next s r resp)) <$> srv ⟨s, r⟩

end Server

/-- Server coalgebra alias scoped to a `Protocol` (projecting to `P.toTransitionSpec`). -/
abbrev Protocol.Server {S : Type uS₁} (P : Protocol.{uS₁, uA, uB} S) (m : Type uB → Type v) :=
  Core.Server P.toTransitionSpec m

/-- State-dependent client program over `P` starting at state `s` with leaf
return family `X : S → Type v`. -/
abbrev ClientFamily {S : Type uS} (P : Protocol.{uS, uA, uB} S) (X : S → Type v) (s : S) :=
  IPFunctor.IFreeM P.toIPFunctor X s

/-- Client program over `P` starting at state `s` with constant return type.
Eta-reduced so Lean's `do` elaborator unfolds `Client P s` to `IPFunctor.FreeM`. -/
abbrev Client {S : Type uS} (P : Protocol.{uS, uA, uB} S) (s : S) :
    Type v → Type (max uS uA uB v) :=
  IPFunctor.FreeM P.toIPFunctor s

/-- Client program over `P` statically tracking both start state `s₁` and end
state `s₂`. Eta-reduced so Lean's `do` elaborator unfolds `ClientIndexed P s₁ s₂`
to `IPFunctor.FreeM₂`. -/
abbrev ClientIndexed {S : Type uS} (P : Protocol.{uS, uA, uB} S) (s₁ s₂ : S) :
    Type v → Type (max uS uA uB v) :=
  IPFunctor.FreeM₂ P.toIPFunctor s₁ s₂

/-- Single-request client step in `ClientFamily` returning the response value
indexed by the resulting successor state. -/
def Protocol.step {S : Type uS} (P : Protocol.{uS, uA, uB} S) {s : S} (r : P.Req s) :
    ClientFamily P (fun s' ↦ { resp : P.Resp s r // P.next s r resp = s' }) s :=
  IPFunctor.IFreeM.liftBind r (fun resp ↦ IPFunctor.IFreeM.pure ⟨resp, rfl⟩)

/-- Single-request client step delegating to `IPFunctor.FreeM.lift`, enabling
`IPFunctor.Notation.Deterministic` `do`-notation over `Client`. -/
@[reducible] def Protocol.call {S : Type uS} (P : Protocol.{uS, uA, uB} S) (s : S) (r : P.Req s) :
    Client P s (P.Resp s r) :=
  IPFunctor.FreeM.lift s r

/-- Execute a state-dependent client session against a server coalgebra via
`IPFunctor.IFreeM.mapM`. -/
def runSession {S : Type u} {P : Protocol.{u, uA, u} S} {m : Type u → Type v} [Pure m] [Bind m]
    {X : S → Type u} (srv : Server P.toTransitionSpec m) {s : S}
    (client : ClientFamily P X s) : m (Σ s', X s') :=
  client.mapM (fun s' r ↦ srv ⟨s', r⟩) (fun s' x ↦ pure ⟨s', x⟩)

@[simp] theorem runSession_pure {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {X : S → Type u}
    (srv : Server P.toTransitionSpec m) {s : S} (x : X s) :
    runSession srv (IPFunctor.IFreeM.pure x) = pure ⟨s, x⟩ := rfl

@[simp] theorem runSession_liftBind {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {X : S → Type u}
    (srv : Server P.toTransitionSpec m) {s : S} (r : P.Req s)
    (k : (b : P.Resp s r) → ClientFamily P X (P.next s r b)) :
    runSession srv (IPFunctor.IFreeM.liftBind r k) =
      srv ⟨s, r⟩ >>= fun resp ↦ runSession srv (k resp) := rfl

/-- Execute a constant-return client session directly via `IPFunctor.FreeM.mapM`,
avoiding intermediate `Sigma` allocation and needing only `[Pure m] [Bind m]`. -/
def runSessionVal {S : Type uS} {P : Protocol.{uS, uA, u} S} {m : Type u → Type v} [Pure m] [Bind m]
    {α : Type u} (srv : Server P.toTransitionSpec m) {s : S}
    (client : Client P s α) : m α :=
  client.mapM (fun s' r ↦ srv ⟨s', r⟩)

/-- Execute a two-index client session directly via `IPFunctor.FreeM₂.mapM`. -/
def runSessionIndexed {S : Type uS} {P : Protocol.{uS, uA, u} S} {m : Type u → Type v}
    [Pure m] [Bind m] {α : Type u} (srv : Server P.toTransitionSpec m) {s₁ s₂ : S}
    (client : ClientIndexed P s₁ s₂ α) : m α :=
  client.mapM (fun s' r ↦ srv ⟨s', r⟩)

/-- Constructor-spelled unfolding equation for `PFunctor.FreeM.liftM`. -/
theorem freeM_liftM_liftBind {P : PFunctor.{uA, u}} {m : Type u → Type v} [Pure m] [Bind m]
    {α : Type u} (interp : (a : P.A) → m (P.B a)) (a : P.A)
    (cont : P.B a → PFunctor.FreeM P α) :
    (PFunctor.FreeM.liftBind a cont).liftM interp = interp a >>= fun b ↦ (cont b).liftM interp :=
  rfl

/-- Interpreting a client through `runSession` agrees with erasing its state
indices via `IPFunctor.IFreeM.toSigmaFreeM` and folding with `PFunctor.FreeM.liftM`. -/
theorem runSession_eq_liftM_toSigmaFreeM {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {X : S → Type u}
    (srv : Server P.toTransitionSpec m) {s : S} (client : ClientFamily P X s) :
    runSession srv client = (IPFunctor.IFreeM.toSigmaFreeM P.toIPFunctor client).liftM srv := by
  induction client using IPFunctor.IFreeM.inductionOn with
  | pure s' x => rfl
  | liftBind s' r k ih =>
      simp only [runSession_liftBind,
        IPFunctor.IFreeM.toSigmaFreeM_liftBind, freeM_liftM_liftBind]
      congr 1; funext resp; exact ih resp

/-- Interpreting a constant-return client through `runSessionVal` agrees with
erasing its state indices via `IPFunctor.FreeM.toSigmaFreeM` and folding with
`PFunctor.FreeM.liftM`. -/
theorem runSessionVal_eq_liftM_toSigmaFreeM {S : Type uS} {P : Protocol.{uS, uA, u} S}
    {m : Type u → Type v} [Pure m] [Bind m] {α : Type u}
    (srv : Server P.toTransitionSpec m) {s : S} (client : Client P s α) :
    runSessionVal srv client = (IPFunctor.FreeM.toSigmaFreeM P.toIPFunctor client).liftM srv := by
  induction client using IPFunctor.IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind s' r k ih =>
      simp only [runSessionVal, IPFunctor.FreeM.mapM, IPFunctor.IFreeM.mapM_liftBind,
        IPFunctor.FreeM.toSigmaFreeM]
      congr 1; funext resp; exact ih resp

/-- Running a leaf-mapped session maps the resulting sigma pair. -/
@[simp] theorem runSession_imap {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {X Y : S → Type u}
    (srv : Server P.toTransitionSpec m) (f : ∀ s, X s → Y s) {s : S}
    (client : ClientFamily P X s) :
    runSession srv (client.imap f) =
      (fun res : Σ s', X s' ↦ (⟨res.1, f res.1 res.2⟩ : Σ s', Y s')) <$> runSession srv client := by
  rw [runSession_eq_liftM_toSigmaFreeM, runSession_eq_liftM_toSigmaFreeM,
    IPFunctor.IFreeM.toSigmaFreeM_imap]
  exact PFunctor.FreeM.liftM_map (fun res : Σ s', X s' ↦ (⟨res.1, f res.1 res.2⟩ : Σ s', Y s'))
    srv (IPFunctor.IFreeM.toSigmaFreeM P.toIPFunctor client)

/-- Annotate every leaf of a client program with a proof that its terminal state
is attainable from the starting state `s` via `P.toTransitionSpec.Steps`. -/
def ClientFamily.attachSteps {S : Type u} {P : Protocol.{u, uA, u} S} {X : S → Type u} :
    {s : S} → ClientFamily P X s →
      ClientFamily P (fun s' ↦ PLift (P.toTransitionSpec.Steps s s') × X s') s
  | _, .pure x => .pure (⟨.refl⟩, x)
  | _, .liftBind r k =>
      .liftBind r fun resp ↦
        (ClientFamily.attachSteps (k resp)).imap fun _ p ↦
          (⟨.head (.mk r resp) p.1.down⟩, p.2)

/-- Running `client.attachSteps` in any lawful monad `m` produces the exact same
trace and result distribution as `runSession`, while witnessing `P.Steps s s'` on
every outcome. -/
theorem runSession_attachSteps {S : Type u} {P : Protocol.{u, uA, u} S}
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {X : S → Type u}
    (srv : Server P.toTransitionSpec m) {s : S} (client : ClientFamily P X s) :
    (fun res : Σ s', PLift (P.toTransitionSpec.Steps s s') × X s' ↦
        (⟨res.1, res.2.2⟩ : Σ s', X s')) <$> runSession srv client.attachSteps =
      runSession srv client := by
  induction client using IPFunctor.IFreeM.inductionOn with
  | pure _ _ => simp [ClientFamily.attachSteps]
  | liftBind s' r k ih =>
      simp only [ClientFamily.attachSteps, runSession_liftBind, map_bind, runSession_imap,
        Functor.map_map]
      exact bind_congr ih

/-- Pure (`Id`) execution of any client produces a terminal state reachable in
zero or more steps from its starting state `s`. -/
theorem runSessionId_steps {S : Type u} {P : Protocol.{u, uA, u} S} {X : S → Type u}
    (srv : Server P.toTransitionSpec Id) {s : S} (client : ClientFamily P X s) :
    P.toTransitionSpec.Steps s (runSession srv client).1 := by
  have heq := runSession_attachSteps srv client
  have hfst : (runSession srv client.attachSteps).1 = (runSession srv client).1 :=
    congrArg Sigma.fst heq
  exact hfst ▸ (runSession srv client.attachSteps).2.1.down

/-- Pure (`Id`) execution of any client starting from a reachable state ends in
a reachable state. -/
theorem runSessionId_reachable {S : Type u} {P : Protocol.{u, uA, u} S} {X : S → Type u}
    (srv : Server P.toTransitionSpec Id) {s : S} (client : ClientFamily P X s)
    (hs : P.Reachable s) :
    P.Reachable (runSession srv client).1 :=
  hs.steps (runSessionId_steps srv client)

end PolyFunServer.Core
