module

public import PolyFunServer.Auth.Client
public import PolyFunServer.Auth.Reference

/-!
# Round-trip correctness of stateless session compilation

For any lawful codec, lawful sealer, constant clock `now`, and expiry policy that does not
issue already-expired tokens, running any client session through `authBridge` linked with
`refBackend` returns the same result as running the client directly against the application
server.

## Main statements

* `runSessionExcept_authBridge`: proved directly from `ISession.runExcept_simulate`.
* `runSessionValExcept_authBridge`: constant-return counterpart from `Session.runExcept_simulate`.
-/

@[expose] public section

universe uA v

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core PolyFunServer.Seal

section Roundtrip

variable {S Time Tok Seed Wire WireResp TokErr DErr : Type}
variable {P : Protocol.{0, uA, 0} S}

/-- Invariant maintained across an honest session: every spent identifier is strictly below
`counter`; when no token is held, the protocol is at `P.init`; when a token is held, it
verifies to unexpired, unspent claims matching the current protocol state `s` with an
identifier strictly below `counter`. -/
private def HonestInv [LE Time] [DecidableLE Time] (P : Protocol.{0, uA, 0} S) (now : Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr)
    (s : S) (st : Option Tok × RefNullifierState) : Prop :=
  (∀ i ∈ st.2.spent, i < st.2.counter) ∧
    match st.1 with
    | none => s = P.init
    | some tok =>
      ∃ c, B.verify tok = .ok c ∧ c.state = s ∧ c.expired now = false ∧
        c.id ∉ st.2.spent ∧ c.id < st.2.counter

/-- The combined client and store state after honestly processing request `r` at state `s`
with response `b`. -/
private def nextState (cfg : TokenPolicy S Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) (seed : Nat → Seed) (now : Time)
    (s : S) (st : Option Tok × RefNullifierState) (r : P.Req s) (b : P.Resp s r) :
    Option Tok × RefNullifierState :=
  let refSt1 :=
    match (P.usage s r).consumes, st.1 with
    | true, some tok =>
      match B.verify tok with
      | .ok c => { st.2 with spent := c.id :: st.2.spent }
      | .error _ => st.2
    | _, _ => st.2
  if (P.usage s r).issues then
    let s' := P.next s r b
    let tok' := B.mint ⟨s', refSt1.counter, cfg.expiry now s'⟩ (seed refSt1.counter)
    (some tok', { refSt1 with counter := refSt1.counter + 1 })
  else
    (st.1, refSt1)

private theorem expired_minted_false [LE Time] [DecidableLE Time]
    {cfg : TokenPolicy S Time} {now : Time}
    (hexp : ∀ s e, cfg.expiry now s = some e → ¬(e ≤ now)) (s' : S) (id : Nat) :
    TokenClaims.expired ⟨s', id, cfg.expiry now s'⟩ now = false := by
  unfold TokenClaims.expired
  cases h : cfg.expiry now s' with
  | none => rfl
  | some e =>
    simp only [Option.any_some, decide_eq_false_iff_not]
    exact hexp s' e h

private theorem runApp_refBackend {m : Type → Type v} [Monad m] [LawfulMonad m]
    (srv : P.Server m) (clock : m Time) (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) (seed : Nat → Seed) (now : Time)
    (claims : Option (TokenClaims S Nat Time)) (s : S) (r : P.Req s) (refSt : RefNullifierState) :
    (refBackend srv clock B seed).run (Compile.runApp cfg codec now claims s r) refSt =
      (fun b ↦
        if (P.usage s r).issues then
          let s' := P.next s r b
          (Except.ok ⟨codec.encodeResp s r b,
              some (B.mint ⟨s', refSt.counter, cfg.expiry now s'⟩ (seed refSt.counter))⟩,
            { refSt with counter := refSt.counter + 1 })
        else
          (Except.ok ⟨codec.encodeResp s r b, none⟩, refSt)) <$> srv ⟨s, r⟩ := by
  unfold Compile.runApp
  rw [Handler.Stateful.run_liftBind, refBackend_opApp, bind_map_left, map_eq_pure_bind]
  refine bind_congr fun b ↦ ?_
  split
  · rw [Handler.Stateful.run_liftBind, refBackend_opIssue, pure_bind]; rfl
  · rfl

private theorem runApp_client_finish {m : Type → Type v} [Monad m] [LawfulMonad m]
    (srv : P.Server m) (clock : m Time) (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) [codec.Lawful]
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) (seed : Nat → Seed) (now : Time)
    (claims : Option (TokenClaims S Nat Time)) (s : S) (r : P.Req s)
    (tok : Option Tok) (refSt : RefNullifierState)
    {k : Except (AuthError TokErr DErr) (TokenReply Tok WireResp) × RefNullifierState →
      m ((Except (ProtocolClientError TokErr DErr) (P.Resp s r) × Option Tok) × RefNullifierState)}
    (hk : ∀ acc st', k (.ok acc, st') =
      pure (((codec.decodeResp s r acc.body).mapError .badResponse, acc.newToken.or tok), st')) :
    ((fun res ↦ (res.1.1, res.1.2, res.2)) <$>
        ((refBackend srv clock B seed).run (Compile.runApp cfg codec now claims s r) refSt >>= k)) =
      (fun b ↦
        (Except.ok b,
          if (P.usage s r).issues then
            (some (B.mint ⟨P.next s r b, refSt.counter, cfg.expiry now (P.next s r b)⟩
                (seed refSt.counter)),
              { refSt with counter := refSt.counter + 1 })
          else (tok, refSt))) <$> srv ⟨s, r⟩ := by
  cases hm : (P.usage s r).issues <;>
    simp [hm, runApp_refBackend, bind_map_left, hk,
      ProtocolCodec.Lawful.decodeResp_encodeResp, Functor.map_map, Except.mapError]

private theorem checkNullifier_refBackend {m : Type → Type v} [Monad m] [LawfulMonad m]
    (srv : P.Server m) (clock : m Time) (cfg : TokenPolicy S Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) (seed : Nat → Seed)
    (claims : Option (TokenClaims S Nat Time)) (s : S) (r : P.Req s) (refSt : RefNullifierState)
    (hfresh : ∀ c, claims = some c → c.id ∉ refSt.spent)
    (k : FreeM (AuthServerE P Nat Time Tok TokErr)
      (Except (AuthError TokErr DErr) (TokenReply Tok WireResp))) :
    (refBackend srv clock B seed).run (Compile.checkNullifier cfg claims s r k) refSt =
      (refBackend srv clock B seed).run k
        (match (P.usage s r).consumes, claims with
        | true, some c => { refSt with spent := c.id :: refSt.spent }
        | _, _ => refSt) := by
  unfold Compile.checkNullifier Compile.nullifierOp?
  cases hcon : (P.usage s r).consumes with
  | false =>
    cases claims with
    | none => rfl
    | some c =>
      cases cfg.checkRevocationOnBorrow
      · simp
      · simp only [↓reduceIte]
        rw [Handler.Stateful.run_liftBind, refBackend_opCheck]
        simp [hfresh c rfl]
  | true =>
    cases claims with
    | none => rfl
    | some c =>
      rw [Handler.Stateful.run_liftBind, refBackend_opBurn]
      simp [hfresh c rfl]

private theorem honest_step [LE Time] [DecidableLE Time]
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (srv : P.Server m) (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) [codec.Lawful]
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr)
    (seed : Nat → Seed) (now : Time)
    (s : S) (st : Option Tok × RefNullifierState) (r : P.Req s) (hinv : HonestInv P now B s st) :
    ((authBridge cfg codec).link (refBackend srv (pure now) B seed) ⟨s, r⟩).run st =
      (fun b ↦ (Except.ok b, nextState cfg B seed now s st r b)) <$> srv ⟨s, r⟩ := by
  obtain ⟨tok, refSt⟩ := st
  rcases hinv with ⟨_, htok⟩
  rw [Bridge.link_apply_run]
  dsimp only [authBridge, compileClient, StateT.run, StateT.mk]
  rw [Handler.Stateful.run_liftBind, Handler.Stateful.reindex_apply]
  simp only [compile_apply, Handler.Stateful.run_liftBind, refBackend_opNow, map_pure, pure_bind]
  cases tok with
  | none =>
    simp only at htok; subst htok
    unfold Compile.afterVerify
    rw [ProtocolCodec.Lawful.decodeReq_encodeReq,
      checkNullifier_refBackend srv (pure now) cfg B seed none P.init r refSt (by simp)]
    cases hcon : (P.usage P.init r).consumes <;>
      · simp only [nextState, hcon]
        exact runApp_client_finish srv (pure now) cfg codec B seed now none P.init r
          none refSt (fun _ _ ↦ Handler.Stateful.run_pure _ _ _)
  | some tok =>
    obtain ⟨c, hverify, rfl, hexp, hnotspent, _⟩ := htok
    rw [Handler.Stateful.run_liftBind, refBackend_opVerify, pure_bind, hverify]
    simp only [hexp, Bool.false_eq_true, ↓reduceIte]
    unfold Compile.afterVerify
    rw [ProtocolCodec.Lawful.decodeReq_encodeReq,
      checkNullifier_refBackend srv (pure now) cfg B seed (some c) c.state r refSt
        (fun c' hc' ↦ by cases hc'; exact hnotspent)]
    cases hcon : (P.usage c.state r).consumes <;>
      · simp only [nextState, hcon, hverify]
        exact runApp_client_finish srv (pure now) cfg codec B seed now (some c) c.state r
          (some tok) _ (fun _ _ ↦ Handler.Stateful.run_pure _ _ _)

private theorem honest_inv [LE Time] [DecidableLE Time]
    (cfg : TokenPolicy S Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) [B.Lawful]
    (seed : Nat → Seed) (now : Time)
    (hexp : ∀ s e, cfg.expiry now s = some e → ¬(e ≤ now))
    (s : S) (st : Option Tok × RefNullifierState) (r : P.Req s) (b : P.Resp s r)
    (hinv : HonestInv P now B s st) :
    HonestInv P now B (P.next s r b) (nextState cfg B seed now s st r b) := by
  obtain ⟨tok, refSt⟩ := st
  rcases hinv with ⟨hspent, htok⟩
  have hmint : ∀ (refSt1 : RefNullifierState), (∀ i ∈ refSt1.spent, i < refSt1.counter) →
      HonestInv P now B (P.next s r b)
        (some (B.mint ⟨P.next s r b, refSt1.counter, cfg.expiry now (P.next s r b)⟩
          (seed refSt1.counter)), { refSt1 with counter := refSt1.counter + 1 }) := by
    intro refSt1 hs1
    refine ⟨fun i hi ↦ Nat.lt_succ_of_lt (hs1 i hi),
      ⟨P.next s r b, refSt1.counter, cfg.expiry now (P.next s r b)⟩,
      Sealer.Lawful.verify_mint _ _, rfl, expired_minted_false hexp _ _,
      fun hmem ↦ Nat.lt_irrefl _ (hs1 _ hmem), Nat.lt_succ_self _⟩
  cases hmintFlag : (P.usage s r).issues
  · have hborrow : P.usage s r = .borrow := (Usage.issues_eq_false_iff _).mp hmintFlag
    have hstay : P.next s r b = s := P.next_eq_of_borrow s r b hborrow
    simp only [nextState, hborrow, Usage.consumes_borrow, Usage.issues_borrow,
      Bool.false_eq_true, ↓reduceIte, hstay]
    exact ⟨hspent, htok⟩
  · simp only [nextState, hmintFlag, ↓reduceIte]
    cases tok with
    | none =>
      cases (P.usage s r).consumes <;> exact hmint refSt hspent
    | some tok =>
      obtain ⟨c, hverify, _, _, _, hlt⟩ := htok
      cases hcon : (P.usage s r).consumes
      · exact hmint refSt hspent
      · simpa [hverify] using hmint { refSt with spent := c.id :: refSt.spent } (by
          intro i hi
          cases hi with
          | head => exact hlt
          | tail _ hi => exact hspent i hi)

/-- **Round-trip correctness.** Under a lawful codec, a lawful sealer, a constant clock `now`,
and an expiry policy that does not immediately expire newly minted tokens, running any client
session through `authBridge` linked with `refBackend` produces the same result as running it
directly against `srv`. -/
theorem runSessionExcept_authBridge [LE Time] [DecidableLE Time]
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (srv : P.Server m) (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) [codec.Lawful]
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) [B.Lawful]
    (seed : Nat → Seed) (now : Time)
    (hexp : ∀ s e, cfg.expiry now s = some e → ¬(e ≤ now))
    {X : S → Type} (client : ISession P X P.init) :
    Prod.fst <$> (ISession.runExcept
        ((authBridge cfg codec).link (refBackend srv (pure now) B seed))
        client).run (none, {}) =
      Except.ok <$> ISession.run srv client :=
  ISession.runExcept_simulate
    ((authBridge cfg codec).link (refBackend srv (pure now) B seed))
    srv
    (HonestInv P now B)
    (nextState cfg B seed now)
    (honest_step srv cfg codec B seed now)
    (honest_inv cfg B seed now hexp)
    client
    ⟨(fun _ h ↦ nomatch h), rfl⟩

/-- Constant-return counterpart of `runSessionExcept_authBridge`. -/
theorem runSessionValExcept_authBridge [LE Time] [DecidableLE Time]
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (srv : P.Server m) (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) [codec.Lawful]
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) [B.Lawful]
    (seed : Nat → Seed) (now : Time)
    (hexp : ∀ s e, cfg.expiry now s = some e → ¬(e ≤ now))
    {α : Type} (client : Session P P.init α) :
    Prod.fst <$> (Session.runExcept
        ((authBridge cfg codec).link (refBackend srv (pure now) B seed))
        client).run (none, {}) =
      Except.ok <$> Session.run srv client :=
  Session.runExcept_simulate
    ((authBridge cfg codec).link (refBackend srv (pure now) B seed))
    srv
    (HonestInv P now B)
    (nextState cfg B seed now)
    (honest_step srv cfg codec B seed now)
    (honest_inv cfg B seed now hexp)
    client
    ⟨(fun _ h ↦ nomatch h), rfl⟩

end Roundtrip

end PolyFunServer.Auth
