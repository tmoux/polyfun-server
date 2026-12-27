module

public import PolyFunServerAuth.Client
public import PolyFunServerAuth.Reference

/-!
# Round-trip correctness of stateless session compilation

For any lawful codec, lawful sealer, constant clock `now`, and TTL policy that does not issue
already-expired tokens, running any client session through `authAdapter` linked with
`refBackend` returns the same result as running the client directly against the application
server.

## Main definitions

* `HonestInv`: the state invariant relating the logical protocol state `s` to the client's
  `Option Tok` and the reference store `RefStore`.
* `nextState`: the deterministic state update performed by one honest request.

## Main statements

* `runRemote_compile`: proved directly from `PolyFunServer.Core.runSession_simulate`.
-/

@[expose] public section

universe v

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core PolyFunServer.Seal

section Roundtrip

variable {S Time Tok Seed Wire WireResp TokErr DErr : Type}
variable [LE Time] [DecidableRel (α := Time) (· ≤ ·)] [Add Time]

/-- Invariant maintained across an honest session: every spent identifier is strictly below
`counter`; when no token is held, the protocol is at `P.init`; when a token is held, it
verifies to unexpired, unspent claims matching the current protocol state `s` with an
identifier strictly below `counter`. -/
def HonestInv (P : Protocol.{0, 0, 0} S) (now : Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr)
    (s : S) (st : Option Tok × RefStore) : Prop :=
  (∀ i ∈ st.2.spent, i < st.2.counter) ∧
    match st.1 with
    | none => s = P.init
    | some tok =>
      ∃ c, B.verify tok = .ok c ∧ c.state = s ∧ c.expired now = false ∧
        c.id ∉ st.2.spent ∧ c.id < st.2.counter

/-- The combined client and store state after honestly processing request `r` at state `s`
with response `b`. -/
def nextState {P : Protocol.{0, 0, 0} S} (cfg : AuthConfig S Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) (seed : Nat → Seed) (now : Time)
    (s : S) (st : Option Tok × RefStore) (r : P.Req s) (b : P.Resp s r) :
    Option Tok × RefStore :=
  let refSt1 :=
    match P.usage s r, st.1 with
    | .consume, some tok =>
      match B.verify tok with
      | .ok c => { st.2 with spent := c.id :: st.2.spent }
      | .error _ => st.2
    | _, _ => st.2
  if (P.usage s r).mintsToken then
    let s' := P.next s r b
    let exp' := (cfg.ttl s').map (now + ·)
    let tok' := B.mint ⟨s', refSt1.counter, exp'⟩ (seed refSt1.counter)
    (some tok', { refSt1 with counter := refSt1.counter + 1 })
  else
    (st.1, refSt1)

private theorem expired_minted_false {cfg : AuthConfig S Time} {now : Time}
    (httl : ∀ s d, cfg.ttl s = some d → ¬(now + d ≤ now)) (s' : S) (id : Nat) :
    TokenClaims.expired ⟨s', id, (cfg.ttl s').map (now + ·)⟩ now = false := by
  unfold TokenClaims.expired
  cases h : cfg.ttl s' with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Option.any_some, decide_eq_false_iff_not]
    exact httl s' d h

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem runApp_refBackend {P : Protocol.{0, 0, 0} S}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (srv : P.Server m) (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) (seed : Nat → Seed) (now : Time)
    (claims : Option (TokenClaims S Nat Time)) (s : S) (r : P.Req s) (refSt : RefStore) :
    ((runApp cfg codec now claims s r).liftM
        (refBackend srv (ClockE.const now) B seed)).run refSt =
      (fun b ↦
        if (P.usage s r).mintsToken then
          let s' := P.next s r b
          let exp' := (cfg.ttl s').map (now + ·)
          (Except.ok ⟨codec.encodeResp s r b,
              some (B.mint ⟨s', refSt.counter, exp'⟩ (seed refSt.counter))⟩,
            { refSt with counter := refSt.counter + 1 })
        else
          (Except.ok ⟨codec.encodeResp s r b, none⟩, refSt)) <$> srv ⟨s, r⟩ := by
  unfold runApp
  rw [liftM_liftBind, StateT.run_bind, refBackend_opApp, bind_map_left, map_eq_pure_bind]
  refine bind_congr fun b ↦ ?_
  split
  · rw [liftM_liftBind, StateT.run_bind, refBackend_opIssue, pure_bind]
    rfl
  · rfl

private theorem honest_step {P : Protocol.{0, 0, 0} S}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (srv : P.Server m) (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) [codec.Lawful]
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr)
    (seed : Nat → Seed) (now : Time)
    (s : S) (st : Option Tok × RefStore) (r : P.Req s) (hinv : HonestInv P now B s st) :
    ((authAdapter cfg codec).link (refBackend srv (ClockE.const now) B seed) ⟨s, r⟩).run st =
      (fun b ↦ (Except.ok b, nextState cfg B seed now s st r b)) <$> srv ⟨s, r⟩ := by
  obtain ⟨tok, refSt⟩ := st
  rcases hinv with ⟨_hspent, htok⟩
  rw [Adapter.link, Handler.Stateful.link_apply_run]
  dsimp only [authAdapter, clientMiddleware, StateT.run, StateT.mk]
  rw [Handler.Stateful.run_liftBind, Handler.comp_apply]
  unfold compile
  dsimp only
  rw [liftM_liftBind, StateT.run_bind, refBackend_opNow, ClockE.const_apply, map_pure, pure_bind]
  cases tok with
  | none =>
    simp only at htok
    subst htok
    unfold afterVerify
    rw [ProtocolCodec.Lawful.decodeReq_encodeReq]
    cases hu : P.usage P.init r <;>
      simp [hu, runApp_refBackend, bind_map_left, Handler.Stateful.run_pure,
        ProtocolCodec.Lawful.decodeResp_encodeResp, nextState, Functor.map_map]
  | some tok =>
    obtain ⟨⟨sc, idc, expc⟩, hverify, rfl, hexp, hnotspent, _hlt⟩ := htok
    rw [liftM_liftBind, StateT.run_bind, refBackend_opVerify, pure_bind, hverify]
    simp only [hexp, Bool.false_eq_true, ↓reduceIte]
    unfold afterVerify
    rw [ProtocolCodec.Lawful.decodeReq_encodeReq]
    cases hu : P.usage sc r with
    | borrow =>
      simp [hu, runApp_refBackend, bind_map_left, Handler.Stateful.run_pure,
        ProtocolCodec.Lawful.decodeResp_encodeResp, nextState, Functor.map_map]
    | spawn =>
      simp [hu, runApp_refBackend, bind_map_left, Handler.Stateful.run_pure,
        ProtocolCodec.Lawful.decodeResp_encodeResp, nextState, Functor.map_map]
    | consume =>
      simp only [hu]
      rw [liftM_liftBind, StateT.run_bind, refBackend_opBurn]
      simp only [hnotspent, ↓reduceIte, pure_bind]
      simp [runApp_refBackend, bind_map_left, Handler.Stateful.run_pure,
        ProtocolCodec.Lawful.decodeResp_encodeResp, nextState, hu, hverify, Functor.map_map]

private theorem honest_inv {P : Protocol.{0, 0, 0} S}
    (cfg : AuthConfig S Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) [B.Lawful]
    (seed : Nat → Seed) (now : Time)
    (httl : ∀ s d, cfg.ttl s = some d → ¬(now + d ≤ now))
    (s : S) (st : Option Tok × RefStore) (r : P.Req s) (b : P.Resp s r)
    (hinv : HonestInv P now B s st) :
    HonestInv P now B (P.next s r b) (nextState cfg B seed now s st r b) := by
  obtain ⟨tok, refSt⟩ := st
  rcases hinv with ⟨hspent, htok⟩
  have hmint : ∀ (refSt1 : RefStore), (∀ i ∈ refSt1.spent, i < refSt1.counter) →
      (∀ i ∈ refSt1.spent, i < refSt1.counter + 1) ∧
        ∃ c, B.verify (B.mint ⟨P.next s r b, refSt1.counter, (cfg.ttl (P.next s r b)).map (now + ·)⟩
          (seed refSt1.counter)) = .ok c ∧ c.state = P.next s r b ∧ c.expired now = false ∧
          c.id ∉ refSt1.spent ∧ c.id < refSt1.counter + 1 := by
    intro refSt1 hs1
    refine ⟨fun i hi ↦ Nat.lt_succ_of_lt (hs1 i hi),
      ⟨P.next s r b, refSt1.counter, (cfg.ttl (P.next s r b)).map (now + ·)⟩,
      Sealer.Lawful.verify_mint _ _, rfl, expired_minted_false httl _ _, ?_,
      Nat.lt_succ_self _⟩
    intro hmem
    exact Nat.lt_irrefl _ (hs1 _ hmem)
  cases tok with
  | none =>
    simp only at htok
    subst htok
    cases hu : P.usage P.init r with
    | borrow =>
      have hstay : P.next P.init r b = P.init := P.borrow_stays P.init r b hu
      simpa [HonestInv, nextState, hu, hstay] using hspent
    | spawn =>
      simpa [HonestInv, nextState, hu] using hmint refSt hspent
    | consume =>
      simpa [HonestInv, nextState, hu] using hmint refSt hspent
  | some tok =>
    obtain ⟨c, hverify, hstate, hexp, hnotspent, hlt⟩ := htok
    cases hu : P.usage s r with
    | borrow =>
      have hstay : P.next s r b = s := P.borrow_stays s r b hu
      simp only [HonestInv, nextState, hu, TokenUsage.mintsToken_borrow, Bool.false_eq_true,
        ↓reduceIte, hstay]
      exact ⟨hspent, c, hverify, hstate, hexp, hnotspent, hlt⟩
    | spawn =>
      simpa [HonestInv, nextState, hu] using hmint refSt hspent
    | consume =>
      have hs1 : ∀ i ∈ c.id :: refSt.spent, i < refSt.counter := by
        intro i hi
        cases hi with
        | head => exact hlt
        | tail _ hi => exact hspent i hi
      simpa [HonestInv, nextState, hu, hverify] using
        hmint { refSt with spent := c.id :: refSt.spent } hs1

/-- **Round-trip correctness.** Under a lawful codec, a lawful sealer, a constant clock `now`,
and a TTL policy that does not immediately expire newly minted tokens, running any client
session through `authAdapter` linked with `refBackend` produces the same result as running it
directly against `srv`. -/
theorem runRemote_compile
    {P : Protocol.{0, 0, 0} S}
    {m : Type → Type v} [Monad m] [LawfulMonad m]
    (srv : P.Server m) (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) [codec.Lawful]
    (B : Sealer (TokenClaims S Nat Time) Tok Seed TokErr) [B.Lawful]
    (seed : Nat → Seed) (now : Time)
    (httl : ∀ s d, cfg.ttl s = some d → ¬(now + d ≤ now))
    {X : S → Type} (client : ClientFamily P X P.init) :
    Prod.fst <$> ((FreeM.withExcept (ε := RemoteError TokErr DErr)
        (IPFunctor.IFreeM.toSigmaFreeM P.toIPFunctor client)).liftM
        ((authAdapter cfg codec).link (refBackend srv (ClockE.const now) B seed))).run
        (none, {}) =
      Except.ok <$> runSession srv client :=
  runSession_simulate
    ((authAdapter cfg codec).link (refBackend srv (ClockE.const now) B seed))
    srv
    (HonestInv P now B)
    (nextState cfg B seed now)
    (honest_step srv cfg codec B seed now)
    (honest_inv cfg B seed now httl)
    client
    ⟨(fun _ h ↦ nomatch h), rfl⟩

end Roundtrip

end PolyFunServer.Auth
