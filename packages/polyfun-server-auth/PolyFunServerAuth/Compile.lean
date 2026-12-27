module

public import PolyFunServerAuth.Wire
public import PolyFun.PFunctor.Handler.Charge

/-!
# Compiling a stateful session protocol into a stateless server

Given a session protocol `P : Protocol.{0, 0, 0} S`, a configuration `AuthConfig`, and a
`ProtocolCodec`, `compile` produces a `Middleware` implementing the stateless wire API
`StatelessF` over `ServerInner`: the Σ-erased application server enriched with optional
verified parent claims (`WithCtx`) plus the infrastructure effects `Infra` (clock, nullifier
store, token issue, token verify).

On a `.consume` transition with a presented token, the incoming token is decoded first
(`decodeReq` before burn) and then **burned before the application handler runs**. This
ensures at-most-once execution even under failures or adversarial interleavings.

## Main definitions

* `ServerInner`, `AuthConfig`, and operation constructors `opApp`, `opNow`, `opBurn`,
  `opIssue`, `opVerify`.
* `runApp`, `afterVerify`, `compile`.
* `appCallCharge`: charges `1` per application call and `0` per infrastructure call.

## Main statements

* `compile_atMostOneAppCall`: every request handled by `compile` invokes the application
  server at most once (`WithinCharge appCallCharge (fun _ ↦ 1)`).
-/

@[expose] public section

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core

/-- The inner API required by `compile`: the Σ-erased application protocol carrying the
caller's verified token claims (if any), alongside the infrastructure effects `Infra`. -/
abbrev ServerInner {S : Type} (P : Protocol.{0, 0, 0} S) (Id Time Tok TokErr : Type) :
    PFunctor.{0, 0} :=
  WithCtx (Option (TokenClaims S Id Time)) P.toIPFunctor.sigmaPFunctor +
    Infra S Id Time Tok TokErr

/-- Configuration for compiling a session protocol to a stateless server. -/
structure AuthConfig (S Time : Type) where
  /-- Optional token lifetime for a newly minted token at state `s`. -/
  ttl : S → Option Time := fun _ ↦ none

section Ops

variable {S Id Time Tok TokErr : Type} {P : Protocol.{0, 0, 0} S}

/-- Invoke the application server at state `s` with request `r` and verified parent claims
`ctx`. -/
abbrev opApp (ctx : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) :
    (ServerInner P Id Time Tok TokErr).A :=
  .inl (ctx, ⟨s, r⟩)

/-- Ask the clock effect for the current time. -/
abbrev opNow : (ServerInner P Id Time Tok TokErr).A :=
  .inr (.inl PUnit.unit)

/-- Atomically burn revocation identifier `id` (with optional expiry `exp`). -/
abbrev opBurn (id : Id) (exp : Option Time) : (ServerInner P Id Time Tok TokErr).A :=
  .inr (.inr (.inl (id, exp)))

/-- Mint a fresh token for protocol state `s` and optional expiry `exp`. -/
abbrev opIssue (s : S) (exp : Option Time) : (ServerInner P Id Time Tok TokErr).A :=
  .inr (.inr (.inr (.inl (s, exp))))

/-- Verify an incoming token and recover its claims. -/
abbrev opVerify (tok : Tok) : (ServerInner P Id Time Tok TokErr).A :=
  .inr (.inr (.inr (.inr tok)))

end Ops

section Compile

variable {S Id Time Tok Wire WireResp TokErr DErr : Type}
variable [Add Time] [LE Time] [DecidableRel (α := Time) (· ≤ ·)]
variable {P : Protocol.{0, 0, 0} S}

/-- Invoke the application handler at `(s, r)`, mint a successor token when the transition
policy requires it, and encode the response. -/
def runApp (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (now : Time) (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) :
    FreeM (ServerInner P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (Accepted Tok WireResp)) :=
  FreeM.liftBind (opApp claims s r) fun b ↦
    if (P.usage s r).mintsToken then
      let s' := P.next s r b
      let exp' := (cfg.ttl s').map (now + ·)
      FreeM.liftBind (opIssue s' exp') fun tok' ↦
        FreeM.pure (.ok ⟨codec.encodeResp s r b, some tok'⟩)
    else
      FreeM.pure (.ok ⟨codec.encodeResp s r b, none⟩)

/-- Decode the request body at state `s`, burn the token before calling the application
handler if the transition consumes its token, and run the application handler. -/
def afterVerify (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (now : Time) (claims : Option (TokenClaims S Id Time)) (s : S) (body : Wire) :
    FreeM (ServerInner P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (Accepted Tok WireResp)) :=
  match codec.decodeReq s body with
  | .error e => FreeM.pure (.error (.badRequest e))
  | .ok r =>
    match P.usage s r, claims with
    | .consume, some c =>
      FreeM.liftBind (opBurn c.id c.exp) fun (fresh : Bool) ↦
        if fresh then runApp cfg codec now (some c) s r
        else FreeM.pure (.error .replayed)
    | _, _ => runApp cfg codec now claims s r

/-- Compile a stateful session protocol into a stateless server middleware: read the clock,
verify any incoming token and check expiry, decode the request at the verified state, burn on
`.consume` before running the handler, invoke the application handler with parent claims as
context, mint a new token when `mintsToken` is `true`, and encode the response. -/
@[simps]
def compile (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    Middleware (StatelessF Tok Wire WireResp TokErr DErr) (ServerInner P Id Time Tok TokErr) where
  toFun env :=
    FreeM.liftBind opNow fun now ↦
      match env.token with
      | none => afterVerify cfg codec now none P.init env.body
      | some tok =>
        FreeM.liftBind (opVerify tok) fun
          | .error e => FreeM.pure (.error (.badToken e))
          | .ok c =>
            if c.expired now then FreeM.pure (.error .expired)
            else afterVerify cfg codec now (some c) c.state env.body

/-- Cost function counting application server calls (`1`) and ignoring infrastructure calls
(`0`). -/
def appCallCharge : (ServerInner P Id Time Tok TokErr).A → Nat
  | .inl _ => 1
  | .inr _ => 0

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem runApp_atMostOneAppCall (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) :
    (runApp (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec now claims s r).IsChargeBound
      appCallCharge 1 0 := by
  unfold runApp
  rw [FreeM.isChargeBound_liftBind_iff]
  refine ⟨by simp [appCallCharge], fun b ↦ ?_⟩
  split
  · rw [FreeM.isChargeBound_liftBind_iff]
    refine ⟨by simp [appCallCharge], fun _ ↦ ?_⟩
    rw [FreeM.isChargeBound_freeM_pure_iff]
    simp [appCallCharge]
  · rw [FreeM.isChargeBound_freeM_pure_iff]
    simp [appCallCharge]

omit [LE Time] [DecidableRel (α := Time) (· ≤ ·)] in
private theorem afterVerify_atMostOneAppCall (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (body : Wire) :
    ((afterVerify (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec now claims s body)
      |>.IsChargeBound appCallCharge 1 0) := by
  unfold afterVerify
  cases codec.decodeReq s body with
  | error e =>
    dsimp only
    rw [FreeM.isChargeBound_freeM_pure_iff]
    exact Nat.zero_le 1
  | ok r =>
    dsimp only
    cases husage : P.usage s r <;> cases claims with
    | none =>
      exact runApp_atMostOneAppCall cfg codec now none s r
    | some c =>
      first
      | exact runApp_atMostOneAppCall cfg codec now (some c) s r
      | (rw [FreeM.isChargeBound_liftBind_iff]
         refine ⟨by simp [appCallCharge], fun (fresh : Bool) ↦ ?_⟩
         simp only [appCallCharge, Nat.add_zero]
         cases fresh
         · simp only [Bool.false_eq_true, ↓reduceIte, FreeM.isChargeBound_freeM_pure_iff]
           exact Nat.zero_le 1
         · simp only [↓reduceIte]
           exact runApp_atMostOneAppCall cfg codec now (some c) s r)

/-- Every stateless request handled by `compile` invokes the underlying application handler
at most once. -/
theorem compile_atMostOneAppCall (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      appCallCharge (fun _ ↦ 1) := by
  intro env
  change (FreeM.liftBind opNow _).IsChargeBound appCallCharge 1 0
  rw [FreeM.isChargeBound_liftBind_iff]
  refine ⟨by simp [appCallCharge], fun now ↦ ?_⟩
  simp only [appCallCharge, Nat.add_zero]
  cases env.token with
  | none => exact afterVerify_atMostOneAppCall cfg codec now none P.init env.body
  | some tok =>
    rw [FreeM.isChargeBound_liftBind_iff]
    refine ⟨by simp [appCallCharge], fun res ↦ ?_⟩
    simp only [appCallCharge, Nat.add_zero]
    cases res with
    | error e =>
      rw [FreeM.isChargeBound_freeM_pure_iff]
      exact Nat.zero_le 1
    | ok c =>
      dsimp only
      split
      · rw [FreeM.isChargeBound_freeM_pure_iff]; exact Nat.zero_le 1
      · exact afterVerify_atMostOneAppCall cfg codec now (some c) c.state env.body

end Compile

end PolyFunServer.Auth
