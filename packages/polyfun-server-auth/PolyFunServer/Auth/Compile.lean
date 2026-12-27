module

public import PolyFunServer.Auth.Wire
public import PolyFun.PFunctor.Handler.Charge

/-!
# Compiling a stateful session protocol into a stateless server

Given a session protocol `P : Protocol.{0, uA, 0} S`, a configuration `AuthConfig`, and a
`ProtocolCodec`, `compile` produces a `Middleware` implementing the stateless wire API
`StatelessF` over `ServerInner`: the Σ-erased application server enriched with optional
verified parent claims (`WithCtx`) plus the infrastructure effects `Infra` (clock, nullifier
store, token issue, token verify).

On a `.consume` transition with a presented token, the incoming token is decoded first
(`decodeReq` before burn) and then **burned before the application handler runs**. This
ensures at-most-once execution even under failures or adversarial interleavings. On
non-consuming transitions (`.borrow` / `.spawn`) with a presented token, when
`AuthConfig.checkRevocationOnBorrow` is `true` (default), `opIsSpent` rejects tokens already
consumed earlier. Note: under concurrent execution, revocation checks linearize at `opIsSpent` /
`opBurn` rather than holding a lock across arbitrary `opApp` I/O.

## Main definitions

* `ServerInner`, `AuthConfig`, `AuthConfig.ofTtl`, and operation constructors `opApp`, `opNow`,
  `opBurn`, `opIsSpent`, `opIssue`, `opVerify`.
* `runApp`, `afterVerify`, `compile`.
* `appCallCharge`: charges `1` per application call and `0` per infrastructure call.

## Main statements

* `compile_atMostOneAppCall`: every request handled by `compile` invokes the application
  server at most once (`WithinCharge appCallCharge (fun _ ↦ 1)`).
-/

@[expose] public section

universe uA

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core

/-- The inner API required by `compile`: the Σ-erased application protocol carrying the
caller's verified token claims (if any), alongside the infrastructure effects `Infra`. -/
abbrev ServerInner {S : Type} (P : Protocol.{0, uA, 0} S) (Id Time Tok TokErr : Type) :
    PFunctor.{uA, 0} :=
  WithCtx (Option (TokenClaims S Id Time)) P.toIPFunctor.sigmaPFunctor +
    Infra S Id Time Tok TokErr

/-- Configuration for compiling a session protocol to a stateless server. -/
structure AuthConfig (S Time : Type) where
  /-- Computes the optional expiry timestamp for a token minted at `(now, s)`. -/
  expiry : Time → S → Option Time := fun _ _ ↦ none
  /-- Check read-only revocation (`NullifierOp.isSpent`) before running non-consuming
  (`.borrow` / `.spawn`) calls with a presented token, blocking reuse after a consuming
  transition. -/
  checkRevocationOnBorrow : Bool := true

/-- Construct an `AuthConfig` from a relative per-state lifetime `ttl`. -/
def AuthConfig.ofTtl {S Time : Type} [Add Time] (ttl : S → Option Time)
    (checkRevocationOnBorrow : Bool := true) : AuthConfig S Time where
  expiry now s := (ttl s).map (now + ·)
  checkRevocationOnBorrow := checkRevocationOnBorrow

@[simp] theorem AuthConfig.ofTtl_expiry {S Time : Type} [Add Time] (ttl : S → Option Time)
    (checkRevocationOnBorrow : Bool) (now : Time) (s : S) :
    (AuthConfig.ofTtl ttl checkRevocationOnBorrow).expiry now s = (ttl s).map (now + ·) := rfl

@[simp] theorem AuthConfig.ofTtl_checkRevocationOnBorrow {S Time : Type} [Add Time]
    (ttl : S → Option Time) (checkRevocationOnBorrow : Bool) :
    (AuthConfig.ofTtl ttl checkRevocationOnBorrow).checkRevocationOnBorrow =
      checkRevocationOnBorrow := rfl

section Ops

variable {S Id Time Tok TokErr : Type} {P : Protocol.{0, uA, 0} S}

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
  .inr (.inr (.inl (.burn id exp)))

/-- Read-only check whether revocation identifier `id` has already been spent. -/
abbrev opIsSpent (id : Id) : (ServerInner P Id Time Tok TokErr).A :=
  .inr (.inr (.inl (.isSpent id)))

/-- Mint a fresh token for protocol state `s` and optional expiry `exp`. -/
abbrev opIssue (s : S) (exp : Option Time) : (ServerInner P Id Time Tok TokErr).A :=
  .inr (.inr (.inr (.inl (s, exp))))

/-- Verify an incoming token and recover its claims. -/
abbrev opVerify (tok : Tok) : (ServerInner P Id Time Tok TokErr).A :=
  .inr (.inr (.inr (.inr tok)))

end Ops

section Compile

variable {S Id Time Tok Wire WireResp TokErr DErr : Type}
variable {P : Protocol.{0, uA, 0} S}

/-- Invoke the application handler at `(s, r)`, mint a successor token when the transition
policy requires it, and encode the response. -/
def runApp (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (now : Time) (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) :
    FreeM (ServerInner P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (Accepted Tok WireResp)) :=
  FreeM.liftBind (opApp claims s r) fun b ↦
    if (P.usage s r).mintsToken then
      let s' := P.next s r b
      FreeM.liftBind (opIssue s' (cfg.expiry now s')) fun tok' ↦
        FreeM.pure (.ok ⟨codec.encodeResp s r b, some tok'⟩)
    else
      FreeM.pure (.ok ⟨codec.encodeResp s r b, none⟩)

/-- Decode the request body at state `s`, burn the token before calling the application
handler if the transition consumes its token (or check `opIsSpent` on non-consuming calls when
`cfg.checkRevocationOnBorrow` is enabled), and run the application handler. -/
def afterVerify (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (now : Time) (claims : Option (TokenClaims S Id Time)) (s : S) (body : Wire) :
    FreeM (ServerInner P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (Accepted Tok WireResp)) :=
  match codec.decodeReq s body with
  | .error e => FreeM.pure (.error (.badRequest e))
  | .ok r =>
    match (P.usage s r).consumesToken, claims with
    | true, some c =>
      FreeM.liftBind (opBurn c.id c.exp) fun (fresh : Bool) ↦
        if fresh then runApp cfg codec now (some c) s r
        else FreeM.pure (.error .replayed)
    | false, some c =>
      if cfg.checkRevocationOnBorrow then
        FreeM.liftBind (opIsSpent c.id) fun (spent : Bool) ↦
          if spent then FreeM.pure (.error .replayed)
          else runApp cfg codec now (some c) s r
      else
        runApp cfg codec now (some c) s r
    | _, none => runApp cfg codec now none s r

/-- Compile a stateful session protocol into a stateless server middleware: read the clock,
verify any incoming token and check expiry, decode the request at the verified state, burn on
`.consume` (or check `opIsSpent` on non-consuming calls when `cfg.checkRevocationOnBorrow` is
`true`) before running the handler, invoke the application handler with parent claims as
context, mint a new token when `mintsToken` is `true`, and encode the response. -/
@[simps]
def compile [LE Time] [DecidableLE Time] (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) :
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

private theorem runApp_atMostOneAppCall (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) :
    (runApp (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec now claims s r).IsChargeBound
      appCallCharge 1 0 := by
  unfold runApp
  rw [FreeM.isChargeBound_liftBind_iff]
  refine ⟨by simp [appCallCharge], fun b ↦ ?_⟩
  split <;> simp [appCallCharge]

private theorem afterVerify_atMostOneAppCall (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) (now : Time)
    (claims : Option (TokenClaims S Id Time)) (s : S) (body : Wire) :
    (afterVerify (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec now claims s body)
      |>.IsChargeBound appCallCharge 1 0 := by
  unfold afterVerify
  cases codec.decodeReq s body with
  | error _ => simp
  | ok r =>
    dsimp only
    cases (P.usage s r).consumesToken with
    | false =>
      cases claims with
      | none => exact runApp_atMostOneAppCall cfg codec now none s r
      | some c =>
        cases cfg.checkRevocationOnBorrow with
        | false => exact runApp_atMostOneAppCall cfg codec now (some c) s r
        | true =>
          simp only [↓reduceIte]
          rw [FreeM.isChargeBound_liftBind_iff]
          refine ⟨by simp [appCallCharge], fun (spent : Bool) ↦ ?_⟩
          cases spent
          · simpa [appCallCharge] using runApp_atMostOneAppCall cfg codec now (some c) s r
          · simp [appCallCharge]
    | true =>
      cases claims with
      | none => exact runApp_atMostOneAppCall cfg codec now none s r
      | some c =>
        rw [FreeM.isChargeBound_liftBind_iff]
        refine ⟨by simp [appCallCharge], fun (fresh : Bool) ↦ ?_⟩
        cases fresh
        · simp [appCallCharge]
        · simpa [appCallCharge] using runApp_atMostOneAppCall cfg codec now (some c) s r

/-- Every stateless request handled by `compile` invokes the underlying application handler
at most once. -/
theorem compile_atMostOneAppCall [LE Time] [DecidableLE Time] (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      appCallCharge (fun _ ↦ 1) := by
  intro env
  simp only [compile_apply, FreeM.isChargeBound_liftBind_iff, appCallCharge, Nat.add_zero]
  refine ⟨Nat.zero_le _, fun now ↦ ?_⟩
  cases env.token with
  | none => exact afterVerify_atMostOneAppCall cfg codec now none P.init env.body
  | some tok =>
    simp only [FreeM.isChargeBound_liftBind_iff, appCallCharge, Nat.add_zero]
    refine ⟨Nat.zero_le _, fun
      | .error _ => by simp
      | .ok c => by
          dsimp only
          split
          · simp
          · exact afterVerify_atMostOneAppCall cfg codec now (some c) c.state env.body⟩

end Compile

/-! ## Record-shaped infrastructure bundle (`AuthInfra`) -/

/-- Named record packaging the four infrastructure effect handlers required by `compile`
(`ClockE`, `NullifierE`, `IssueE`, `VerifyE`), eliminating fragile nested `Handler.sum`
assembly when wiring production or test backends. -/
structure AuthInfra (m : Type → Type) (S Id Time Tok TokErr : Type) where
  /-- Current-time effect handler. -/
  clock : Handler m (ClockE Time)
  /-- Revocation-ID store handler (`burn` and read-only `isSpent`). -/
  nullifier : Handler m (NullifierE Id Time)
  /-- Token minting handler. -/
  issue : Handler m (IssueE S Time Tok)
  /-- Token verification handler. -/
  verify : Handler m (VerifyE S Id Time Tok TokErr)

namespace AuthInfra

variable {m : Type → Type} {n : Type → Type} {S Id Time Tok TokErr : Type}

/-- Assemble `AuthInfra` into a single `Handler m (Infra S Id Time Tok TokErr)`. -/
def toHandler (infra : AuthInfra m S Id Time Tok TokErr) :
    Handler m (Infra S Id Time Tok TokErr) :=
  Handler.sum infra.clock (Handler.sum infra.nullifier (Handler.sum infra.issue infra.verify))

/-- Pair `AuthInfra` with a context-aware application handler to produce a `ServerInner`
backend ready for `Auth.compile`. -/
def withApp {P : Protocol.{0, uA, 0} S} (infra : AuthInfra m S Id Time Tok TokErr)
    (app : Handler m (WithCtx (Option (TokenClaims S Id Time)) P.toIPFunctor.sigmaPFunctor)) :
    Handler m (ServerInner P Id Time Tok TokErr) :=
  Handler.sum app infra.toHandler

/-- Pair `AuthInfra` with a context-ignoring `Protocol.Server` to produce a `ServerInner`
backend ready for `Auth.compile`. -/
def withServer [Functor m] {P : Protocol.{0, uA, 0} S} (infra : AuthInfra m S Id Time Tok TokErr)
    (srv : P.Server m) : Handler m (ServerInner P Id Time Tok TokErr) :=
  infra.withApp (WithCtx.ignoring (Option (TokenClaims S Id Time)) srv)

/-- Transport every handler in `AuthInfra` across a natural transformation
`f : ∀ {α}, m α → n α`. -/
def mapTarget (f : ∀ {α}, m α → n α) (infra : AuthInfra m S Id Time Tok TokErr) :
    AuthInfra n S Id Time Tok TokErr where
  clock := infra.clock.mapTarget @f
  nullifier := infra.nullifier.mapTarget @f
  issue := infra.issue.mapTarget @f
  verify := infra.verify.mapTarget @f

end AuthInfra

end PolyFunServer.Auth

