module

public import PolyFunServer.Auth.Wire
public import PolyFun.PFunctor.Handler.Charge

/-!
# Compiling a stateful session protocol into a stateless server

Given a session protocol `P : Protocol.{0, uA, 0} S`, a configuration `AuthConfig`, and a
`ProtocolCodec`, `compile` produces a `Middleware` implementing the stateless wire API
`StatelessF` over `ServerInner`: the Σ-erased application server enriched with optional
verified parent claims (`WithCtx`) plus the infrastructure effects `Infra`.

On a `.consume` transition with a presented token, the incoming request is decoded first and
then the token is **burned before the application handler runs**, guaranteeing at-most-once
execution even under failures or adversarial interleavings. On non-consuming transitions
(`.borrow` / `.spawn`) with a presented token, when `AuthConfig.checkRevocationOnBorrow` is
`true` (default), `opCheck` rejects tokens already consumed earlier.

For protocols satisfying `P.AllBorrow`, `compileVerifier` narrows `ServerInner` to the
read-only `VerifierServerInner` (eliminating `IssueE` and `NullifierOp.burn` statically via
`narrowZeroCharge`).
-/

@[expose] public section

universe uA uA₂ uB uC

namespace PolyFunServer.Auth

universe v

open PFunctor PolyFunServer.Core

/-- Predicate stating that every request in `P` uses `.borrow` (neither consuming nor minting
tokens). -/
abbrev _root_.PolyFunServer.Core.Protocol.AllBorrow {S : Type}
    (P : Protocol.{0, uA, 0} S) : Prop :=
  ∀ s r, P.usage s r = .borrow

/-- The inner API required by `compile`: the Σ-erased application protocol carrying the
caller's verified token claims (if any), alongside the infrastructure effects `Infra`. -/
abbrev ServerInner {S : Type} (P : Protocol.{0, uA, 0} S) (Id Time Tok TokErr : Type) :
    PFunctor.{uA, 0} :=
  WithCtx (Option (TokenClaims S Id Time)) P.toIPFunctor.sigmaPFunctor +
    Infra S Id Time Tok TokErr

/-- The read-only inner API required by `compileVerifier`: the Σ-erased application protocol
with optional verified claims alongside `VerifierInfra` (no `IssueE`, no `NullifierOp.burn`). -/
abbrev VerifierServerInner {S : Type} (P : Protocol.{0, uA, 0} S) (Id Time Tok TokErr : Type) :
    PFunctor.{uA, 0} :=
  WithCtx (Option (TokenClaims S Id Time)) P.toIPFunctor.sigmaPFunctor +
    VerifierInfra S Id Time Tok TokErr

namespace AuthInfra

variable {m : Type → Type v} {S Id Time Tok TokErr : Type} {P : Protocol.{0, uA, 0} S}

/-- Pair `AuthInfra` with a context-aware application handler to produce a `ServerInner`
backend ready for `Auth.compile`. -/
def withApp (infra : AuthInfra m S Id Time Tok TokErr)
    (app : Handler m (WithCtx (Option (TokenClaims S Id Time)) P.toIPFunctor.sigmaPFunctor)) :
    Handler m (ServerInner P Id Time Tok TokErr) :=
  Handler.sum app infra.toHandler

/-- Pair `AuthInfra` with a context-ignoring `Protocol.Server` to produce a `ServerInner`
backend ready for `Auth.compile`. -/
def withServer (infra : AuthInfra m S Id Time Tok TokErr) (srv : P.Server m) :
    Handler m (ServerInner P Id Time Tok TokErr) :=
  infra.withApp (WithCtx.ignoring (Option (TokenClaims S Id Time)) srv)

end AuthInfra

namespace VerifierAuthInfra

variable {m : Type → Type v} {S Id Time Tok TokErr : Type} {P : Protocol.{0, uA, 0} S}

/-- Pair `VerifierAuthInfra` with a context-aware application handler to produce a
`VerifierServerInner` backend ready for `Auth.compileVerifier`. -/
def withApp (infra : VerifierAuthInfra m S Id Time Tok TokErr)
    (app : Handler m (WithCtx (Option (TokenClaims S Id Time)) P.toIPFunctor.sigmaPFunctor)) :
    Handler m (VerifierServerInner P Id Time Tok TokErr) :=
  Handler.sum app infra.toHandler

/-- Pair `VerifierAuthInfra` with a context-ignoring `Protocol.Server` to produce a
`VerifierServerInner` backend ready for `Auth.compileVerifier`. -/
def withServer (infra : VerifierAuthInfra m S Id Time Tok TokErr) (srv : P.Server m) :
    Handler m (VerifierServerInner P Id Time Tok TokErr) :=
  infra.withApp (WithCtx.ignoring (Option (TokenClaims S Id Time)) srv)

end VerifierAuthInfra

/-- Configuration for compiling a session protocol to a stateless server. -/
structure AuthConfig (S Time : Type) where
  /-- Computes the optional expiry timestamp for a token minted at `(now, s)`. -/
  expiry : Time → S → Option Time := fun _ _ ↦ none
  /-- Check read-only revocation (`NullifierOp.check`) before running non-consuming
  (`.borrow` / `.spawn`) calls with a presented token. -/
  checkRevocationOnBorrow : Bool := true

/-- Construct an `AuthConfig` from a relative per-state lifetime `ttl`. -/
def AuthConfig.ofTtl {S Time : Type} [Add Time] (ttl : S → Option Time)
    (checkRevocationOnBorrow : Bool := true) : AuthConfig S Time where
  expiry now s := (ttl s).map (now + ·)
  checkRevocationOnBorrow := checkRevocationOnBorrow

/-- Unfolding lemma for `AuthConfig.ofTtl`'s `expiry` field. -/
@[simp] theorem AuthConfig.ofTtl_expiry {S Time : Type} [Add Time] (ttl : S → Option Time)
    (checkRevocationOnBorrow : Bool) (now : Time) (s : S) :
    (AuthConfig.ofTtl ttl checkRevocationOnBorrow).expiry now s = (ttl s).map (now + ·) := rfl

/-- Unfolding lemma for `AuthConfig.ofTtl`'s `checkRevocationOnBorrow` field. -/
@[simp] theorem AuthConfig.ofTtl_checkRevocationOnBorrow {S Time : Type} [Add Time]
    (ttl : S → Option Time) (checkRevocationOnBorrow : Bool) :
    (AuthConfig.ofTtl ttl checkRevocationOnBorrow).checkRevocationOnBorrow =
      checkRevocationOnBorrow := rfl

section Ops

variable {S Id Time Tok TokErr : Type} {P : Protocol.{0, uA, 0} S}

/-- Invoke the application server at state `s` with request `r` and verified claims `ctx`. -/
abbrev opApp (ctx : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) :
    (ServerInner P Id Time Tok TokErr).A :=
  .inl (ctx, ⟨s, r⟩)

/-- Ask the clock effect for the current time. -/
abbrev opNow : (ServerInner P Id Time Tok TokErr).A :=
  .inr (.inl PUnit.unit)

/-- Invoke a nullifier store operation (`burn` or read-only `check`). -/
abbrev opNullifier (op : NullifierOp Id Time) : (ServerInner P Id Time Tok TokErr).A :=
  .inr (.inr (.inl op))

/-- Atomically burn revocation identifier `id` (with optional expiry `exp`). -/
abbrev opBurn (id : Id) (exp : Option Time) : (ServerInner P Id Time Tok TokErr).A :=
  opNullifier (.burn id exp)

/-- Read-only check whether revocation identifier `id` is `.fresh` or `.spent`. -/
abbrev opCheck (id : Id) : (ServerInner P Id Time Tok TokErr).A :=
  opNullifier (.check id)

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

/-- Select the nullifier operation required before executing `(s, r)` with `claims`. -/
def nullifierOp? (cfg : AuthConfig S Time) (claims : Option (TokenClaims S Id Time))
    (s : S) (r : P.Req s) : Option (NullifierOp Id Time) :=
  match (P.usage s r).consumesToken, claims with
  | true, some c => some (.burn c.id c.exp)
  | false, some c => if cfg.checkRevocationOnBorrow then some (.check c.id) else none
  | _, none => none

/-- Execute the nullifier operation selected by `nullifierOp?`, returning `.error .replayed` on
`.spent` and continuing with `k` on `.fresh` (or when no check applies). -/
def checkNullifier (cfg : AuthConfig S Time) (claims : Option (TokenClaims S Id Time))
    (s : S) (r : P.Req s)
    (k : FreeM (ServerInner P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (Accepted Tok WireResp))) :
    FreeM (ServerInner P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (Accepted Tok WireResp)) :=
  match nullifierOp? cfg claims s r with
  | none => k
  | some op =>
    FreeM.liftBind (opNullifier op) fun
      | .fresh => k
      | .spent => FreeM.pure (.error .replayed)

/-- Invoke the application handler at `(s, r)`, mint a successor token when `mintsToken` is
`true`, and encode the response. -/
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

/-- Decode the request body at state `s`, enforce `checkNullifier`, and invoke `runApp`. -/
def afterVerify (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (now : Time) (claims : Option (TokenClaims S Id Time)) (s : S) (body : Wire) :
    FreeM (ServerInner P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (Accepted Tok WireResp)) :=
  match codec.decodeReq s body with
  | .error e => FreeM.pure (.error (.badRequest e))
  | .ok r => checkNullifier cfg claims s r (runApp cfg codec now claims s r)

/-- Compile a stateful session protocol into a stateless server middleware over `ServerInner`. -/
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

/-! ## Charge functions and safety bounds -/

/-- Cost function counting application calls (`1`) and ignoring infrastructure calls (`0`). -/
def appCallCharge : (ServerInner P Id Time Tok TokErr).A → Nat
  | .inl _ => 1
  | .inr _ => 0

/-- Cost function counting `IssueE` calls (`1`) and ignoring all other calls (`0`). -/
def issueCallCharge : (ServerInner P Id Time Tok TokErr).A → Nat
  | .inr (.inr (.inr (.inl _))) => 1
  | _ => 0

/-- Cost function counting `NullifierOp.burn` calls (`1`) and ignoring all other calls (`0`). -/
def burnCallCharge : (ServerInner P Id Time Tok TokErr).A → Nat
  | .inr (.inr (.inl (.burn _ _))) => 1
  | _ => 0

/-- Cost function charging `1` on operations forbidden to verifier-only servers (`IssueE` and
`NullifierOp.burn`) and `0` on all read-only operations. -/
def verifierForbiddenCharge : (ServerInner P Id Time Tok TokErr).A → Nat
  | .inr (.inr (.inl (.burn _ _))) => 1
  | .inr (.inr (.inr (.inl _))) => 1
  | _ => 0

/-- Cost function counting application calls (`1`) on `VerifierServerInner`. -/
def verifierAppCallCharge : (VerifierServerInner P Id Time Tok TokErr).A → Nat
  | .inl _ => 1
  | .inr _ => 0

private theorem checkNullifier_isChargeBound
    (charge : (ServerInner P Id Time Tok TokErr).A → Nat) (bound : Nat)
    (cfg : AuthConfig S Time) (claims : Option (TokenClaims S Id Time))
    (s : S) (r : P.Req s)
    (k : FreeM (ServerInner P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (Accepted Tok WireResp)))
    (hop : ∀ op, nullifierOp? cfg claims s r = some op → charge (opNullifier op) = 0)
    (hk : k.IsChargeBound charge bound 0) :
    (checkNullifier cfg claims s r k).IsChargeBound charge bound 0 := by
  unfold checkNullifier
  cases h : nullifierOp? cfg claims s r with
  | none => exact hk
  | some op =>
    rw [FreeM.isChargeBound_liftBind_iff]
    refine ⟨by simp [hop op h], fun
      | .fresh => by simpa [hop op h] using hk
      | .spent => by simp [hop op h]⟩

/-- Every stateless request handled by `compile` invokes the application handler at most once. -/
theorem compile_atMostOneAppCall [LE Time] [DecidableLE Time] (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      appCallCharge (fun _ ↦ 1) := by
  intro env
  have hApp : ∀ now claims s r,
      (runApp (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec now claims s r).IsChargeBound
        appCallCharge 1 0 := fun now claims s r ↦ by
    unfold runApp; rw [FreeM.isChargeBound_liftBind_iff]
    exact ⟨by simp [appCallCharge], fun _ ↦ by split <;> simp [appCallCharge]⟩
  have hAfter : ∀ now claims s body,
      (afterVerify (Id := Id) (Tok := Tok) (TokErr := TokErr)
        cfg codec now claims s body).IsChargeBound appCallCharge 1 0 := fun now claims s body ↦ by
    unfold afterVerify
    cases codec.decodeReq s body with
    | error _ => simp
    | ok r =>
      exact checkNullifier_isChargeBound appCallCharge 1 cfg claims s r _
        (fun _ _ ↦ rfl) (hApp now claims s r)
  simp only [compile_apply, FreeM.isChargeBound_liftBind_iff, appCallCharge, Nat.add_zero]
  refine ⟨Nat.zero_le _, fun now ↦ ?_⟩
  cases env.token with
  | none => exact hAfter now none P.init env.body
  | some tok =>
    simp only [FreeM.isChargeBound_liftBind_iff, appCallCharge, Nat.add_zero]
    exact ⟨Nat.zero_le _, fun
      | .error _ => by simp
      | .ok c => by
          dsimp only; split
          · simp
          · exact hAfter now (some c) c.state env.body⟩

/-- On any `AllBorrow` protocol, `compile` invokes zero operations whose charge vanishes on
`opApp`, `opNow`, `opCheck`, and `opVerify`. -/
theorem compile_charge_zero_of_allBorrow
    (charge : (ServerInner P Id Time Tok TokErr).A → Nat) (hall : P.AllBorrow)
    (hApp : ∀ ctx s r, charge (opApp ctx s r) = 0)
    (hNow : charge (opNow (P := P)) = 0)
    (hCheck : ∀ id, charge (opCheck (P := P) id) = 0)
    (hVerify : ∀ tok, charge (opVerify (P := P) tok) = 0)
    [LE Time] [DecidableLE Time] (cfg : AuthConfig S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      charge (fun _ ↦ 0) := by
  intro env
  have hAfter : ∀ now claims s body,
      (afterVerify (Id := Id) (Tok := Tok) (TokErr := TokErr)
        cfg codec now claims s body).IsChargeBound charge 0 0 := fun now claims s body ↦ by
    unfold afterVerify
    cases codec.decodeReq s body with
    | error _ => simp
    | ok r =>
      refine checkNullifier_isChargeBound charge 0 cfg claims s r _ (fun op hop ↦ ?_) ?_
      · simp only [nullifierOp?, hall s r, TokenUsage.consumesToken_borrow] at hop
        cases claims with
        | none => cases hop
        | some c =>
          by_cases hcb : cfg.checkRevocationOnBorrow = true
          · simp only [hcb, ↓reduceIte, Option.some.injEq] at hop
            cases hop; exact hCheck _
          · simp only [hcb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hop
      · unfold runApp; rw [FreeM.isChargeBound_liftBind_iff]
        exact ⟨by simp [hApp], fun _ ↦ by
          simp [hApp, hall s r, TokenUsage.mintsToken_borrow]⟩
  simp only [compile_apply, FreeM.isChargeBound_liftBind_iff, hNow, Nat.add_zero]
  refine ⟨Nat.le_refl _, fun now ↦ ?_⟩
  cases env.token with
  | none => exact hAfter now none P.init env.body
  | some tok =>
    simp only [FreeM.isChargeBound_liftBind_iff, hVerify, Nat.add_zero]
    exact ⟨Nat.le_refl _, fun
      | .error _ => by simp
      | .ok c => by
          dsimp only; split
          · simp
          · exact hAfter now (some c) c.state env.body⟩

/-- On an `AllBorrow` protocol, `compile` never invokes `opIssue`. -/
theorem compile_noIssue_of_allBorrow (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      issueCallCharge (fun _ ↦ 0) :=
  compile_charge_zero_of_allBorrow issueCallCharge hall
    (fun _ _ _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) cfg codec

/-- On an `AllBorrow` protocol, `compile` never invokes `opBurn`. -/
theorem compile_noBurn_of_allBorrow (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      burnCallCharge (fun _ ↦ 0) :=
  compile_charge_zero_of_allBorrow burnCallCharge hall
    (fun _ _ _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) cfg codec

/-- On an `AllBorrow` protocol, `compile` invokes neither `opIssue` nor `opBurn`. -/
theorem compile_noIssueOrBurn_of_allBorrow (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      verifierForbiddenCharge (fun _ ↦ 0) :=
  compile_charge_zero_of_allBorrow verifierForbiddenCharge hall
    (fun _ _ _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) cfg codec

/-! ## Zero-charge effect narrowing and `compileVerifier` -/

/-- Narrow a free program over `P` whose every operation has zero `charge` into `FreeM Q α`,
translating only operations satisfying `charge a = 0`. -/
def narrowZeroCharge {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB}} {α : Type uC}
    (charge : P.A → Nat) (toQ : (a : P.A) → charge a = 0 → Q.A)
    (mapB : ∀ (a : P.A) (h : charge a = 0), Q.B (toQ a h) → P.B a) :
    (x : FreeM P α) → x.IsChargeBound charge 0 0 → FreeM Q α
  | .pure a, _ => .pure a
  | .liftBind a k, hx =>
    let hx' := (FreeM.isChargeBound_liftBind_iff a k).mp hx
    have hz : charge a = 0 := Nat.eq_zero_of_le_zero (by simpa using hx'.1)
    FreeM.liftBind (toQ a hz) fun b ↦
      narrowZeroCharge charge toQ mapB (k (mapB a hz b)) (by simpa [hz] using hx'.2 _)

/-- Evaluating a narrowed free program through `hQ` equals evaluating the original through `hP`
whenever `hP` factors through `toQ`/`mapB` on zero-charge operations. -/
theorem liftM_narrowZeroCharge {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB}}
    {m : Type uB → Type v} [Monad m] [LawfulMonad m] {α : Type uB}
    (charge : P.A → Nat) (toQ : (a : P.A) → charge a = 0 → Q.A)
    (mapB : ∀ (a : P.A) (h : charge a = 0), Q.B (toQ a h) → P.B a)
    (hP : Handler m P) (hQ : Handler m Q)
    (hcompat : ∀ a (h : charge a = 0), hP a = mapB a h <$> hQ (toQ a h)) :
    ∀ (x : FreeM P α) (hx : x.IsChargeBound charge 0 0),
      (narrowZeroCharge charge toQ mapB x hx).liftM hQ = x.liftM hP
  | .pure _, _ => rfl
  | .liftBind a k, hx => by
    let hx' := (FreeM.isChargeBound_liftBind_iff a k).mp hx
    have hz : charge a = 0 := Nat.eq_zero_of_le_zero (by simpa using hx'.1)
    simp only [narrowZeroCharge, freeM_liftM_liftBind, hcompat a hz, bind_map_left]
    congr 1; funext b
    exact liftM_narrowZeroCharge charge toQ mapB hP hQ hcompat (k (mapB a hz b))
      (by simpa [hz] using hx'.2 _)

/-- `narrowZeroCharge` preserves any charge bound whose target cost never exceeds the source. -/
theorem isChargeBound_narrowZeroCharge {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB}}
    {α : Type uC} (charge : P.A → Nat) (toQ : (a : P.A) → charge a = 0 → Q.A)
    (mapB : ∀ (a : P.A) (h : charge a = 0), Q.B (toQ a h) → P.B a)
    (dP : P.A → Nat) (dQ : Q.A → Nat) (hd : ∀ a h, dQ (toQ a h) ≤ dP a) :
    ∀ (x : FreeM P α) (hx : x.IsChargeBound charge 0 0) (B s : Nat),
      x.IsChargeBound dP B s → (narrowZeroCharge charge toQ mapB x hx).IsChargeBound dQ B s
  | .pure _, _, _, _, hB => hB
  | .liftBind a k, hx, B, s, hB => by
    let hx' := (FreeM.isChargeBound_liftBind_iff a k).mp hx
    have hz : charge a = 0 := Nat.eq_zero_of_le_zero (by simpa using hx'.1)
    rw [narrowZeroCharge, FreeM.isChargeBound_liftBind_iff]
    rw [FreeM.isChargeBound_liftBind_iff] at hB
    have hle : s + dQ (toQ a hz) ≤ s + dP a := Nat.add_le_add_left (hd a hz) s
    refine ⟨Nat.le_trans hle hB.1, fun b ↦ ?_⟩
    have hnext := isChargeBound_narrowZeroCharge charge toQ mapB dP dQ hd
      (k (mapB a hz b)) (by simpa [hz] using hx'.2 _) B (s + dP a) (hB.2 _)
    exact FreeM.IsChargeBound.mono_spent hnext hle

/-- Project a non-forbidden `ServerInner` operation into `VerifierServerInner`. -/
def toVerifierOp : (a : (ServerInner P Id Time Tok TokErr).A) →
    verifierForbiddenCharge a = 0 → (VerifierServerInner P Id Time Tok TokErr).A
  | .inl x, _ => .inl x
  | .inr (.inl u), _ => .inr (.inl u)
  | .inr (.inr (.inl (.check id))), _ => .inr (.inr (.inl id))
  | .inr (.inr (.inl (.burn _ _))), h => nomatch h
  | .inr (.inr (.inr (.inl _))), h => nomatch h
  | .inr (.inr (.inr (.inr tok))), _ => .inr (.inr (.inr tok))

/-- Response transport matching `toVerifierOp` (identity on all four surviving branches). -/
def toVerifierResp : ∀ (a : (ServerInner P Id Time Tok TokErr).A)
    (h : verifierForbiddenCharge a = 0),
    (VerifierServerInner P Id Time Tok TokErr).B (toVerifierOp a h) →
      (ServerInner P Id Time Tok TokErr).B a
  | .inl _, _, b => b
  | .inr (.inl _), _, b => b
  | .inr (.inr (.inl (.check _))), _, b => b
  | .inr (.inr (.inl (.burn _ _))), h, _ => nomatch h
  | .inr (.inr (.inr (.inl _))), h, _ => nomatch h
  | .inr (.inr (.inr (.inr _))), _, b => b

/-- Compile an `AllBorrow` session protocol directly onto read-only `VerifierServerInner`,
eliminating both `IssueE` and `NullifierOp.burn` statically from the effect signature. -/
@[simps]
def compileVerifier (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    Middleware (StatelessF Tok Wire WireResp TokErr DErr)
      (VerifierServerInner P Id Time Tok TokErr) where
  toFun env :=
    narrowZeroCharge verifierForbiddenCharge toVerifierOp toVerifierResp
      (compile cfg codec env)
      (compile_noIssueOrBurn_of_allBorrow hall cfg codec env)

/-- Every request handled by `compileVerifier` invokes the application handler at most once. -/
theorem compileVerifier_atMostOneAppCall (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    (compileVerifier (Id := Id) (Tok := Tok) (TokErr := TokErr) hall cfg codec).WithinCharge
      verifierAppCallCharge (fun _ ↦ 1) := by
  intro env
  have hd : ∀ a h,
      verifierAppCallCharge (toVerifierOp (P := P) (Id := Id) (Time := Time)
        (Tok := Tok) (TokErr := TokErr) a h) ≤ appCallCharge a := by
    intro a h
    cases a with
    | inl _ => exact Nat.le_refl 1
    | inr x =>
      rcases x with _ | x
      · exact Nat.le_refl 0
      · rcases x with op | x
        · cases op with
          | check _ => exact Nat.le_refl 0
          | burn _ _ => nomatch h
        · rcases x with _ | _
          · nomatch h
          · exact Nat.le_refl 0
  exact isChargeBound_narrowZeroCharge verifierForbiddenCharge toVerifierOp toVerifierResp
    appCallCharge verifierAppCallCharge hd (compile cfg codec env)
    (compile_noIssueOrBurn_of_allBorrow hall cfg codec env) 1 0
    (compile_atMostOneAppCall cfg codec env)

/-- Behavioral equivalence: on any `AllBorrow` protocol, `compileVerifier` over `vInfra` matches
`compile` over any `fullInfra` agreeing on `clock`, `.check`, and `verify` (regardless of
`fullInfra.issue` or `fullInfra.nullifier (.burn _ _)`). -/
theorem compileVerifier_apply_eq {m : Type → Type v} [Monad m] [LawfulMonad m]
    (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : AuthConfig S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (app : Handler m (WithCtx (Option (TokenClaims S Id Time)) P.toIPFunctor.sigmaPFunctor))
    (vInfra : VerifierAuthInfra m S Id Time Tok TokErr)
    (fullInfra : AuthInfra m S Id Time Tok TokErr)
    (hClock : fullInfra.clock PUnit.unit = vInfra.clock PUnit.unit)
    (hCheck : ∀ id, fullInfra.nullifier (.check id) = vInfra.checkNullifier id)
    (hVerify : ∀ tok, fullInfra.verify tok = vInfra.verify tok)
    (env : Envelope Tok Wire) :
    (compileVerifier hall cfg codec).apply (vInfra.withApp app) env =
      (compile cfg codec).apply (fullInfra.withApp app) env := by
  refine liftM_narrowZeroCharge verifierForbiddenCharge toVerifierOp toVerifierResp
    (fullInfra.withApp app) (vInfra.withApp app) ?_ (compile cfg codec env)
    (compile_noIssueOrBurn_of_allBorrow hall cfg codec env)
  intro a h
  cases a with
  | inl x =>
    dsimp only [AuthInfra.withApp, VerifierAuthInfra.withApp, Handler.sum,
      ServerInner, VerifierServerInner, toVerifierOp, toVerifierResp]
    exact (id_map _).symm
  | inr x =>
    rcases x with u | x
    · dsimp only [AuthInfra.withApp, VerifierAuthInfra.withApp, AuthInfra.toHandler,
        VerifierAuthInfra.toHandler, Handler.sum, ServerInner, VerifierServerInner,
        toVerifierOp, toVerifierResp]
      rw [hClock]; exact (id_map _).symm
    · rcases x with op | x
      · cases op with
        | check id_ =>
          dsimp only [AuthInfra.withApp, VerifierAuthInfra.withApp, AuthInfra.toHandler,
            VerifierAuthInfra.toHandler, Handler.sum, ServerInner, VerifierServerInner,
            toVerifierOp, toVerifierResp]
          rw [hCheck id_]; exact (id_map _).symm
        | burn _ _ => nomatch h
      · rcases x with _ | tok
        · nomatch h
        · dsimp only [AuthInfra.withApp, VerifierAuthInfra.withApp, AuthInfra.toHandler,
            VerifierAuthInfra.toHandler, Handler.sum, ServerInner, VerifierServerInner,
            toVerifierOp, toVerifierResp]
          rw [hVerify tok]; exact (id_map _).symm

end Compile

end PolyFunServer.Auth
