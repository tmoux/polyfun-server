module

public import PolyFunServer.Auth.Wire
public import PolyFun.PFunctor.Handler.Charge

/-!
# Compiling a stateful session protocol into a stateless server

Given a session protocol `P : Protocol.{0, uA, 0} S`, a `TokenPolicy`, and a `ProtocolCodec`,
`compile` produces a `Middleware` implementing the stateless wire API `AuthWire` over
`AuthServerE`: the Σ-erased application server enriched with optional verified parent claims
(`PFunctor.withContext`) plus the infrastructure effects `AuthInfraE`.

On a `.consume` transition with a presented token, the incoming request is decoded first and
then the token is **burned before the application handler runs**, guaranteeing at-most-once
execution even under failures or adversarial interleavings. On non-consuming transitions
(`.borrow` / `.spawn`) with a presented token, when `TokenPolicy.checkRevocationOnBorrow` is
`true` (default), `AuthServerE.opCheck` rejects tokens already consumed earlier.

For protocols satisfying `P.AllBorrow`, `compileVerifier` narrows `AuthServerE` to the
read-only `VerifierServerE` (eliminating `IssueE` and `NullifierOp.burn` statically via
`narrowZeroCharge`).
-/

@[expose] public section

universe uA uA₂ uB uC

namespace PolyFunServer.Auth

universe v

open PFunctor PolyFunServer.Core

/-- The inner API required by `compile`: the Σ-erased application protocol carrying the
caller's verified token claims (if any), alongside the infrastructure effects `AuthInfraE`. -/
abbrev AuthServerE {S : Type} (P : Protocol.{0, uA, 0} S) (Id Time Tok TokErr : Type) :
    PFunctor.{uA, 0} :=
  P.toIPFunctor.sigmaPFunctor.withContext (Option (TokenClaims S Id Time)) +
    AuthInfraE S Id Time Tok TokErr

/-- The read-only inner API required by `compileVerifier`: the Σ-erased application protocol
with optional verified claims alongside `VerifierInfraE` (no `IssueE`, no `NullifierOp.burn`). -/
abbrev VerifierServerE {S : Type} (P : Protocol.{0, uA, 0} S) (Id Time Tok TokErr : Type) :
    PFunctor.{uA, 0} :=
  P.toIPFunctor.sigmaPFunctor.withContext (Option (TokenClaims S Id Time)) +
    VerifierInfraE S Id Time Tok TokErr

namespace AuthInfra

variable {m : Type → Type v} {S Id Time Tok TokErr : Type} {P : Protocol.{0, uA, 0} S}

/-- Pair `AuthInfra` with a context-aware application handler to produce an `AuthServerE`
backend ready for `Auth.compile`. -/
def withApp (infra : AuthInfra m S Id Time Tok TokErr)
    (app : Handler m (P.toIPFunctor.sigmaPFunctor.withContext (Option (TokenClaims S Id Time)))) :
    Handler m (AuthServerE P Id Time Tok TokErr) :=
  Handler.sum app infra.toHandler

/-- Pair `AuthInfra` with a context-ignoring `Protocol.Server` to produce an `AuthServerE`
backend ready for `Auth.compile`. -/
def withServer (infra : AuthInfra m S Id Time Tok TokErr) (srv : P.Server m) :
    Handler m (AuthServerE P Id Time Tok TokErr) :=
  infra.withApp (Handler.ignoreContext srv (Option (TokenClaims S Id Time)))

end AuthInfra

namespace VerifierInfra

variable {m : Type → Type v} {S Id Time Tok TokErr : Type} {P : Protocol.{0, uA, 0} S}

/-- Pair `VerifierInfra` with a context-aware application handler to produce a
`VerifierServerE` backend ready for `Auth.compileVerifier`. -/
def withApp (infra : VerifierInfra m S Id Time Tok TokErr)
    (app : Handler m (P.toIPFunctor.sigmaPFunctor.withContext (Option (TokenClaims S Id Time)))) :
    Handler m (VerifierServerE P Id Time Tok TokErr) :=
  Handler.sum app infra.toHandler

/-- Pair `VerifierInfra` with a context-ignoring `Protocol.Server` to produce a
`VerifierServerE` backend ready for `Auth.compileVerifier`. -/
def withServer (infra : VerifierInfra m S Id Time Tok TokErr) (srv : P.Server m) :
    Handler m (VerifierServerE P Id Time Tok TokErr) :=
  infra.withApp (Handler.ignoreContext srv (Option (TokenClaims S Id Time)))

end VerifierInfra

/-- Policy controlling token expiry and revocation checks on non-consuming calls. -/
structure TokenPolicy (S Time : Type) where
  /-- Computes the optional expiry timestamp for a token minted at `(now, s)`. -/
  expiry : Time → S → Option Time := fun _ _ ↦ none
  /-- Check read-only revocation (`NullifierOp.check`) before running non-consuming
  (`.borrow` / `.spawn`) calls with a presented token. -/
  checkRevocationOnBorrow : Bool := true

namespace TokenPolicy

/-- Construct a `TokenPolicy` from a relative per-state lifetime `ttl`. -/
def ofTtl {S Time : Type} [Add Time] (ttl : S → Option Time)
    (checkRevocationOnBorrow : Bool := true) : TokenPolicy S Time where
  expiry now s := (ttl s).map (now + ·)
  checkRevocationOnBorrow := checkRevocationOnBorrow

/-- Unfolding lemma for `TokenPolicy.ofTtl`'s `expiry` field. -/
@[simp] theorem ofTtl_expiry {S Time : Type} [Add Time] (ttl : S → Option Time)
    (checkRevocationOnBorrow : Bool) (now : Time) (s : S) :
    (TokenPolicy.ofTtl ttl checkRevocationOnBorrow).expiry now s = (ttl s).map (now + ·) := rfl

/-- Unfolding lemma for `TokenPolicy.ofTtl`'s `checkRevocationOnBorrow` field. -/
@[simp] theorem ofTtl_checkRevocationOnBorrow {S Time : Type} [Add Time]
    (ttl : S → Option Time) (checkRevocationOnBorrow : Bool) :
    (TokenPolicy.ofTtl ttl checkRevocationOnBorrow).checkRevocationOnBorrow =
      checkRevocationOnBorrow := rfl

/-- Construct a `TokenPolicy` assigning the same relative lifetime `ttl` to every state. -/
def constTtl {S Time : Type} [Add Time] (ttl : Time)
    (checkRevocationOnBorrow : Bool := true) : TokenPolicy S Time :=
  TokenPolicy.ofTtl (fun _ ↦ some ttl) checkRevocationOnBorrow

/-- Unfolding lemma for `TokenPolicy.constTtl`'s `expiry` field. -/
@[simp] theorem constTtl_expiry {S Time : Type} [Add Time] (ttl : Time)
    (checkRevocationOnBorrow : Bool) (now : Time) (s : S) :
    (TokenPolicy.constTtl ttl checkRevocationOnBorrow).expiry now s = some (now + ttl) := rfl

/-- Unfolding lemma for `TokenPolicy.constTtl`'s `checkRevocationOnBorrow` field. -/
@[simp] theorem constTtl_checkRevocationOnBorrow {S Time : Type} [Add Time] (ttl : Time)
    (checkRevocationOnBorrow : Bool) :
    (TokenPolicy.constTtl (S := S) ttl checkRevocationOnBorrow).checkRevocationOnBorrow =
      checkRevocationOnBorrow := rfl

end TokenPolicy

namespace AuthServerE

variable {S Id Time Tok TokErr : Type} {P : Protocol.{0, uA, 0} S}

/-- Invoke the application server at state `s` with request `r` and verified claims `ctx`. -/
abbrev opApp (ctx : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) :
    (AuthServerE P Id Time Tok TokErr).A :=
  .inl (ctx, ⟨s, r⟩)

/-- Ask the clock effect for the current time. -/
abbrev opNow : (AuthServerE P Id Time Tok TokErr).A :=
  .inr (.inl PUnit.unit)

/-- Invoke a nullifier store operation (`burn` or read-only `check`). -/
abbrev opNullifier (op : NullifierOp Id Time) : (AuthServerE P Id Time Tok TokErr).A :=
  .inr (.inr (.inl op))

/-- Atomically burn revocation identifier `id` (with optional expiry `exp`). -/
abbrev opBurn (id : Id) (exp : Option Time) : (AuthServerE P Id Time Tok TokErr).A :=
  opNullifier (.burn id exp)

/-- Read-only check whether revocation identifier `id` is `.fresh` or `.spent`. -/
abbrev opCheck (id : Id) : (AuthServerE P Id Time Tok TokErr).A :=
  opNullifier (.check id)

/-- Mint a fresh token for protocol state `s` and optional expiry `exp`. -/
abbrev opIssue (s : S) (exp : Option Time) : (AuthServerE P Id Time Tok TokErr).A :=
  .inr (.inr (.inr (.inl (s, exp))))

/-- Verify an incoming token and recover its claims. -/
abbrev opVerify (tok : Tok) : (AuthServerE P Id Time Tok TokErr).A :=
  .inr (.inr (.inr (.inr tok)))

end AuthServerE

namespace Compile

variable {S Id Time Tok Wire WireResp TokErr DErr : Type}
variable {P : Protocol.{0, uA, 0} S}

/-- Select the nullifier operation required before executing `(s, r)` with `claims`. -/
def nullifierOp? (cfg : TokenPolicy S Time) (claims : Option (TokenClaims S Id Time))
    (s : S) (r : P.Req s) : Option (NullifierOp Id Time) :=
  match (P.usage s r).consumes, claims with
  | true, some c => some (.burn c.id c.exp)
  | false, some c => if cfg.checkRevocationOnBorrow then some (.check c.id) else none
  | _, none => none

/-- Execute the nullifier operation selected by `nullifierOp?`, returning `.error .replayed` on
`.spent` and continuing with `k` on `.fresh` (or when no check applies). -/
def checkNullifier (cfg : TokenPolicy S Time) (claims : Option (TokenClaims S Id Time))
    (s : S) (r : P.Req s)
    (k : FreeM (AuthServerE P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (TokenReply Tok WireResp))) :
    FreeM (AuthServerE P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (TokenReply Tok WireResp)) :=
  match nullifierOp? cfg claims s r with
  | none => k
  | some op =>
    FreeM.liftBind (AuthServerE.opNullifier op) fun
      | .fresh => k
      | .spent => FreeM.pure (.error .replayed)

/-- Invoke the application handler at `(s, r)`, mint a successor token when `.issues` is
`true`, and encode the response. -/
def runApp (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (now : Time) (claims : Option (TokenClaims S Id Time)) (s : S) (r : P.Req s) :
    FreeM (AuthServerE P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (TokenReply Tok WireResp)) :=
  FreeM.liftBind (AuthServerE.opApp claims s r) fun b ↦
    if (P.usage s r).issues then
      let s' := P.next s r b
      FreeM.liftBind (AuthServerE.opIssue s' (cfg.expiry now s')) fun tok' ↦
        FreeM.pure (.ok ⟨codec.encodeResp s r b, some tok'⟩)
    else
      FreeM.pure (.ok ⟨codec.encodeResp s r b, none⟩)

/-- Decode the request body at state `s`, enforce `checkNullifier`, and invoke `runApp`. -/
def afterVerify (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (now : Time) (claims : Option (TokenClaims S Id Time)) (s : S) (body : Wire) :
    FreeM (AuthServerE P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (TokenReply Tok WireResp)) :=
  match codec.decodeReq s body with
  | .error e => FreeM.pure (.error (.requestError e))
  | .ok r => checkNullifier cfg claims s r (runApp cfg codec now claims s r)

/-- Cost function counting application calls (`1`) and ignoring infrastructure calls (`0`). -/
def appCallCharge : (AuthServerE P Id Time Tok TokErr).A → Nat
  | .inl _ => 1
  | .inr _ => 0

/-- Cost function counting `IssueE` calls (`1`) and ignoring all other calls (`0`). -/
def issueCallCharge : (AuthServerE P Id Time Tok TokErr).A → Nat
  | .inr (.inr (.inr (.inl _))) => 1
  | _ => 0

/-- Cost function counting `NullifierOp.burn` calls (`1`) and ignoring all other calls (`0`). -/
def burnCallCharge : (AuthServerE P Id Time Tok TokErr).A → Nat
  | .inr (.inr (.inl (.burn _ _))) => 1
  | _ => 0

/-- Cost function charging `1` on operations forbidden to verifier-only servers (`IssueE` and
`NullifierOp.burn`) and `0` on all read-only operations. -/
def verifierForbiddenCharge : (AuthServerE P Id Time Tok TokErr).A → Nat
  | .inr (.inr (.inl (.burn _ _))) => 1
  | .inr (.inr (.inr (.inl _))) => 1
  | _ => 0

/-- Cost function counting application calls (`1`) on `VerifierServerE`. -/
def verifierAppCallCharge : (VerifierServerE P Id Time Tok TokErr).A → Nat
  | .inl _ => 1
  | .inr _ => 0

/-- Project a non-forbidden `AuthServerE` operation into `VerifierServerE`. -/
def toVerifierOp : (a : (AuthServerE P Id Time Tok TokErr).A) →
    verifierForbiddenCharge a = 0 → (VerifierServerE P Id Time Tok TokErr).A
  | .inl x, _ => .inl x
  | .inr (.inl u), _ => .inr (.inl u)
  | .inr (.inr (.inl (.check id))), _ => .inr (.inr (.inl id))
  | .inr (.inr (.inl (.burn _ _))), h => nomatch h
  | .inr (.inr (.inr (.inl _))), h => nomatch h
  | .inr (.inr (.inr (.inr tok))), _ => .inr (.inr (.inr tok))

/-- Response transport matching `toVerifierOp` (identity on all four surviving branches). -/
def toVerifierResp : ∀ (a : (AuthServerE P Id Time Tok TokErr).A)
    (h : verifierForbiddenCharge a = 0),
    (VerifierServerE P Id Time Tok TokErr).B (toVerifierOp a h) →
      (AuthServerE P Id Time Tok TokErr).B a
  | .inl _, _, b => b
  | .inr (.inl _), _, b => b
  | .inr (.inr (.inl (.check _))), _, b => b
  | .inr (.inr (.inl (.burn _ _))), h, _ => nomatch h
  | .inr (.inr (.inr (.inl _))), h, _ => nomatch h
  | .inr (.inr (.inr (.inr _))), _, b => b

end Compile

section CompileDefs

variable {S Id Time Tok Wire WireResp TokErr DErr : Type}
variable {P : Protocol.{0, uA, 0} S}

/-- Compile a stateful session protocol into a stateless server middleware over `AuthServerE`. -/
@[simps]
def compile [LE Time] [DecidableLE Time] (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) :
    Middleware (AuthWire Tok Wire WireResp TokErr DErr) (AuthServerE P Id Time Tok TokErr) where
  toFun env :=
    FreeM.liftBind AuthServerE.opNow fun now ↦
      match env.token with
      | none => Compile.afterVerify cfg codec now none P.init env.body
      | some tok =>
        FreeM.liftBind (AuthServerE.opVerify tok) fun
          | .error e => FreeM.pure (.error (.badToken e))
          | .ok c =>
            if c.expired now then FreeM.pure (.error .expired)
            else Compile.afterVerify cfg codec now (some c) c.state env.body

private theorem checkNullifier_isChargeBound
    (charge : (AuthServerE P Id Time Tok TokErr).A → Nat) (bound : Nat)
    (cfg : TokenPolicy S Time) (claims : Option (TokenClaims S Id Time))
    (s : S) (r : P.Req s)
    (k : FreeM (AuthServerE P Id Time Tok TokErr)
      (Except (AuthError TokErr DErr) (TokenReply Tok WireResp)))
    (hop : ∀ op, Compile.nullifierOp? cfg claims s r = some op →
      charge (AuthServerE.opNullifier op) = 0)
    (hk : k.IsChargeBound charge bound 0) :
    (Compile.checkNullifier cfg claims s r k).IsChargeBound charge bound 0 := by
  unfold Compile.checkNullifier
  cases h : Compile.nullifierOp? cfg claims s r with
  | none => exact hk
  | some op =>
    rw [FreeM.isChargeBound_liftBind_iff]
    refine ⟨by simp [hop op h], fun
      | .fresh => by simpa [hop op h] using hk
      | .spent => by simp [hop op h]⟩

private theorem compile_withinCharge_of_afterVerify
    (charge : (AuthServerE P Id Time Tok TokErr).A → Nat) (bound : Nat)
    (hNow : charge (AuthServerE.opNow (P := P)) = 0)
    (hVerify : ∀ tok, charge (AuthServerE.opVerify (P := P) tok) = 0)
    [LE Time] [DecidableLE Time] (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr)
    (hAfter : ∀ now claims s body,
      (Compile.afterVerify (Id := Id) (Tok := Tok) (TokErr := TokErr)
        cfg codec now claims s body).IsChargeBound charge bound 0) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      charge (fun _ ↦ bound) := by
  intro env
  simp only [compile_apply, FreeM.isChargeBound_liftBind_iff, hNow, Nat.add_zero]
  refine ⟨Nat.zero_le _, fun now ↦ ?_⟩
  cases env.token with
  | none => exact hAfter now none P.init env.body
  | some tok =>
    simp only [FreeM.isChargeBound_liftBind_iff, hVerify, Nat.add_zero]
    exact ⟨Nat.zero_le _, fun
      | .error _ => by simp
      | .ok c => by dsimp only; split <;> [simp; exact hAfter now (some c) c.state env.body]⟩

/-- Every stateless request handled by `compile` invokes the application handler at most once. -/
theorem compile_atMostOneAppCall [LE Time] [DecidableLE Time] (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      Compile.appCallCharge (fun _ ↦ 1) :=
  compile_withinCharge_of_afterVerify Compile.appCallCharge 1 rfl (fun _ ↦ rfl) cfg codec
    fun now claims s body ↦ by
      unfold Compile.afterVerify; cases codec.decodeReq s body with
      | error _ => simp
      | ok r =>
        exact checkNullifier_isChargeBound Compile.appCallCharge 1 cfg claims s r _
          (fun _ _ ↦ rfl) <| by
            unfold Compile.runApp; rw [FreeM.isChargeBound_liftBind_iff]
            exact ⟨by simp [Compile.appCallCharge],
              fun _ ↦ by split <;> simp [Compile.appCallCharge]⟩

/-- On any `AllBorrow` protocol, `compile` invokes zero operations whose charge vanishes on
`opApp`, `opNow`, `opCheck`, and `opVerify`. -/
theorem compile_charge_zero_of_allBorrow
    (charge : (AuthServerE P Id Time Tok TokErr).A → Nat) (hall : P.AllBorrow)
    (hApp : ∀ ctx s r, charge (AuthServerE.opApp ctx s r) = 0)
    (hNow : charge (AuthServerE.opNow (P := P)) = 0)
    (hCheck : ∀ id, charge (AuthServerE.opCheck (P := P) id) = 0)
    (hVerify : ∀ tok, charge (AuthServerE.opVerify (P := P) tok) = 0)
    [LE Time] [DecidableLE Time] (cfg : TokenPolicy S Time)
    (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      charge (fun _ ↦ 0) :=
  compile_withinCharge_of_afterVerify charge 0 hNow hVerify cfg codec
    fun now claims s body ↦ by
      unfold Compile.afterVerify; cases codec.decodeReq s body with
      | error _ => simp
      | ok r =>
        refine checkNullifier_isChargeBound charge 0 cfg claims s r _ (fun op hop ↦ ?_) ?_
        · cases claims with
          | none =>
            simp only [Compile.nullifierOp?, hall s r, Usage.consumes_borrow] at hop
            cases hop
          | some c =>
            simp only [Compile.nullifierOp?, hall s r, Usage.consumes_borrow] at hop
            split at hop
            · cases hop; exact hCheck _
            · cases hop
        · unfold Compile.runApp; rw [FreeM.isChargeBound_liftBind_iff]
          exact ⟨by simp [hApp], fun _ ↦ by simp [hApp, hall s r, Usage.issues_borrow]⟩

/-- On an `AllBorrow` protocol, `compile` never invokes `AuthServerE.opIssue`. -/
theorem compile_noIssue_of_allBorrow (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      Compile.issueCallCharge (fun _ ↦ 0) :=
  compile_charge_zero_of_allBorrow Compile.issueCallCharge hall
    (fun _ _ _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) cfg codec

/-- On an `AllBorrow` protocol, `compile` never invokes `AuthServerE.opBurn`. -/
theorem compile_noBurn_of_allBorrow (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      Compile.burnCallCharge (fun _ ↦ 0) :=
  compile_charge_zero_of_allBorrow Compile.burnCallCharge hall
    (fun _ _ _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) cfg codec

/-- On an `AllBorrow` protocol, `compile` invokes neither `opIssue` nor `opBurn`. -/
theorem compile_noIssueOrBurn_of_allBorrow (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    (compile (Id := Id) (Tok := Tok) (TokErr := TokErr) cfg codec).WithinCharge
      Compile.verifierForbiddenCharge (fun _ ↦ 0) :=
  compile_charge_zero_of_allBorrow Compile.verifierForbiddenCharge hall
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
    simp only [narrowZeroCharge, FreeM.liftM_liftBind, hcompat a hz, bind_map_left]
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

/-- Compile an `AllBorrow` session protocol directly onto read-only `VerifierServerE`,
eliminating both `IssueE` and `NullifierOp.burn` statically from the effect signature. -/
@[simps]
def compileVerifier (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    Middleware (AuthWire Tok Wire WireResp TokErr DErr)
      (VerifierServerE P Id Time Tok TokErr) where
  toFun env :=
    narrowZeroCharge Compile.verifierForbiddenCharge Compile.toVerifierOp Compile.toVerifierResp
      (compile cfg codec env)
      (compile_noIssueOrBurn_of_allBorrow hall cfg codec env)

/-- Every request handled by `compileVerifier` invokes the application handler at most once. -/
theorem compileVerifier_atMostOneAppCall (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr) :
    (compileVerifier (Id := Id) (Tok := Tok) (TokErr := TokErr) hall cfg codec).WithinCharge
      Compile.verifierAppCallCharge (fun _ ↦ 1) := fun env ↦
  isChargeBound_narrowZeroCharge Compile.verifierForbiddenCharge Compile.toVerifierOp
    Compile.toVerifierResp Compile.appCallCharge Compile.verifierAppCallCharge (fun
      | .inl _, _ => Nat.le_refl 1
      | .inr (.inl _), _ | .inr (.inr (.inl (.check _))), _
      | .inr (.inr (.inr (.inr _))), _ => Nat.le_refl 0
      | .inr (.inr (.inl (.burn _ _))), h | .inr (.inr (.inr (.inl _))), h => nomatch h)
    (compile cfg codec env) (compile_noIssueOrBurn_of_allBorrow hall cfg codec env) 1 0
    (compile_atMostOneAppCall cfg codec env)

/-- Behavioral equivalence: on any `AllBorrow` protocol, `compileVerifier` over `vInfra` matches
`compile` over any `fullInfra` agreeing on `clock`, `.check`, and `verify` (regardless of
`fullInfra.issue` or `fullInfra.nullifier (.burn _ _)`). -/
theorem compileVerifier_wrap_eq {m : Type → Type v} [Monad m] [LawfulMonad m]
    (hall : P.AllBorrow) [LE Time] [DecidableLE Time]
    (cfg : TokenPolicy S Time) (codec : ProtocolCodec P Wire WireResp DErr)
    (app : Handler m (P.toIPFunctor.sigmaPFunctor.withContext (Option (TokenClaims S Id Time))))
    (vInfra : VerifierInfra m S Id Time Tok TokErr)
    (fullInfra : AuthInfra m S Id Time Tok TokErr)
    (hClock : fullInfra.clock PUnit.unit = vInfra.clock PUnit.unit)
    (hCheck : ∀ id, fullInfra.nullifier (.check id) = vInfra.nullifierCheck id)
    (hVerify : ∀ tok, fullInfra.verify tok = vInfra.verify tok)
    (env : TokenEnvelope Tok Wire) :
    (compileVerifier hall cfg codec).wrap (vInfra.withApp app) env =
      (compile cfg codec).wrap (fullInfra.withApp app) env :=
  liftM_narrowZeroCharge Compile.verifierForbiddenCharge Compile.toVerifierOp
    Compile.toVerifierResp (fullInfra.withApp app) (vInfra.withApp app) (fun
      | .inl _, _ => (id_map _).symm
      | .inr (.inl _), _ | .inr (.inr (.inl (.check _))), _ | .inr (.inr (.inr (.inr _))), _ => by
        simp only [AuthInfra.withApp, VerifierInfra.withApp, AuthInfra.toHandler,
          VerifierInfra.toHandler, Handler.sum, Compile.toVerifierOp,
          hClock, hCheck, hVerify]
        exact (id_map _).symm
      | .inr (.inr (.inl (.burn _ _))), h | .inr (.inr (.inr (.inl _))), h => nomatch h)
    (compile cfg codec env) (compile_noIssueOrBurn_of_allBorrow hall cfg codec env)

end CompileDefs

end PolyFunServer.Auth
