module

public import PolyFunServer.Auth.Compile
public import PolyFunServer.Seal

/-!
# In-memory reference handlers for auth infrastructure effects

Provides pure, in-memory reference handlers for `NullifierE`, `IssueE`, and `VerifyE` backed
by `RefStore` (a monotonic identifier counter and a list of spent identifiers) and any
`PolyFunServer.Seal.Sealer`. These handlers serve both as executable test doubles and as the
honest world of `runRemote_compile`.

## Main definitions

* `RefStore`: monotonic counter and spent-identifier list.
* `refNullifier`, `refIssue`, `refInfra`, `refBackend`.
-/

@[expose] public section

universe uA v

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core PolyFunServer.Seal

/-- In-memory state of the reference nullifier store and token issuer. -/
structure RefStore where
  /-- Next fresh revocation identifier. -/
  counter : Nat := 0
  /-- Identifiers already consumed. -/
  spent : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- Reference nullifier handler: `.burn` accepts and records an identifier iff it is not in
`st.spent` (ignoring expiry hints); `.isSpent` reports membership without mutating state. -/
@[simps]
def refNullifier {m : Type → Type v} [Pure m] {Time : Type} :
    Handler.Stateful m RefStore (NullifierE Nat Time) where
  toFun
    | .burn id _ => StateT.mk fun st ↦
      if id ∈ st.spent then
        pure (false, st)
      else
        pure (true, { st with spent := id :: st.spent })
    | .isSpent id => StateT.mk fun st ↦
      pure (decide (id ∈ st.spent), st)

/-- Reference token issuer: seals claims using `st.counter` as the fresh identifier and
increments the counter. -/
@[simps]
def refIssue {m : Type → Type v} [Pure m] {S Time Tok Seed Err : Type}
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    Handler.Stateful m RefStore (IssueE S Time Tok) where
  toFun q := StateT.mk fun st ↦
    let tok := B.mint ⟨q.1, st.counter, q.2⟩ (seed st.counter)
    pure (tok, { st with counter := st.counter + 1 })

/-- Reference handler for all infrastructure effects `Infra`, parameterized by a clock action and a
sealer. -/
def refInfra {m : Type → Type v} [Monad m] {S Time Tok Seed Err : Type}
    (clock : m Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    Handler.Stateful m RefStore (Infra S Nat Time Tok Err) :=
  Handler.sum
    (Handler.Stateful.lift (⟨fun _ ↦ clock⟩ : Handler m (ClockE Time)))
    (Handler.sum
      refNullifier
      (Handler.sum (refIssue B seed)
        ⟨fun tok ↦ StateT.mk fun st ↦ pure (B.verify tok, st)⟩))

/-- Reference backend handler for `ServerInner`, pairing a context-ignoring application
server `srv` with `refInfra`. -/
def refBackend {m : Type → Type v} [Monad m] {S Time Tok Seed Err : Type}
    {P : Protocol.{0, uA, 0} S}
    (srv : P.Server m) (clock : m Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    Handler.Stateful m RefStore (ServerInner P Nat Time Tok Err) :=
  Handler.sum
    (Handler.Stateful.lift (WithCtx.ignoring (Option (TokenClaims S Nat Time)) srv))
    (refInfra clock B seed)

section Simp

variable {m : Type → Type v} [Monad m] {S Time Tok Seed Err : Type}
variable {P : Protocol.{0, uA, 0} S}
variable (srv : P.Server m) (clock : m Time)
variable (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed)

@[simp] theorem refBackend_opApp [LawfulMonad m] (ctx : Option (TokenClaims S Nat Time)) (s : S)
    (r : P.Req s) (st : RefStore) :
    (refBackend srv clock B seed (opApp ctx s r)).run st =
      (·, st) <$> srv ⟨s, r⟩ := by
  dsimp only [refBackend, opApp, Handler.sum, Handler.Stateful.lift, WithCtx.ignoring,
    Handler.comapLens, WithCtx.forget]
  simp [StateT.run_lift, bind_pure_comp]

@[simp] theorem refBackend_opNow [LawfulMonad m] (st : RefStore) :
    (refBackend srv clock B seed (opNow (P := P) (Id := Nat) (Tok := Tok) (TokErr := Err))).run st =
      (·, st) <$> clock := by
  dsimp only [refBackend, refInfra, opNow, Handler.sum, Handler.Stateful.lift]
  simp [StateT.run_lift, bind_pure_comp]

@[simp] theorem refBackend_opBurn (id : Nat) (exp : Option Time) (st : RefStore) :
    (refBackend srv clock B seed (opBurn (P := P) (Tok := Tok) (TokErr := Err) id exp)).run st =
      if id ∈ st.spent then pure (false, st)
      else pure (true, { st with spent := id :: st.spent }) := rfl

@[simp] theorem refBackend_opIsSpent (id : Nat) (st : RefStore) :
    (refBackend srv clock B seed
        (opIsSpent (P := P) (Time := Time) (Tok := Tok) (TokErr := Err) id)).run st =
      pure (decide (id ∈ st.spent), st) := rfl

@[simp] theorem refBackend_opIssue (s : S) (exp : Option Time) (st : RefStore) :
    (refBackend srv clock B seed (opIssue (P := P) (Id := Nat) (TokErr := Err) s exp)).run st =
      pure (B.mint ⟨s, st.counter, exp⟩ (seed st.counter), { st with counter := st.counter + 1 }) :=
  rfl

@[simp] theorem refBackend_opVerify (tok : Tok) (st : RefStore) :
    (refBackend srv clock B seed (opVerify (P := P) (Id := Nat) (Time := Time) tok)).run st =
      pure (B.verify tok, st) := rfl

end Simp

end PolyFunServer.Auth
