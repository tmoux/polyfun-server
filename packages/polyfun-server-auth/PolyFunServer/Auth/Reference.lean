module

public import Std.Sync.Mutex
public import PolyFunServer.Auth.Compile
public import PolyFunServer.Seal

/-!
# Reference handlers for auth infrastructure effects

Provides both pure in-memory stateful handlers (`refNullifier`, `refIssue`, `refInfra`,
`refBackend`), the typeclass-free `TokenStore` interface (`TokenStore.issueHandler`,
`TokenStore.concurrentRef`, `TokenStore.mkConcurrentRef`, where `concurrentRef.pruneExpired` is a
no-op), and thread-safe `Std.Mutex RefStore` `IO` handlers (`AuthInfra.concurrentRef`,
`VerifierAuthInfra.concurrentRef`, `concurrentRefInfra`, `concurrentRefBackend`,
`mkConcurrentRefBackend`).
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
`st.spent` (ignoring expiry hints); `.check` reports `.spent` / `.fresh` without mutating. -/
@[simps]
def refNullifier {m : Type → Type v} [Pure m] {Time : Type} :
    Handler.Stateful m RefStore (NullifierE Nat Time) where
  toFun
    | .burn id _ => StateT.mk fun st ↦
      if id ∈ st.spent then
        pure (.spent, st)
      else
        pure (.fresh, { st with spent := id :: st.spent })
    | .check id => StateT.mk fun st ↦
      pure (if id ∈ st.spent then .spent else .fresh, st)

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

/-- Reusable revocation, ID-allocation, and expiry-pruning backend for session tokens. -/
structure TokenStore (m : Type → Type v) (Id Time : Type) where
  /-- Atomic burn and read-only check handler for revocation identifiers. -/
  nullifier : Handler m (NullifierE Id Time)
  /-- Read-only revocation check handler (defaults to `nullifier (.check id)`). -/
  revocationCheck : Handler m (RevocationCheckE Id) := ⟨fun id ↦ nullifier (.check id)⟩
  /-- Allocate a fresh revocation identifier. -/
  nextId : m Id
  /-- Prune expired revocation entries up to the given timestamp (returns count removed). -/
  pruneExpired : Time → m Nat

/-- Build an `IssueE` handler using `ts.nextId` and a caller-supplied `Sealer` and seed source. -/
@[simps]
def TokenStore.issueHandler {m : Type → Type v} [Monad m] {S Id Time Tok Seed Err : Type}
    (ts : TokenStore m Id Time) (sealer : Sealer (TokenClaims S Id Time) Tok Seed Err)
    (seed : Id → m Seed) : Handler m (IssueE S Time Tok) where
  toFun q := do
    let id ← ts.nextId
    let sd ← seed id
    pure (sealer.mint ⟨q.1, id, q.2⟩ sd)

/-- Thread-safe in-memory `TokenStore` backed by a `Std.Mutex RefStore`. -/
def TokenStore.concurrentRef {Time : Type} (store : Std.Mutex RefStore) :
    TokenStore IO Nat Time where
  nullifier := ⟨fun
    | .burn id _ => store.atomically do
      let st ← get
      if id ∈ st.spent then pure .spent
      else set { st with spent := id :: st.spent }; pure .fresh
    | .check id => store.atomically do
      let st ← get
      pure (if id ∈ st.spent then .spent else .fresh)⟩
  nextId := store.atomically do
    let st ← get
    set { st with counter := st.counter + 1 }
    pure st.counter
  pruneExpired _ := pure 0

/-- Allocate a fresh `Std.Mutex RefStore`-backed `TokenStore` in `IO`. -/
def TokenStore.mkConcurrentRef {Time : Type} : IO (TokenStore IO Nat Time) := do
  pure (TokenStore.concurrentRef (← Std.Mutex.new ({} : RefStore)))

/-! ## Concurrent `Std.Mutex` reference `IO` backends -/

/-- Thread-safe in-memory reference `AuthInfra` backed by a `Std.Mutex RefStore`.
Intended for tests and prototypes (`RefStore.spent : List Nat` grows linearly with consumed
tokens). -/
def AuthInfra.concurrentRef {S Time Tok Seed Err : Type}
    (store : Std.Mutex RefStore) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    AuthInfra IO S Nat Time Tok Err :=
  let ts : TokenStore IO Nat Time := TokenStore.concurrentRef store
  { clock := ⟨fun _ ↦ clock⟩
    nullifier := ts.nullifier
    issue := ts.issueHandler B (fun id ↦ pure (seed id))
    verify := ⟨fun tok ↦ pure (B.verify tok)⟩ }

/-- Thread-safe read-only `VerifierAuthInfra` backed by a `Std.Mutex RefStore` (never burns or
mints tokens). -/
def VerifierAuthInfra.concurrentRef {S Time Tok Seed Err : Type}
    (store : Std.Mutex RefStore) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) :
    VerifierAuthInfra IO S Nat Time Tok Err :=
  let ts : TokenStore IO Nat Time := TokenStore.concurrentRef store
  { clock := ⟨fun _ ↦ clock⟩
    checkNullifier := ts.revocationCheck
    verify := ⟨fun tok ↦ pure (B.verify tok)⟩ }

/-- Thread-safe in-memory reference `IO` handler for `Infra` backed by a `Std.Mutex RefStore`. -/
def concurrentRefInfra {S Time Tok Seed Err : Type}
    (store : Std.Mutex RefStore) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    Handler IO (Infra S Nat Time Tok Err) :=
  (AuthInfra.concurrentRef store clock B seed).toHandler

/-- Thread-safe in-memory reference `IO` backend for `ServerInner`. -/
def concurrentRefBackend {S Time Tok Seed Err : Type} {P : Protocol.{0, uA, 0} S}
    (srv : P.Server IO) (store : Std.Mutex RefStore) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    Handler IO (ServerInner P Nat Time Tok Err) :=
  (AuthInfra.concurrentRef store clock B seed).withServer srv

/-- Allocate a fresh `Std.Mutex RefStore` and construct a `concurrentRefBackend` in `IO`. -/
def mkConcurrentRefBackend {S Time Tok Seed Err : Type} {P : Protocol.{0, 0, 0} S}
    (srv : P.Server IO) (clock : IO Time)
    (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed) :
    IO (Handler IO (ServerInner P Nat Time Tok Err)) := do
  let store ← Std.Mutex.new ({} : RefStore)
  pure (concurrentRefBackend srv store clock B seed)

section Simp

variable {m : Type → Type v} [Monad m] {S Time Tok Seed Err : Type}
variable {P : Protocol.{0, uA, 0} S}
variable (srv : P.Server m) (clock : m Time)
variable (B : Sealer (TokenClaims S Nat Time) Tok Seed Err) (seed : Nat → Seed)

/-- Evaluation equation for `refBackend` on `opApp`. -/
@[simp] theorem refBackend_opApp [LawfulMonad m] (ctx : Option (TokenClaims S Nat Time)) (s : S)
    (r : P.Req s) (st : RefStore) :
    (refBackend srv clock B seed (opApp ctx s r)).run st = (·, st) <$> srv ⟨s, r⟩ := by
  dsimp only [refBackend, opApp, Handler.sum, Handler.Stateful.lift, WithCtx.ignoring]
  simp [StateT.run_lift, bind_pure_comp]

/-- Evaluation equation for `refBackend` on `opNow`. -/
@[simp] theorem refBackend_opNow [LawfulMonad m] (st : RefStore) :
    (refBackend srv clock B seed (opNow (P := P) (Id := Nat) (Tok := Tok) (TokErr := Err))).run st =
      (·, st) <$> clock := by
  dsimp only [refBackend, refInfra, opNow, Handler.sum, Handler.Stateful.lift]
  simp [StateT.run_lift, bind_pure_comp]

/-- Evaluation equation for `refBackend` on `opBurn`. -/
@[simp] theorem refBackend_opBurn (id : Nat) (exp : Option Time) (st : RefStore) :
    (refBackend srv clock B seed (opBurn (P := P) (Tok := Tok) (TokErr := Err) id exp)).run st =
      if id ∈ st.spent then pure (.spent, st)
      else pure (.fresh, { st with spent := id :: st.spent }) := rfl

/-- Evaluation equation for `refBackend` on `opCheck`. -/
@[simp] theorem refBackend_opCheck (id : Nat) (st : RefStore) :
    (refBackend srv clock B seed
        (opCheck (P := P) (Time := Time) (Tok := Tok) (TokErr := Err) id)).run st =
      pure (if id ∈ st.spent then .spent else .fresh, st) := rfl

/-- Evaluation equation for `refBackend` on `opIssue`. -/
@[simp] theorem refBackend_opIssue (s : S) (exp : Option Time) (st : RefStore) :
    (refBackend srv clock B seed (opIssue (P := P) (Id := Nat) (TokErr := Err) s exp)).run st =
      pure (B.mint ⟨s, st.counter, exp⟩ (seed st.counter), { st with counter := st.counter + 1 }) :=
  rfl

/-- Evaluation equation for `refBackend` on `opVerify`. -/
@[simp] theorem refBackend_opVerify (tok : Tok) (st : RefStore) :
    (refBackend srv clock B seed (opVerify (P := P) (Id := Nat) (Time := Time) tok)).run st =
      pure (B.verify tok, st) := rfl

end Simp

end PolyFunServer.Auth
