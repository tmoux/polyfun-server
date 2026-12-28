module

public import PolyFunServer.Core
public import PolyFunServer.Schema

/-!
# Session tokens and the effects of a stateless server

A stateless server keeps no per-client session state: each client holds a token attesting to
its current protocol state. Everything the server still needs to *remember* or *ask* is an
effect, so that it can be implemented by an in-memory store in tests, by a database or a
signing service in production, and by an adversary in security proofs.

## Main definitions

* `TokenClaims S Id Time`: what a token attests to: a protocol state, a revocation identifier,
  and an optional expiry time.
* `NullifierStatus`: unified non-inverted status returned by nullifier operations (`.fresh`
  means unspent and allowed; `.spent` means already consumed or revoked).
* `NullifierOp Id Time` and `NullifierE Id Time`: the store of spent revocation identifiers,
  supporting atomic test-and-set (`burn`) and read-only revocation queries (`check`).
* `RevocationCheckE Id`: read-only revocation-query effect for verifier-only servers.
* `ClockE Time`, `IssueE`, `VerifyE`, `TokenE`, `Infra`, `VerifierInfra`.
* `AuthInfra` and `VerifierAuthInfra`: universe-polymorphic record bundles for full and
  read-only verifier infrastructure handlers.
-/

@[expose] public section

universe v w

namespace PolyFunServer.Auth

open PFunctor PolyFunServer.Core PolyFunServer.Schema

/-- What a session token attests to. -/
structure TokenClaims (S Id Time : Type) where
  /-- The protocol state the holder has reached. -/
  state : S
  /-- The revocation identifier: spending the token on a linear transition burns it. -/
  id : Id
  /-- The time at which the token stops being accepted, if any. -/
  exp : Option Time

namespace TokenClaims

variable {S Id Time : Type}

/-- Whether the claims have expired at time `now`: their expiry time is at or before `now`. -/
def expired [LE Time] [DecidableLE Time] (c : TokenClaims S Id Time)
    (now : Time) : Bool :=
  c.exp.any fun e ↦ decide (e ≤ now)

/-- Claims as a triple, for serialization. -/
def toTriple (c : TokenClaims S Id Time) : S × Id × Option Time := (c.state, c.id, c.exp)

/-- Claims from a triple. -/
def ofTriple (t : S × Id × Option Time) : TokenClaims S Id Time := ⟨t.1, t.2.1, t.2.2⟩

instance [HasSchema S] [HasSchema Id] [HasSchema Time] : HasSchema (TokenClaims S Id Time) :=
  HasSchema.ofRetraction toTriple ofTriple

instance [HasSchema S] [LawfulHasSchema S] [HasSchema Id] [LawfulHasSchema Id] [HasSchema Time]
    [LawfulHasSchema Time] : LawfulHasSchema (TokenClaims S Id Time) :=
  LawfulHasSchema.ofRetraction toTriple ofTriple fun _ ↦ rfl

end TokenClaims

/-- Unified result returned by both `burn` and read-only `check` nullifier operations, avoiding
inverted boolean polarity between test-and-set and membership queries. -/
inductive NullifierStatus : Type where
  /-- The identifier was unspent (allowed to proceed; `burn` has now recorded it). -/
  | fresh
  /-- The identifier was already spent or revoked (request must be rejected as `.replayed`). -/
  | spent
  deriving DecidableEq, BEq, Repr

/-- Operations supported by the revocation-identifier (`NullifierE`) store. -/
inductive NullifierOp (Id Time : Type) : Type where
  /-- Atomically mark `id` as spent, returning `.fresh` iff it was not spent before.
  The optional expiry lets backends prune `id` once any token carrying it has expired. -/
  | burn (id : Id) (exp : Option Time)
  /-- Read-only revocation query: return `.spent` iff `id` has already been spent. -/
  | check (id : Id)
  deriving DecidableEq, Repr

/-- The nullifier store supporting atomic `burn` and read-only `check` queries. -/
abbrev NullifierE (Id Time : Type) : PFunctor.{0, 0} where
  A := NullifierOp Id Time
  B _ := NullifierStatus

/-- Read-only revocation query effect for verifier servers that never burn tokens. -/
abbrev RevocationCheckE (Id : Type) : PFunctor.{0, 0} where
  A := Id
  B _ := NullifierStatus

/-- Minting tokens: `issue (s, exp)` returns a token for claims with state `s`, expiry `exp`,
and a fresh revocation identifier chosen by the backend. -/
abbrev IssueE (S Time Tok : Type) : PFunctor.{0, 0} where
  A := S × Option Time
  B _ := Tok

/-- Verifying tokens: `verify tok` returns the claims `tok` attests to, or why it is rejected. -/
abbrev VerifyE (S Id Time Tok TokErr : Type) : PFunctor.{0, 0} where
  A := Tok
  B _ := Except TokErr (TokenClaims S Id Time)

/-- The token service: minting and verification. -/
abbrev TokenE (S Id Time Tok TokErr : Type) : PFunctor.{0, 0} :=
  IssueE S Time Tok + VerifyE S Id Time Tok TokErr

/-- The clock effect: a single operation returning the current time (`PFunctor.purePower Time`). -/
abbrev ClockE (Time : Type) : PFunctor.{0, 0} :=
  PFunctor.purePower Time

/-- All infrastructure effects of the compiled stateless server. -/
abbrev Infra (S Id Time Tok TokErr : Type) : PFunctor.{0, 0} :=
  ClockE Time + (NullifierE Id Time + TokenE S Id Time Tok TokErr)

/-- Read-only infrastructure effects of a verifier server whose protocol only uses `.borrow`. -/
abbrev VerifierInfra (S Id Time Tok TokErr : Type) : PFunctor.{0, 0} :=
  ClockE Time + (RevocationCheckE Id + VerifyE S Id Time Tok TokErr)

/-- Named record packaging the four infrastructure effect handlers required by `compile`
(`ClockE`, `NullifierE`, `IssueE`, `VerifyE`). -/
structure AuthInfra (m : Type → Type v) (S Id Time Tok TokErr : Type) where
  /-- Current-time effect handler. -/
  clock : Handler m (ClockE Time)
  /-- Revocation-ID store handler (`burn` and read-only `check`). -/
  nullifier : Handler m (NullifierE Id Time)
  /-- Token minting handler. -/
  issue : Handler m (IssueE S Time Tok)
  /-- Token verification handler. -/
  verify : Handler m (VerifyE S Id Time Tok TokErr)

namespace AuthInfra

variable {m : Type → Type v} {n : Type → Type w} {S Id Time Tok TokErr : Type}

/-- Assemble `AuthInfra` into a single `Handler m (Infra S Id Time Tok TokErr)`. -/
def toHandler (infra : AuthInfra m S Id Time Tok TokErr) :
    Handler m (Infra S Id Time Tok TokErr) :=
  Handler.sum infra.clock (Handler.sum infra.nullifier (Handler.sum infra.issue infra.verify))

/-- Transport every handler in `AuthInfra` across a natural transformation
`f : ∀ {α}, m α → n α`. -/
def mapTarget (f : ∀ {α}, m α → n α) (infra : AuthInfra m S Id Time Tok TokErr) :
    AuthInfra n S Id Time Tok TokErr where
  clock := infra.clock.mapTarget @f
  nullifier := infra.nullifier.mapTarget @f
  issue := infra.issue.mapTarget @f
  verify := infra.verify.mapTarget @f

end AuthInfra

/-- Named record packaging the three read-only infrastructure handlers required by
`compileVerifier` (`ClockE`, `RevocationCheckE`, `VerifyE`). -/
structure VerifierAuthInfra (m : Type → Type v) (S Id Time Tok TokErr : Type) where
  /-- Current-time effect handler. -/
  clock : Handler m (ClockE Time)
  /-- Read-only revocation-ID query handler. -/
  checkNullifier : Handler m (RevocationCheckE Id)
  /-- Token verification handler (e.g. public-key-only verification). -/
  verify : Handler m (VerifyE S Id Time Tok TokErr)

namespace VerifierAuthInfra

variable {m : Type → Type v} {n : Type → Type w} {S Id Time Tok TokErr : Type}

/-- Assemble `VerifierAuthInfra` into a single `Handler m (VerifierInfra S Id Time Tok TokErr)`. -/
def toHandler (infra : VerifierAuthInfra m S Id Time Tok TokErr) :
    Handler m (VerifierInfra S Id Time Tok TokErr) :=
  Handler.sum infra.clock (Handler.sum infra.checkNullifier infra.verify)

/-- Transport every handler in `VerifierAuthInfra` across a natural transformation
`f : ∀ {α}, m α → n α`. -/
def mapTarget (f : ∀ {α}, m α → n α) (infra : VerifierAuthInfra m S Id Time Tok TokErr) :
    VerifierAuthInfra n S Id Time Tok TokErr where
  clock := infra.clock.mapTarget @f
  checkNullifier := infra.checkNullifier.mapTarget @f
  verify := infra.verify.mapTarget @f

end VerifierAuthInfra

end PolyFunServer.Auth
