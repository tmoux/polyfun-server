module

/-!
# Token lifecycle usage policies

This module defines `PolyFunServer.Core.TokenUsage`, the per-transition policy
governing how a stateless token-backed server handles the incoming token and
whether it mints a successor token.

## Main definitions

* `PolyFunServer.Core.TokenUsage`: `borrow`, `spawn`, or `consume`.
* `PolyFunServer.Core.TokenUsage.consumesToken`: whether the incoming token is
  atomically revoked before running the handler.
* `PolyFunServer.Core.TokenUsage.mintsToken`: whether a fresh token is minted for
  the resulting protocol state.
-/

@[expose] public section

namespace PolyFunServer.Core

/-- Per-transition token lifecycle policy for a protocol operation.

* `borrow`: read-only observation; verifies the incoming token without
  revoking it and without minting a successor token (must preserve state).
* `spawn`: unrestricted or forking transition; verifies the incoming token
  (or starts from `init`) without revoking it and mints a fresh token for the
  next state.
* `consume`: linear transition; atomically revokes the incoming token's
  canonical revocation identifier before invoking the handler, then mints a
  fresh token for the next state. -/
inductive TokenUsage : Type where
  /-- Read-only observation that neither consumes nor mints a token. -/
  | borrow
  /-- Non-consuming transition that mints a fresh token for the next state. -/
  | spawn
  /-- Consuming linear transition requiring atomic revocation before running. -/
  | consume
  deriving DecidableEq, Repr, BEq, Inhabited

namespace TokenUsage

/-- Returns `true` iff executing a transition with this policy atomically
revokes the incoming token in the nullifier store. -/
def consumesToken : TokenUsage → Bool
  | .consume => true
  | .borrow  => false
  | .spawn   => false

/-- Returns `true` iff executing a transition with this policy mints a fresh
token for the successor protocol state. -/
def mintsToken : TokenUsage → Bool
  | .borrow  => false
  | .spawn   => true
  | .consume => true

@[simp] theorem consumesToken_borrow : consumesToken .borrow = false := rfl
@[simp] theorem consumesToken_spawn : consumesToken .spawn = false := rfl
@[simp] theorem consumesToken_consume : consumesToken .consume = true := rfl

@[simp] theorem mintsToken_borrow : mintsToken .borrow = false := rfl
@[simp] theorem mintsToken_spawn : mintsToken .spawn = true := rfl
@[simp] theorem mintsToken_consume : mintsToken .consume = true := rfl

@[simp] theorem consumesToken_eq_true_iff (u : TokenUsage) :
    u.consumesToken = true ↔ u = .consume := by cases u <;> simp

@[simp] theorem consumesToken_eq_false_iff (u : TokenUsage) :
    u.consumesToken = false ↔ u = .borrow ∨ u = .spawn := by cases u <;> simp

@[simp] theorem mintsToken_eq_false_iff (u : TokenUsage) :
    u.mintsToken = false ↔ u = .borrow := by cases u <;> simp

@[simp] theorem mintsToken_eq_true_iff (u : TokenUsage) :
    u.mintsToken = true ↔ u = .spawn ∨ u = .consume := by cases u <;> simp

end TokenUsage

end PolyFunServer.Core
