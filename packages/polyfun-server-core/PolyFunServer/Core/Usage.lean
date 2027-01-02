module

/-!
# Lifecycle usage policies

This module defines `PolyFunServer.Core.Usage`, the per-transition policy
governing how a stateless token-backed server handles the incoming token and
whether it issues a successor token.

## Main definitions

* `PolyFunServer.Core.Usage`: `borrow`, `spawn`, or `consume`.
* `PolyFunServer.Core.Usage.consumes`: whether the incoming token is
  atomically revoked before running the handler.
* `PolyFunServer.Core.Usage.issues`: whether a fresh token is issued for
  the resulting protocol state.
-/

@[expose] public section

namespace PolyFunServer.Core

/-- Per-transition token lifecycle policy for a protocol operation.

* `borrow`: read-only observation; verifies the incoming token without
  revoking it and without issuing a successor token (must preserve state).
* `spawn`: unrestricted or forking transition; verifies the incoming token
  (or starts from `init`) without revoking it and issues a fresh token for the
  next state.
* `consume`: linear transition; atomically revokes the incoming token's
  canonical revocation identifier before invoking the handler, then issues a
  fresh token for the next state. -/
inductive Usage : Type where
  /-- Read-only observation that neither consumes nor issues a token. -/
  | borrow
  /-- Non-consuming transition that issues a fresh token for the next state. -/
  | spawn
  /-- Consuming linear transition requiring atomic revocation before running. -/
  | consume
  deriving DecidableEq, Repr, BEq, Inhabited

namespace Usage

/-- Returns `true` iff executing a transition with this policy atomically
revokes the incoming token in the nullifier store. -/
def consumes : Usage → Bool
  | .consume => true
  | .borrow  => false
  | .spawn   => false

/-- Returns `true` iff executing a transition with this policy issues a fresh
token for the successor protocol state. -/
def issues : Usage → Bool
  | .borrow  => false
  | .spawn   => true
  | .consume => true

@[simp] theorem consumes_borrow : consumes .borrow = false := rfl
@[simp] theorem consumes_spawn : consumes .spawn = false := rfl
@[simp] theorem consumes_consume : consumes .consume = true := rfl

@[simp] theorem issues_borrow : issues .borrow = false := rfl
@[simp] theorem issues_spawn : issues .spawn = true := rfl
@[simp] theorem issues_consume : issues .consume = true := rfl

@[simp] theorem consumes_eq_true_iff (u : Usage) :
    u.consumes = true ↔ u = .consume := by cases u <;> simp

@[simp] theorem consumes_eq_false_iff (u : Usage) :
    u.consumes = false ↔ u = .borrow ∨ u = .spawn := by cases u <;> simp

@[simp] theorem issues_eq_false_iff (u : Usage) :
    u.issues = false ↔ u = .borrow := by cases u <;> simp

@[simp] theorem issues_eq_true_iff (u : Usage) :
    u.issues = true ↔ u = .spawn ∨ u = .consume := by cases u <;> simp

end Usage

end PolyFunServer.Core
