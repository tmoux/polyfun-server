module

public import PolyFunServer.Core.Middleware.Basic

/-!
# The clock effect

Middleware that depends on time (token expiry, rate-limit windows) reads it through the
`ClockE` effect rather than from `IO`. Production code interprets the effect with the system
clock; tests and proofs interpret it with a constant or scripted clock, or leave it to an
adversary.

## Main definitions

* `ClockE Time`: one operation, answered with the current time.
* `ClockE.now`: the program asking for the time.
* `ClockE.const t`: the clock that always answers `t`.
-/

@[expose] public section

universe u v

namespace PolyFunServer.Core

open PFunctor

/-- The clock effect: a single operation whose answer is the current time. -/
abbrev ClockE (Time : Type u) : PFunctor.{u, u} where
  A := PUnit
  B _ := Time

namespace ClockE

variable {Time : Type u}

/-- Ask for the current time. -/
abbrev now : FreeM (ClockE Time) Time :=
  FreeM.lift (P := ClockE Time) PUnit.unit

/-- The clock that always answers `t`. -/
def const {m : Type u → Type v} [Pure m] (t : Time) : Handler m (ClockE Time) where
  toFun _ := pure t

@[simp] theorem const_apply {m : Type u → Type v} [Pure m] (t : Time) (q : PUnit) :
    const (m := m) t q = pure t :=
  rfl

end ClockE

end PolyFunServer.Core
