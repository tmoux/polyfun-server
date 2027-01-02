import PolyFunServer.Biscuit.Token

/-!
# Time facts and offline Biscuit attenuation helpers (`PolyFunServer.Biscuit.Attenuate`)

Reusable helpers for injecting integer or date time facts (reusing
`PolyFunServer.Schema.natToInt64?`) and attenuating Biscuit tokens offline using only a
`BiscuitPublicKeyRing`.
-/

namespace PolyFunServer.Biscuit

open PolyFunServer.Schema _root_.Biscuit.Datalog.Parser

/-- Structured `current_time(<unix_seconds>)` integer fact (clamped to `Int64.maxValue`
fail-closed on overflow). -/
def currentTimeFact (nowSec : Nat) : DatalogFact :=
  { predicate := "current_time", args := [.int ((natToInt64? nowSec).getD Int64.maxValue)] }

/-- Structured `time(<date>)` Datalog fact using native `DatalogValue.date`. -/
def timeDateFact (nowSec : UInt64) : DatalogFact :=
  { predicate := "time", args := [.date nowSec] }

/-- Offline read-only attenuation: permits only safe read methods (`GET`, `HEAD`, `OPTIONS`). -/
def attenuateReadOnly (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (cfg : BiscuitConfig := {}) : IO (Except (BiscuitError Unit) BiscuitToken) :=
  attenuateBiscuit BiscuitExtern.suite pkRing cfg tok "check if operation(\"read\");" {}

/-- Offline integer time-bounded attenuation (`current_time($t), $t <= deadlineSec`). -/
def attenuateExpiresAt (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken) (deadlineSec : Nat)
    (cfg : BiscuitConfig := {}) : IO (Except (BiscuitError Unit) BiscuitToken) := do
  let some deadline64 := natToInt64? deadlineSec
    | return .error (.auth (.parse
        { offset := 0, message := s!"deadline exceeds signed Int64 range: {deadlineSec}" }))
  let params : Params := { terms := #[("deadline", .integer deadline64)] }
  attenuateBiscuit BiscuitExtern.suite pkRing cfg tok
    "check if current_time($t), $t <= {deadline};" params

/-- Offline native date time-bounded attenuation (`time($t), $t <= deadlineSec`). -/
def attenuateDateExpiresAt (pkRing : BiscuitPublicKeyRing) (tok : BiscuitToken)
    (deadlineSec : UInt64) (cfg : BiscuitConfig := {}) :
    IO (Except (BiscuitError Unit) BiscuitToken) :=
  let params : Params := { terms := #[("deadline", .date deadlineSec)] }
  attenuateBiscuit BiscuitExtern.suite pkRing cfg tok "check if time($t), $t <= {deadline};" params

end PolyFunServer.Biscuit
