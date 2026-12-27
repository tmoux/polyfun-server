module

public import Std.Time.DateTime.Timestamp

/-!
# Runtime clocks

Concrete `IO` clock actions for time-aware middleware:

* `systemSecondsClock` and `systemMillisClock`: Unix wall-clock timestamps backed by
  `Std.Time.Timestamp.now` (pre-1970 timestamps clamp to `0`), suited for token expiry.
* `monotonicMillisClock`: monotonic milliseconds backed by `IO.monoMsNow`, suited for
  rate limiters that require non-decreasing timestamps.
-/

public section

namespace PolyFunServer.Http

/-- Current wall-clock time as non-negative whole seconds since the Unix epoch
(timestamps before 1970 clamp to `0`). -/
def systemSecondsClock : IO Nat := do
  let ts ← Std.Time.Timestamp.now
  return ts.toSecondsSinceUnixEpoch.val.toNat

/-- Current wall-clock time as non-negative whole milliseconds since the Unix epoch
(timestamps before 1970 clamp to `0`). -/
def systemMillisClock : IO Nat := do
  let ts ← Std.Time.Timestamp.now
  return ts.toMillisecondsSinceUnixEpoch.val.toNat

/-- Monotonic clock in milliseconds backed by `IO.monoMsNow`, unaffected by wall-clock
adjustments and suited for rate-limiting windows. -/
def monotonicMillisClock : IO Nat :=
  IO.monoMsNow

end PolyFunServer.Http
