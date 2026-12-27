module

public import PolyFunServerThrottle.Middleware
public import PolyFunServerThrottle.FixedWindow

/-!
# `polyfun-server-throttle`

Rate-limiting middleware over the `RateLimitE` effect, with a pure fixed-window reference
backend, exact admission (no false positives), charge bounds, and per-window admitted-cost
bounds.

Declarations live in the `PolyFunServer.Throttle` namespace under the package-scoped root
`PolyFunServerThrottle`.
-/
