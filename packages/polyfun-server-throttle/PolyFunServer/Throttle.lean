module

public import PolyFunServer.Throttle.Middleware
public import PolyFunServer.Throttle.FixedWindow

/-!
# `polyfun-server-throttle`

Rate-limiting middleware over the `RateLimitE` effect, with a pure fixed-window reference
backend, exact admission (no false positives), charge bounds, and per-window admitted-cost
bounds.
-/
