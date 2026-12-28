module

public import PolyFunServer.Throttle.Middleware
public import PolyFunServer.Throttle.FixedWindow
public import PolyFunServer.Throttle.BoundedWindow

/-!
# `polyfun-server-throttle`

Rate-limiting middleware over the `RateLimitE` effect, with pure and memory-bounded fixed-window
backends (`FixedWindow`, `BoundedWindow`), exact admission, charge bounds, per-window
admitted-cost bounds, and `Stateful.IsProjection` refinements. The HTTP adapter lives in the
opt-in `PolyFunServer.Throttle.Http` submodule.
-/
