module

public import PolyFunServer.Throttle.Middleware
public import PolyFunServer.Throttle.FixedWindow
public import PolyFunServer.Throttle.Http

/-!
# `polyfun-server-throttle`

Rate-limiting middleware over the `RateLimitE` effect, with a pure fixed-window reference
backend, exact admission (no false positives), charge bounds, per-window admitted-cost
bounds, and an HTTP adapter (`PolyFunServer.Throttle.Http`) mapping denials to
`429 Too Many Requests` with RFC 9110 `Retry-After` headers and a thread-safe `Std.HashMap`
fixed-window handler in `IO`.
-/
