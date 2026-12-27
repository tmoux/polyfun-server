module

public import Std.Data.HashMap
public import Std.Sync.Mutex
public import PolyFunServer.Api
public import PolyFunServer.Throttle.FixedWindow

/-!
# HTTP adapter for rate-limiting middleware

Adapts `PolyFunServer.Throttle` onto `PolyFunServer.Api.HttpWire HttpBody`:

* `HttpThrottleConfig`: extracts bucket keys and per-request costs from `HttpRequest HttpBody`,
  and formats `Retry-After` header values for `429 Too Many Requests` responses (per RFC 9110
  §10.2.3, `Retry-After` must be either nonnegative integer `delay-seconds` or an IMF-fixdate
  `HTTP-date`).
* `httpThrottle`: `Middleware (HttpWire HttpBody) (HttpWire HttpBody + RateLimitE Key Retry)`
  built directly by composing `mapRateLimitResponse` (`Middleware.ofLens`) with `throttle`.
* `concurrentFixedWindow` / `mkConcurrentFixedWindow`: thread-safe O(1) `IO` handler for
  `RateLimitE Key Retry` backed by a `Std.Mutex (Std.HashMap Key (Win × Nat))` that reads the
  clock inside the critical section (preserving per-key monotonicity) and converts `(now, retryAt)`
  into a compliant retry-after payload (e.g. via `delaySeconds` or `delaySecondsFromMillis`).

## Main statements

* `httpThrottle_unkeyed`, `httpThrottle_allow`, `httpThrottle_deny`: exact forwarding and
  `429` short-circuiting behavior (including `retry-after` header verification).
* `httpThrottle_withinCharge`: every HTTP request invokes the downstream handler at most
  once (and zero times on rate-limit denial).
-/

@[expose] public section

namespace PolyFunServer.Throttle

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Api

/-- HTTP rate-limiting policy on `HttpRequest HttpBody`. -/
structure HttpThrottleConfig (Key Retry : Type) where
  /-- Bucket key for `req`; returning `none` exempts the request (e.g. health checks). -/
  key : HttpRequest HttpBody → Option Key
  /-- Cost charged for `req` (defaults to `1`). -/
  cost : HttpRequest HttpBody → Nat := fun _ ↦ 1
  /-- Format the `retryAt` payload into an RFC 9110 §10.2.3 `Retry-After` header value
  (nonnegative integer `delay-seconds` for relative `Retry`, or IMF-fixdate `HTTP-date` for
  wall-clock `Retry`). -/
  retryAfterHeader : Retry → String
  /-- Human-readable message included in the JSON `429 Too Many Requests` body. -/
  message : String := "Too many requests"

namespace HttpThrottleConfig

/-- Project an `HttpThrottleConfig` to the wire-agnostic `ThrottleConfig`. -/
def toThrottleConfig {Key Retry : Type} (cfg : HttpThrottleConfig Key Retry) :
    ThrottleConfig (HttpWire HttpBody) Key where
  key := cfg.key
  cost := cfg.cost

end HttpThrottleConfig

/-- Encode a `RateLimited Retry` error as a `429 Too Many Requests` JSON response with a
`retry-after` header. -/
def rateLimitedResponse {Key Retry : Type} (cfg : HttpThrottleConfig Key Retry)
    (rl : RateLimited Retry) : HttpResponse HttpBody :=
  (HttpError.tooManyRequests (cfg.retryAfterHeader rl.retryAt) cfg.message).toHttpResponse

@[simp] theorem rateLimitedResponse_status {Key Retry : Type}
    (cfg : HttpThrottleConfig Key Retry) (rl : RateLimited Retry) :
    (rateLimitedResponse cfg rl).status = .tooManyRequests := rfl

@[simp] theorem rateLimitedResponse_retryAfter {Key Retry : Type}
    (cfg : HttpThrottleConfig Key Retry) (rl : RateLimited Retry) :
    lookupHeader (rateLimitedResponse cfg rl).headers "retry-after" =
      some (cfg.retryAfterHeader rl.retryAt) := by
  simp [rateLimitedResponse, HttpError.tooManyRequests, HttpError.toHttpResponse, lookupHeader,
    normalizeHeaderName, asciiToLower]

/-- Polynomial lens turning `RateLimited Retry` rejections into HTTP `429` responses. -/
def mapRateLimitLens {Key Retry : Type} (cfg : HttpThrottleConfig Key Retry) :
    Lens (HttpWire HttpBody) ((HttpWire HttpBody).withExcept (RateLimited Retry)) where
  toFunA := id
  toFunB _
    | .ok resp => resp
    | .error rl => rateLimitedResponse cfg rl

/-- Middleware turning `RateLimited Retry` rejections into HTTP `429` responses. -/
def mapRateLimitResponse {Key Retry : Type} (cfg : HttpThrottleConfig Key Retry) :
    Middleware (HttpWire HttpBody) ((HttpWire HttpBody).withExcept (RateLimited Retry)) :=
  Middleware.ofLens (mapRateLimitLens cfg)

/-- HTTP rate-limiting middleware wrapping `HttpWire HttpBody` with `RateLimitE Key Retry`,
converting denials to `429 Too Many Requests` with a `retry-after` header. -/
def httpThrottle {Key Retry : Type} (cfg : HttpThrottleConfig Key Retry) :
    Middleware (HttpWire HttpBody) (HttpWire HttpBody + RateLimitE Key Retry) :=
  (mapRateLimitResponse cfg).andThen (throttle cfg.toThrottleConfig)

section Laws

variable {Key Retry : Type} {m : Type → Type v} [Monad m]

/-- An unkeyed HTTP request bypasses the rate limiter and forwards directly to `app`. -/
theorem httpThrottle_unkeyed [LawfulMonad m] (cfg : HttpThrottleConfig Key Retry)
    (app : Handler m (HttpWire HttpBody)) (limiter : Handler m (RateLimitE Key Retry))
    (req : HttpRequest HttpBody) (hk : cfg.key req = none) :
    ((httpThrottle cfg).apply (Handler.sum app limiter)) req = app req := by
  rw [httpThrottle, mapRateLimitResponse, Middleware.apply_andThen, Middleware.ofLens_apply,
    Handler.comapLens_apply]
  change (mapRateLimitLens cfg).toFunB req <$>
      ((throttle cfg.toThrottleConfig).apply (Handler.sum app limiter) req) = app req
  rw [throttle_unkeyed cfg.toThrottleConfig app limiter req hk]
  simp [mapRateLimitLens]

/-- When the limiter allows a keyed HTTP request, it forwards directly to `app`. -/
theorem httpThrottle_allow [LawfulMonad m] (cfg : HttpThrottleConfig Key Retry)
    (app : Handler m (HttpWire HttpBody)) (limiter : Handler m (RateLimitE Key Retry))
    (req : HttpRequest HttpBody) (k : Key) (hk : cfg.key req = some k)
    (hallow : limiter (k, cfg.cost req) = pure .allow) :
    ((httpThrottle cfg).apply (Handler.sum app limiter)) req = app req := by
  rw [httpThrottle, mapRateLimitResponse, Middleware.apply_andThen, Middleware.ofLens_apply,
    Handler.comapLens_apply]
  change (mapRateLimitLens cfg).toFunB req <$>
      ((throttle cfg.toThrottleConfig).apply (Handler.sum app limiter) req) = app req
  rw [throttle_allow cfg.toThrottleConfig app limiter req k hk hallow]
  simp [mapRateLimitLens]

/-- When the limiter denies a keyed HTTP request, `httpThrottle` returns a `429` response
with the configured `retry-after` header without invoking `app`. -/
theorem httpThrottle_deny [LawfulMonad m] (cfg : HttpThrottleConfig Key Retry)
    (app : Handler m (HttpWire HttpBody)) (limiter : Handler m (RateLimitE Key Retry))
    (req : HttpRequest HttpBody) (k : Key) (retryAt : Retry) (hk : cfg.key req = some k)
    (hdeny : limiter (k, cfg.cost req) = pure (.deny retryAt)) :
    ((httpThrottle cfg).apply (Handler.sum app limiter)) req =
      pure (rateLimitedResponse cfg ⟨retryAt⟩) := by
  rw [httpThrottle, mapRateLimitResponse, Middleware.apply_andThen, Middleware.ofLens_apply,
    Handler.comapLens_apply]
  change (mapRateLimitLens cfg).toFunB req <$>
      ((throttle cfg.toThrottleConfig).apply (Handler.sum app limiter) req) =
    pure (rateLimitedResponse cfg ⟨retryAt⟩)
  rw [throttle_deny cfg.toThrottleConfig app limiter req k retryAt hk hdeny]
  simp [mapRateLimitLens]

/-- Under any application cost assignment `appCost` (with zero cost for limiter calls),
`httpThrottle` never exceeds `appCost req` on `app`. -/
theorem httpThrottle_withinCharge (cfg : HttpThrottleConfig Key Retry)
    (appCost : HttpRequest HttpBody → Nat) :
    (httpThrottle cfg).WithinCharge (Sum.elim appCost (fun _ ↦ 0)) appCost :=
  (throttle_withinCharge cfg.toThrottleConfig appCost).comp
    (Handler.withinCharge_ofLens (mapRateLimitLens cfg) appCost)

end Laws

/-! ## RFC 9110 `Retry-After` helpers, client-IP extraction, and concurrent O(1) limiter -/

/-- Extract the client IP address from `HttpRequest.remoteAddr`, stripping any `:port` suffix for
both IPv4 (`"127.0.0.1:54321"`) and bracketed IPv6 (`"[::1]:54321"`). Falls back to `fallback`
when `remoteAddr` is `none`, empty, or malformed (e.g. `":54321"`, `"[]:1234"`, `"[::1"`). -/
def extractClientIp (remoteAddr : Option String) (fallback : String := "unknown") : String :=
  match remoteAddr with
  | none => fallback
  | some addr =>
    if addr.isEmpty then
      fallback
    else if addr.startsWith "[" then
      match (addr.drop 1).toString.splitOn "]" with
      | ip :: _ :: _ => if ip.isEmpty then fallback else ip
      | _ => fallback
    else
      match addr.splitOn ":" with
      | [ip, _port] => if ip.isEmpty then fallback else ip
      | _ => addr

/-- Relative `delay-seconds` from two second-resolution timestamps `(now, retryAt)`. -/
def delaySeconds (now retryAt : Nat) : Nat :=
  retryAt - now

/-- Ceiling relative `delay-seconds` from two millisecond-resolution timestamps `(now, retryAt)`,
suitable for pairing `PolyFunServer.Http.monotonicMillisClock` with RFC 9110 `Retry-After`. -/
def delaySecondsFromMillis (now retryAt : Nat) : Nat :=
  (retryAt - now + 999) / 1000

/-- Thread-safe O(1) `IO` handler for `RateLimitE Key Retry` backed by a `Std.Mutex`
protecting a `Std.HashMap Key (Win × Nat)`. Reads `clock` inside the mutex critical section
so per-key window timestamps remain nondecreasing under concurrency, and transforms
`(now, windowEnd)` through `toRetry` (e.g. `delaySeconds` or `delaySecondsFromMillis`). -/
@[simps]
def concurrentFixedWindow {Key Win Time Retry : Type}
    [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (clock : IO Time)
    (toRetry : Time → Time → Retry)
    (state : Std.Mutex (Std.HashMap Key (Win × Nat))) :
    Handler IO (RateLimitE Key Retry) where
  toFun q := state.atomically do
    let now ← liftM clock
    let st ← get
    let w := cfg.windowOf now
    let used := match st[q.1]? with
      | some (w', c) => if w' = w then c else 0
      | none => 0
    if used + q.2 ≤ cfg.limit then
      set (st.insert q.1 (w, used + q.2))
      pure .allow
    else
      pure (.deny (toRetry now (cfg.windowEnd w)))

/-- Allocate a fresh mutex-protected O(1) fixed-window limiter handler in `IO`. -/
def mkConcurrentFixedWindow {Key Win Time Retry : Type}
    [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (clock : IO Time)
    (toRetry : Time → Time → Retry) :
    IO (Handler IO (RateLimitE Key Retry)) := do
  let state ← Std.Mutex.new (∅ : Std.HashMap Key (Win × Nat))
  pure (concurrentFixedWindow cfg clock toRetry state)

end PolyFunServer.Throttle
