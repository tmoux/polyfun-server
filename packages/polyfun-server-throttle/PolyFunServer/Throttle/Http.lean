module

public import PolyFunServer.Api
public import PolyFunServer.Api.Policy
public import PolyFunServer.Http.App
public import PolyFunServer.Http.Clock
public import PolyFunServer.Throttle.BoundedWindow

/-!
# Opt-in HTTP adapter for rate-limiting middleware (`PolyFunServer.Throttle.Http`)

Adapts `PolyFunServer.Throttle` onto `PolyFunServer.Api.HttpWire HttpBody`:

* `HttpThrottleConfig` and `HttpThrottleConfig.perIp`: bucket keys, per-request costs, and
  RFC 9110 §10.2.3 `Retry-After` formatting.
* `ThrottlePolicy` / `ThrottlePolicy.perIp` / `ThrottlePolicy.wrap`: concise per-IP millisecond
  fixed-window policy helper.
* `httpThrottle`: `Middleware (HttpWire HttpBody) (HttpWire HttpBody + RateLimitE Key Retry)`
  built by composing `mapRateLimitResponse` (`Middleware.ofLens`) with `throttle`.
* `extractClientIp`: delegates to canonical `PolyFunServer.Api.parseCanonicalHostIp?`.

## Main statements

* `httpThrottle_wrap_eq`: clean equational characterization of `httpThrottle`.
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

/-- Extract the canonical client IP address from `HttpRequest.remoteAddr` using
`PolyFunServer.Api.parseCanonicalHostIp?`. Falls back to `fallback` when `remoteAddr` is `none`,
empty, or malformed. -/
def extractClientIp (remoteAddr : Option String) (fallback : String := "unknown") : String :=
  (remoteAddr.bind parseCanonicalHostIp?).getD fallback

namespace HttpThrottleConfig

/-- Project an `HttpThrottleConfig` to the wire-agnostic `ThrottleConfig`. -/
def toThrottleConfig {Key Retry : Type} (cfg : HttpThrottleConfig Key Retry) :
    ThrottleConfig (HttpWire HttpBody) Key where
  key := cfg.key
  cost := cfg.cost

/-- Per-client-IP HTTP throttling policy with configurable exemption predicate, cost classifier,
and RFC 9110 `Retry-After` delay-seconds formatting (clamped to at least `1` second). -/
def perIp (exempt : HttpRequest HttpBody → Bool := fun req ↦
      req.method == .get && req.path == ["health"])
    (cost : HttpRequest HttpBody → Nat := fun _ ↦ 1)
    (message : String := "Rate limit exceeded") : HttpThrottleConfig String Nat where
  key req := if exempt req then none else some (extractClientIp req.remoteAddr)
  cost := cost
  retryAfterHeader delaySec := toString (max 1 delaySec)
  message := message

end HttpThrottleConfig

/-- Bundled per-request HTTP throttling policy pairing a fixed-window config, HTTP key/cost
policy, retry-delay converter, and key-table cap. `window` and the clock passed to `wrap` must
share the same time unit matching `toRetry`. -/
structure ThrottlePolicy where
  /-- Fixed-window quota and duration (in the time unit expected by `toRetry`). -/
  window : FixedWindowConfig Nat Nat
  /-- HTTP bucket key, cost, and `429` formatting policy. -/
  http : HttpThrottleConfig String Nat
  /-- Convert `(now, retryAt)` timestamps into RFC 9110 `Retry-After` delay-seconds. -/
  toRetry : Nat → Nat → Nat := delaySecondsFromMillis
  /-- Maximum distinct keys retained simultaneously in memory. -/
  maxKeys : Nat := defaultMaxLimiterKeys

namespace ThrottlePolicy

/-- Construct a per-IP millisecond fixed-window `ThrottlePolicy`. -/
def perIp (limit windowMs : Nat)
    (exempt : HttpRequest HttpBody → Bool := fun req ↦
      req.method == .get && req.path == ["health"])
    (cost : HttpRequest HttpBody → Nat := fun _ ↦ 1)
    (maxKeys : Nat := defaultMaxLimiterKeys)
    (message : String := "Rate limit exceeded") : ThrottlePolicy :=
  { window := FixedWindowConfig.perMillis limit windowMs
    http := HttpThrottleConfig.perIp exempt cost message
    toRetry := delaySecondsFromMillis
    maxKeys := maxKeys }

/-- Construct a per-IP millisecond fixed-window `ThrottlePolicy` from a typed
`PolicyMatcher RateCost` (`some .exempt` exempts, `some (.units c)` charges `c`, `none` charges
`defaultCost`). -/
def ofMatcher (limit windowMs : Nat) (matcher : PolicyMatcher RateCost)
    (defaultCost : Nat := 1) (maxKeys : Nat := defaultMaxLimiterKeys)
    (message : String := "Rate limit exceeded") : ThrottlePolicy :=
  perIp limit windowMs
    (exempt := fun req ↦ matcher.lookup req matches some .exempt)
    (cost := fun req ↦ match matcher.lookup req with
      | some (.units c) => c
      | some .exempt => 0
      | none => defaultCost)
    maxKeys message

end ThrottlePolicy

/-- Reusable per-IP rate-limit window configuration extendable by service configs. -/
structure RateLimitConfig where
  /-- Rate-limit quota per window per client IP. -/
  limit : Nat := 120
  /-- Rate-limit window length in milliseconds. -/
  windowMs : Nat := 60000
  /-- Maximum distinct client IP keys tracked. -/
  maxKeys : Nat := defaultMaxLimiterKeys

/-- Build a `ThrottlePolicy` from `cfg` and a typed `PolicyMatcher RateCost`. -/
def RateLimitConfig.toPolicy (cfg : RateLimitConfig) (matcher : PolicyMatcher RateCost)
    (defaultCost : Nat := 1) (message : String := "Rate limit exceeded") : ThrottlePolicy :=
  ThrottlePolicy.ofMatcher cfg.limit cfg.windowMs matcher defaultCost cfg.maxKeys message

/-- Encode a `RateLimited Retry` error as a `429 Too Many Requests` JSON response with a
`retry-after` header. -/
def rateLimitedResponse {Key Retry : Type} (cfg : HttpThrottleConfig Key Retry)
    (rl : RateLimited Retry) : HttpResponse HttpBody :=
  (HttpError.tooManyRequests (cfg.retryAfterHeader rl.retryAt) cfg.message).toHttpResponse

/-- `rateLimitedResponse` always sets status `429 Too Many Requests`. -/
@[simp] theorem rateLimitedResponse_status {Key Retry : Type}
    (cfg : HttpThrottleConfig Key Retry) (rl : RateLimited Retry) :
    (rateLimitedResponse cfg rl).status = .tooManyRequests := rfl

/-- `rateLimitedResponse` includes the formatted `retry-after` header. -/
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

/-- Wrap an HTTP handler with a fresh bounded, evicting mutex-backed fixed-window limiter.
The `clock` action must use the same time unit as `policy.window` and `policy.toRetry`. -/
def ThrottlePolicy.wrap (policy : ThrottlePolicy) (clock : IO Nat)
    (inner : Handler IO (HttpWire HttpBody)) : IO (Handler IO (HttpWire HttpBody)) := do
  let limiter ← mkConcurrentBoundedWindow policy.window clock policy.toRetry policy.maxKeys
  pure ((httpThrottle policy.http).wrap (Handler.sum inner limiter))

/-- Wrap an `HttpApp` with a bounded per-key fixed-window rate limiter. -/
def _root_.PolyFunServer.Http.HttpApp.withThrottle (app : PolyFunServer.Http.HttpApp)
    (policy : ThrottlePolicy) (clock : IO Nat := PolyFunServer.Http.monotonicMillisClock) :
    PolyFunServer.Http.HttpApp :=
  app.useIO (policy.wrap clock)

/-- Compile any API, route group, verified service, or prebuilt `PolicyMatcher` into a
per-endpoint rate-limit matcher using inline `EndpointMeta` annotations. -/
class HasRateLimitMatcher.{u} (α : Type u) where
  /-- Compile `spec` with optional tag defaults and fallback cost. -/
  toRateMatcher : α → List (String × RateCost) → RateCost → PolicyMatcher RateCost

instance : HasRateLimitMatcher.{0} (PolicyMatcher RateCost) where
  toRateMatcher m _ _ := m

instance {S_in S_out : Type} : HasRateLimitMatcher.{1} (VerifiedApi S_in S_out) where
  toRateMatcher v tags dflt := v.api.metaRateMatcher tags dflt

instance {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out] :
    HasRateLimitMatcher.{1} (VerifiedRouteGroup G S_in S_out) where
  toRateMatcher v tags dflt := v.api.metaRateMatcher tags dflt

instance {S : Type} : HasRateLimitMatcher.{1} (VerifiedServiceSpec S) where
  toRateMatcher svc tags dflt := svc.metaRateMatcher tags dflt

instance {S : Type} {G₁ G₂ : Type 1} [HasApiSpec G₁ PUnit PUnit] [HasApiSpec G₂ S S]
    {pubRoutes : G₁} {sessRoutes : G₂} :
    HasRateLimitMatcher.{1} (VerifiedService S pubRoutes sessRoutes) where
  toRateMatcher svc tags dflt := svc.metaRateMatcher tags dflt

instance (priority := low) {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out] :
    HasRateLimitMatcher.{1} G where
  toRateMatcher g tags dflt := (HasApiSpec.toApiSpec g).metaRateMatcher tags dflt

/-- Attach zero-table per-IP fixed-window rate limiting driven by inline route metadata on an
explicit `spec` (`| tag`, `| rateCost`, `| noRateLimit`). -/
def _root_.PolyFunServer.Http.HttpApp.withRateLimitFor.{u} {α : Type u} [HasRateLimitMatcher α]
    (app : PolyFunServer.Http.HttpApp) (spec : α) (cfg : RateLimitConfig := {})
    (tagCosts : List (String × RateCost) := []) (defaultCost : RateCost := .units 1)
    (unmatchedCost : Nat := 1) (clock : IO Nat := PolyFunServer.Http.monotonicMillisClock) :
    PolyFunServer.Http.HttpApp :=
  app.withThrottle (cfg.toPolicy (HasRateLimitMatcher.toRateMatcher spec tagCosts defaultCost)
    unmatchedCost) clock

/-- Attach zero-table per-IP fixed-window rate limiting using the route metadata captured on `app`
by `HttpApp.ofApi`, `HttpApp.ofGroup`, `HttpApp.ofRoutes`, or `HttpApp.ofService`. Unmatched routes
(such as static JSON routes added via `withStaticJsonRoute` / `withOpenApi`) are charged
`unmatchedCost`. When `app.rateMatcher? = none` (e.g. `HttpApp.ofHandler`), `tagCosts` are unused
and `defaultCost` (`.units c` → cost `c`, `.exempt` → exempt) applies uniformly; use
`withRateLimitFor` when route/tag matching is needed on a raw handler app. -/
def _root_.PolyFunServer.Http.HttpApp.withRateLimit
    (app : PolyFunServer.Http.HttpApp) (cfg : RateLimitConfig := {})
    (tagCosts : List (String × RateCost) := []) (defaultCost : RateCost := .units 1)
    (unmatchedCost : Nat := 1) (clock : IO Nat := PolyFunServer.Http.monotonicMillisClock) :
    PolyFunServer.Http.HttpApp :=
  let policy := match app.rateMatcher? with
    | some mkM => cfg.toPolicy (mkM tagCosts defaultCost) unmatchedCost
    | none =>
      let (ex, cost) := match defaultCost with | .units c => (false, c) | .exempt => (true, 0)
      ThrottlePolicy.perIp cfg.limit cfg.windowMs
        (exempt := fun _ ↦ ex) (cost := fun _ ↦ cost) cfg.maxKeys
  app.withThrottle policy clock

section Laws

variable {Key Retry : Type} {m : Type → Type v} [Monad m]

/-- Applying `httpThrottle` maps `mapRateLimitLens` over the underlying `throttle` handler. -/
theorem httpThrottle_wrap_eq [LawfulMonad m] (cfg : HttpThrottleConfig Key Retry)
    (app : Handler m (HttpWire HttpBody)) (limiter : Handler m (RateLimitE Key Retry))
    (req : HttpRequest HttpBody) :
    ((httpThrottle cfg).wrap (Handler.sum app limiter)) req =
      (mapRateLimitLens cfg).toFunB req <$>
        ((throttle cfg.toThrottleConfig).wrap (Handler.sum app limiter) req) := by
  rw [httpThrottle, mapRateLimitResponse, Middleware.wrap_andThen,
    Middleware.ofLens_wrap, Handler.comapLens_apply]
  rfl

/-- An unkeyed HTTP request bypasses the rate limiter and forwards directly to `app`. -/
theorem httpThrottle_unkeyed [LawfulMonad m] (cfg : HttpThrottleConfig Key Retry)
    (app : Handler m (HttpWire HttpBody)) (limiter : Handler m (RateLimitE Key Retry))
    (req : HttpRequest HttpBody) (hk : cfg.key req = none) :
    ((httpThrottle cfg).wrap (Handler.sum app limiter)) req = app req := by
  rw [httpThrottle_wrap_eq, throttle_unkeyed cfg.toThrottleConfig app limiter req hk]
  simp [mapRateLimitLens]

/-- When the limiter allows a keyed HTTP request, it forwards directly to `app`. -/
theorem httpThrottle_allow [LawfulMonad m] (cfg : HttpThrottleConfig Key Retry)
    (app : Handler m (HttpWire HttpBody)) (limiter : Handler m (RateLimitE Key Retry))
    (req : HttpRequest HttpBody) (k : Key) (hk : cfg.key req = some k)
    (hallow : limiter (k, cfg.cost req) = pure .allow) :
    ((httpThrottle cfg).wrap (Handler.sum app limiter)) req = app req := by
  rw [httpThrottle_wrap_eq, throttle_allow cfg.toThrottleConfig app limiter req k hk hallow]
  simp [mapRateLimitLens]

/-- When the limiter denies a keyed HTTP request, `httpThrottle` returns a `429` response
with the configured `retry-after` header without invoking `app`. -/
theorem httpThrottle_deny [LawfulMonad m] (cfg : HttpThrottleConfig Key Retry)
    (app : Handler m (HttpWire HttpBody)) (limiter : Handler m (RateLimitE Key Retry))
    (req : HttpRequest HttpBody) (k : Key) (retryAt : Retry) (hk : cfg.key req = some k)
    (hdeny : limiter (k, cfg.cost req) = pure (.deny retryAt)) :
    ((httpThrottle cfg).wrap (Handler.sum app limiter)) req =
      pure (rateLimitedResponse cfg ⟨retryAt⟩) := by
  rw [httpThrottle_wrap_eq, throttle_deny cfg.toThrottleConfig app limiter req k retryAt hk hdeny]
  simp [mapRateLimitLens]

/-- Under any application cost assignment `appCost` (with zero cost for limiter calls),
`httpThrottle` never exceeds `appCost req` on `app`. -/
theorem httpThrottle_withinCharge (cfg : HttpThrottleConfig Key Retry)
    (appCost : HttpRequest HttpBody → Nat) :
    (httpThrottle cfg).WithinCharge (Sum.elim appCost (fun _ ↦ 0)) appCost :=
  (throttle_withinCharge cfg.toThrottleConfig appCost).comp
    (Handler.withinCharge_ofLens (mapRateLimitLens cfg) appCost)

end Laws

end PolyFunServer.Throttle
