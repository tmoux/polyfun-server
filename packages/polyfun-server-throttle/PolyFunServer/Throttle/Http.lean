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
* `concurrentFixedWindow` / `mkConcurrentFixedWindow`: thread-safe bounded, evicting `IO` handler
  for `RateLimitE Key Retry` backed by a `Std.Mutex (BoundedWindowState Key Win)` that reads the
  clock inside the critical section (preserving per-key monotonicity), scans expired windows at
  most once per saturated window, mutates in place via `modifyGet`, and converts `(now, retryAt)`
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

/-! ## RFC 9110 `Retry-After` helpers, client-IP extraction, and bounded concurrent limiter -/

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

/-- State held by a bounded, evicting fixed-window limiter. Tracks `lastEvictWindow` so a
saturated active window scans the table for expired entries at most once per window (preventing
`O(N · maxKeys)` mutex starvation under sustained new-key floods). -/
structure BoundedWindowState (Key Win : Type) [BEq Key] [Hashable Key] where
  /-- Active per-key `(window, usedCost)` counters. -/
  entries : Std.HashMap Key (Win × Nat) := ∅
  /-- Last window in which a full-table eviction left the map saturated. -/
  lastEvictWindow : Option Win := none

/-- Remove all entries from `st` whose stored window differs from `w`. Assumes nondecreasing
window identifiers (monotonic clock and `windowOf`). -/
def evictExpired {Key Win : Type} [BEq Key] [Hashable Key] [DecidableEq Win]
    (w : Win) (st : Std.HashMap Key (Win × Nat)) : Std.HashMap Key (Win × Nat) :=
  st.filter fun _ entry ↦ decide (entry.1 = w)

/-- Removing expired entries never increases the map size. -/
theorem evictExpired_size_le {Key Win : Type}
    [BEq Key] [Hashable Key] [EquivBEq Key] [LawfulHashable Key] [DecidableEq Win]
    (w : Win) (st : Std.HashMap Key (Win × Nat)) :
    (evictExpired w st).size ≤ st.size :=
  Std.HashMap.size_filter_le_size

/-- Bounded, evicting fixed-window transition over `BoundedWindowState`.
* If `k` is already present, updates its counter in place without growing the map.
* If `k` is absent and `cost > cfg.limit`, denies immediately without scanning or allocating.
* If `k` is absent and `entries.size ≥ maxKeys`, evicts entries from expired windows at most once
  per window; if still at capacity, **fails closed** (`.deny`) so memory stays bounded by
  `maxKeys`. -/
def stepBounded {Key Win Time : Type} [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win) : Decision Time × BoundedWindowState Key Win :=
  let w := cfg.windowOf now
  let st := bstate.entries
  match st[k]? with
  | some (w', used) =>
    let cur := if w' = w then used else 0
    if cur + cost ≤ cfg.limit then
      (.allow, { bstate with entries := st.insert k (w, cur + cost) })
    else
      (.deny (cfg.windowEnd w), bstate)
  | none =>
    if cost ≤ cfg.limit then
      if st.size < maxKeys then
        (.allow, { bstate with entries := st.insert k (w, cost) })
      else if maxKeys == 0 || bstate.lastEvictWindow == some w then
        (.deny (cfg.windowEnd w), bstate)
      else
        let st1 := evictExpired w st
        if st1.size < maxKeys then
          (.allow, { entries := st1.insert k (w, cost), lastEvictWindow := none })
        else
          (.deny (cfg.windowEnd w), { entries := st1, lastEvictWindow := some w })
    else
      (.deny (cfg.windowEnd w), bstate)

/-- Kernel-verified OOM bound: `stepBounded` preserves `entries.size ≤ maxKeys` whenever it holds
initially. -/
theorem stepBounded_size_le {Key Win Time : Type}
    [BEq Key] [Hashable Key] [EquivBEq Key] [LawfulHashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win) (hsize : bstate.entries.size ≤ maxKeys) :
    (stepBounded cfg maxKeys now k cost bstate).2.entries.size ≤ maxKeys := by
  unfold stepBounded
  dsimp only
  cases hget : bstate.entries[k]? with
  | some entry =>
    dsimp only
    set cur := if entry.1 = cfg.windowOf now then entry.2 else 0
    by_cases hlim : cur + cost ≤ cfg.limit
    · simp only [hlim, ↓reduceIte]
      have hmem : k ∈ bstate.entries := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hget])
      rw [Std.HashMap.size_insert, ite_eq_left hmem]
      exact hsize
    · simp only [hlim, ↓reduceIte]
      exact hsize
  | none =>
    dsimp only
    by_cases hc : cost ≤ cfg.limit
    · simp only [hc, ↓reduceIte]
      by_cases hlt : bstate.entries.size < maxKeys
      · simp only [hlt, ↓reduceIte]
        exact Nat.le_trans Std.HashMap.size_insert_le hlt
      · simp only [hlt, ↓reduceIte]
        by_cases hskip : (maxKeys == 0 || bstate.lastEvictWindow == some (cfg.windowOf now)) = true
        · simp only [hskip, ↓reduceIte]
          exact hsize
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          set st1 := evictExpired (cfg.windowOf now) bstate.entries
          by_cases hlt1 : st1.size < maxKeys
          · simp only [hlt1, ↓reduceIte]
            exact Nat.le_trans Std.HashMap.size_insert_le hlt1
          · simp only [hlt1, ↓reduceIte]
            exact Nat.le_trans (evictExpired_size_le _ _) hsize
    · simp only [hc, ↓reduceIte]
      exact hsize

/-- `stepBounded` preserves `WithinLimit` across all branches including eviction. -/
theorem stepBounded_preserves_withinLimit {Key Win Time : Type}
    [BEq Key] [Hashable Key] [LawfulBEq Key] [LawfulHashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win)
    (hwl : WithinLimit cfg (fun x : Key ↦ bstate.entries[x]?)) :
    WithinLimit cfg (fun x : Key ↦ (stepBounded cfg maxKeys now k cost bstate).2.entries[x]?) := by
  have hInsert : ∀ {st : Std.HashMap Key (Win × Nat)} {w : Win} {u : Nat},
      WithinLimit cfg (fun x : Key ↦ st[x]?) → u ≤ cfg.limit →
      WithinLimit cfg (fun x : Key ↦ (st.insert k (w, u))[x]?) := by
    intro st w u hst hu k' w' u' hk'
    dsimp only at hk'
    rw [Std.HashMap.getElem?_insert] at hk'
    by_cases heq : (k == k') = true
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk'
      omega
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hk'
      exact hst k' w' u' hk'
  have hevict : WithinLimit cfg
      (fun x : Key ↦ (evictExpired (cfg.windowOf now) bstate.entries)[x]?) := by
    intro k' w' u' hget
    dsimp only [evictExpired] at hget
    rw [Std.HashMap.getElem?_filter] at hget
    cases hb : bstate.entries[k']? with
    | none => simp [hb] at hget
    | some e =>
      simp only [hb, Option.pfilter_eq_some_iff] at hget
      cases hget.1
      exact hwl k' w' u' hb
  unfold stepBounded
  dsimp only
  cases hget : bstate.entries[k]? with
  | some entry =>
    dsimp only
    set cur := if entry.1 = cfg.windowOf now then entry.2 else 0
    by_cases hlim : cur + cost ≤ cfg.limit
    · simp only [hlim, ↓reduceIte]; exact hInsert hwl hlim
    · simp only [hlim, ↓reduceIte]; exact hwl
  | none =>
    dsimp only
    by_cases hc : cost ≤ cfg.limit
    · simp only [hc, ↓reduceIte]
      by_cases hlt : bstate.entries.size < maxKeys
      · simp only [hlt, ↓reduceIte]; exact hInsert hwl hc
      · simp only [hlt, ↓reduceIte]
        by_cases hskip : (maxKeys == 0 || bstate.lastEvictWindow == some (cfg.windowOf now)) = true
        · simp only [hskip, ↓reduceIte]; exact hwl
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt1 : (evictExpired (cfg.windowOf now) bstate.entries).size < maxKeys
          · simp only [hlt1, ↓reduceIte]; exact hInsert hevict hc
          · simp only [hlt1, ↓reduceIte]; exact hevict
    · simp only [hc, ↓reduceIte]; exact hwl

/-- On any key already tracked in `bstate.entries`, `stepBounded` produces the exact same decision
as the pure reference `step` function. -/
theorem stepBounded_existing_fst_eq {Key Win Time : Type}
    [BEq Key] [Hashable Key] [DecidableEq Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win) {entry : Win × Nat}
    (hget : bstate.entries[k]? = some entry) :
    (stepBounded cfg maxKeys now k cost bstate).1 =
      (step cfg (fun x ↦ bstate.entries[x]?) now k cost).1 := by
  simp only [stepBounded, step, usedIn, hget]
  split <;> split <;> rfl

/-- When `bstate.entries.size < maxKeys`, `stepBounded` agrees with `step` on both decision and
resulting map contents. -/
theorem stepBounded_eq_of_lt {Key Win Time : Type}
    [BEq Key] [Hashable Key] [LawfulBEq Key] [LawfulHashable Key]
    [DecidableEq Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (maxKeys : Nat)
    (now : Time) (k : Key) (cost : Nat)
    (bstate : BoundedWindowState Key Win) (hlt : bstate.entries.size < maxKeys) :
    let (d, bs') := stepBounded cfg maxKeys now k cost bstate
    (d, fun x : Key ↦ bs'.entries[x]?) = step cfg (fun x ↦ bstate.entries[x]?) now k cost := by
  have hFun : ∀ (st : Std.HashMap Key (Win × Nat)) (v : Win × Nat),
      (fun x : Key ↦ (st.insert k v)[x]?) = fun x ↦ if x = k then some v else st[x]? := by
    intro st v; funext x
    rw [Std.HashMap.getElem?_insert]
    by_cases hkx : k = x
    · subst hkx; simp
    · simp [hkx, Ne.symm hkx]
  unfold stepBounded step usedIn
  dsimp only
  cases hget : bstate.entries[k]? with
  | some entry =>
    dsimp only
    by_cases hlim : (if entry.1 = cfg.windowOf now then entry.2 else 0) + cost ≤ cfg.limit
    · simp only [hlim, ↓reduceIte, hFun]
    · simp only [hlim, ↓reduceIte]
  | none =>
    simp only [hlt, ↓reduceIte, Nat.zero_add]
    by_cases hc : cost ≤ cfg.limit
    · simp only [hc, ↓reduceIte, hFun]
    · simp only [hc, ↓reduceIte]

/-- Default upper bound on distinct tracked keys in `concurrentFixedWindow`. -/
def defaultMaxLimiterKeys : Nat := 16384

/-- Thread-safe, bounded, evicting `IO` handler for `RateLimitE Key Retry` backed by a `Std.Mutex`
protecting a `BoundedWindowState Key Win`. Reads `clock` inside the mutex critical section so
per-key window timestamps remain nondecreasing under concurrency, delegates state updates to
`stepBounded` via `modifyGet` (preserving linear in-place mutation and `entries.size ≤ maxKeys`,
guaranteed unconditionally when initialized empty via `mkConcurrentFixedWindow`), and transforms
`(now, windowEnd)` through `toRetry`. -/
@[simps]
def concurrentFixedWindow {Key Win Time Retry : Type}
    [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (clock : IO Time)
    (toRetry : Time → Time → Retry)
    (state : Std.Mutex (BoundedWindowState Key Win))
    (maxKeys : Nat := defaultMaxLimiterKeys) :
    Handler IO (RateLimitE Key Retry) where
  toFun q := state.atomically do
    let now ← liftM clock
    let dec ← modifyGet (stepBounded cfg maxKeys now q.1 q.2)
    pure (match dec with
      | .allow => .allow
      | .deny retryAt => .deny (toRetry now retryAt))

/-- Allocate a fresh bounded, evicting mutex-protected fixed-window limiter handler in `IO`. -/
def mkConcurrentFixedWindow {Key Win Time Retry : Type}
    [BEq Key] [Hashable Key] [DecidableEq Win]
    (cfg : FixedWindowConfig Win Time) (clock : IO Time)
    (toRetry : Time → Time → Retry)
    (maxKeys : Nat := defaultMaxLimiterKeys) :
    IO (Handler IO (RateLimitE Key Retry)) := do
  let state ← Std.Mutex.new ({} : BoundedWindowState Key Win)
  pure (concurrentFixedWindow cfg clock toRetry state maxKeys)

end PolyFunServer.Throttle
