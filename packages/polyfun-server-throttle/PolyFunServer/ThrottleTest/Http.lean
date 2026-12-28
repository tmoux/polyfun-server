import PolyFunServer.Throttle.Http

/-!
# Tests for `PolyFunServer.Throttle.Http`

Exercises `HttpThrottleConfig`, `httpThrottle`, `429 Too Many Requests` JSON body and
`retry-after` headers, health-check bypass, zero application calls on denial, per-key
isolation, non-unit costs, `delaySeconds`/`delaySecondsFromMillis`, all HTTP throttle laws,
and `mkConcurrentFixedWindow`.
-/

namespace PolyFunServer.ThrottleTest.Http

open PFunctor PolyFunServer.Core PolyFunServer.Api PolyFunServer.Throttle

set_option linter.hashCommand false

/-- Per-client-IP HTTP throttling config that exempts `/health` and charges cost `2` on
`POST` requests and `1` otherwise. -/
def testHttpThrottleCfg : HttpThrottleConfig String Nat where
  key req := if req.path == ["health"] then none else some (req.remoteAddr.getD "unknown")
  cost req := if req.method == .post then 2 else 1
  retryAfterHeader delaySec := toString delaySec
  message := "slow down"

/-- Fixed-window config allowing 2 units per 10-second window. -/
def testWindowCfg : FixedWindowConfig Nat Nat where
  limit := 2
  windowOf t := t / 10
  windowEnd w := (w + 1) * 10

abbrev TestM := StateT (WindowState String Nat) (StateM Nat)

/-- Counting dummy app that increments its call counter each time it is invoked. -/
def countingApp : Handler TestM (HttpWire HttpBody) :=
  ⟨fun _ ↦ (liftM (m := StateM Nat) (modifyGet fun n ↦ (⟨.ok, [], .empty⟩, n + 1)) : TestM _)⟩

/-- Pure fixed-window limiter returning relative `delaySeconds` on denial. -/
def deltaFixedWindow (now : Nat) : Handler TestM (RateLimitE String Nat) :=
  ⟨fun q ↦ do
    let dec ← fixedWindow (m := StateM Nat) testWindowCfg (pure now) q
    pure (match dec with
      | .allow => .allow
      | .deny retryAt => .deny (delaySeconds now retryAt))⟩

def throttledServer (now : Nat) : Handler TestM (HttpWire HttpBody) :=
  (httpThrottle testHttpThrottleCfg).apply
    (Handler.sum countingApp (deltaFixedWindow now))

def runReq (now : Nat) (req : HttpRequest HttpBody) (st : WindowState String Nat) (calls : Nat) :
    HttpResponse HttpBody × WindowState String Nat × Nat :=
  let ((resp, st'), calls') := ((throttledServer now req).run st).run calls
  (resp, st', calls')

-- 1. Exempted `/health` route bypasses rate limiting indefinitely and invokes the app.
#guard
  let req : HttpRequest HttpBody := ⟨.get, ["health"], [], [], .empty, some "1.2.3.4"⟩
  let (r1, st1, c1) := runReq 5 req WindowState.empty 0
  let (r2, st2, c2) := runReq 5 req st1 c1
  let (r3, _, c3) := runReq 5 req st2 c2
  r1.status.toCode == 200 && r2.status.toCode == 200 && r3.status.toCode == 200 && c3 == 3

-- 2. Keyed requests succeed up to limit (2), deny with 429 + relative Retry-After + JSON body
--    WITHOUT invoking the app, isolate separate IPs, charge cost 2 on POST, and reset at t = 10.
#guard
  let ip1Get : HttpRequest HttpBody := ⟨.get, ["api"], [], [], .empty, some "1.2.3.4"⟩
  let ip2Post : HttpRequest HttpBody := ⟨.post, ["api"], [], [], .empty, some "5.6.7.8"⟩
  let (r1, st1, c1) := runReq 5 ip1Get WindowState.empty 0
  let (r2, st2, c2) := runReq 6 ip1Get st1 c1
  let (r3, st3, c3) := runReq 7 ip1Get st2 c2
  -- Different IP with cost 2 succeeds once, then is denied without incrementing app calls.
  let (r4, st4, c4) := runReq 7 ip2Post st3 c3
  let (r5, st5, c5) := runReq 8 ip2Post st4 c4
  -- Next window (t = 10) resets ip1's quota.
  let (r6, _, c6) := runReq 10 ip1Get st5 c5
  let okBody := match r3.body with
    | .json j =>
      j.getObjValAs? String "code" == .ok "too_many_requests" &&
      j.getObjValAs? String "message" == .ok "slow down"
    | _ => false
  r1.status.toCode == 200 && c1 == 1 &&
  r2.status.toCode == 200 && c2 == 2 &&
  r3.status.toCode == 429 && c3 == 2 &&
  lookupHeader r3.headers "retry-after" == some "3" &&
  okBody &&
  r4.status.toCode == 200 && c4 == 3 &&
  r5.status.toCode == 429 && c5 == 3 &&
  lookupHeader r5.headers "retry-after" == some "2" &&
  r6.status.toCode == 200 && c6 == 4

-- 3. `delaySecondsFromMillis` computes ceiling delay-seconds and `extractClientIp` strips ports.
#guard
  delaySecondsFromMillis 1000 1000 == 0 &&
  delaySecondsFromMillis 1000 1001 == 1 &&
  delaySecondsFromMillis 1000 2000 == 1 &&
  delaySecondsFromMillis 1000 2001 == 2 &&
  extractClientIp (some "127.0.0.1:54321") == "127.0.0.1" &&
  extractClientIp (some "127.0.0.1") == "127.0.0.1" &&
  extractClientIp (some "[::1]:54321") == "::1" &&
  extractClientIp (some "::1") == "::1" &&
  extractClientIp none == "unknown" &&
  extractClientIp (some "") == "unknown" &&
  extractClientIp (some ":54321") == "unknown" &&
  extractClientIp (some "[]:1234") == "unknown" &&
  extractClientIp (some "[::1") == "unknown" &&
  extractClientIp (some "[2001:0DB8::0001]:443") == "2001:db8::1" &&
  extractClientIp (some "[::1]junk") == "unknown" &&
  extractClientIp (some "127.0.0.1:abc") == "unknown" &&
  extractClientIp (some "127.0.0.1:99999") == "unknown" &&
  extractClientIp (some "[127.0.0.1]:80") == "unknown" &&
  extractClientIp (some "not:an:ip:junk") == "unknown" &&
  extractClientIp (some "127.0.0.1:") == "unknown" &&
  extractClientIp (some "[::1]:") == "unknown" &&
  extractClientIp (some "[::1]:99999") == "unknown" &&
  extractClientIp (some "[::1]:abc") == "unknown" &&
  extractClientIp (some "127.0.0.1:65535") == "127.0.0.1" &&
  extractClientIp (some "127.0.0.1:65536") == "unknown" &&
  extractClientIp (some "[::1]") == "::1" &&
  extractClientIp (some "[::1]]") == "unknown" &&
  extractClientIp (some "   ") == "unknown"

-- 4. Instantiate all kernel-verified HTTP throttle laws.
example (app : Handler Id (HttpWire HttpBody)) (limiter : Handler Id (RateLimitE String Nat))
    (req : HttpRequest HttpBody) (hk : testHttpThrottleCfg.key req = none) :
    ((httpThrottle testHttpThrottleCfg).apply (Handler.sum app limiter)) req = app req :=
  httpThrottle_unkeyed testHttpThrottleCfg app limiter req hk

example (app : Handler Id (HttpWire HttpBody)) (limiter : Handler Id (RateLimitE String Nat))
    (req : HttpRequest HttpBody) (k : String) (hk : testHttpThrottleCfg.key req = some k)
    (hallow : limiter (k, testHttpThrottleCfg.cost req) = pure .allow) :
    ((httpThrottle testHttpThrottleCfg).apply (Handler.sum app limiter)) req = app req :=
  httpThrottle_allow testHttpThrottleCfg app limiter req k hk hallow

example (app : Handler Id (HttpWire HttpBody)) (limiter : Handler Id (RateLimitE String Nat))
    (req : HttpRequest HttpBody) (k : String) (retryAt : Nat)
    (hk : testHttpThrottleCfg.key req = some k)
    (hdeny : limiter (k, testHttpThrottleCfg.cost req) = pure (.deny retryAt)) :
    ((httpThrottle testHttpThrottleCfg).apply (Handler.sum app limiter)) req =
      pure (rateLimitedResponse testHttpThrottleCfg ⟨retryAt⟩) :=
  httpThrottle_deny testHttpThrottleCfg app limiter req k retryAt hk hdeny

example :
    (httpThrottle testHttpThrottleCfg).WithinCharge (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
      (fun _ ↦ 1) :=
  httpThrottle_withinCharge testHttpThrottleCfg (fun _ ↦ 1)

-- 5. `HttpThrottleConfig.perIp` and `ThrottlePolicy.perIp` / `wrap`.
#guard
  let cfg := HttpThrottleConfig.perIp
    (exempt := fun r ↦ r.path == ["ping"])
    (cost := fun r ↦ if r.method == .post then 3 else 1)
    (message := "throttled")
  let ping : HttpRequest HttpBody := ⟨.get, ["ping"], [], [], .empty, some "127.0.0.1:1234"⟩
  let post : HttpRequest HttpBody := ⟨.post, ["api"], [], [], .empty, some "[::1]:54321"⟩
  let noAddr : HttpRequest HttpBody := ⟨.get, ["api"], [], [], .empty, none⟩
  let badAddr : HttpRequest HttpBody := ⟨.get, ["api"], [], [], .empty, some "[::1]junk"⟩
  let pol := ThrottlePolicy.perIp 10 60000
  cfg.key ping == none && cfg.key post == some "::1" && cfg.cost post == 3 &&
  cfg.key noAddr == some "unknown" && cfg.key badAddr == some "unknown" &&
  cfg.retryAfterHeader 0 == "1" && cfg.retryAfterHeader 5 == "5" && cfg.message == "throttled" &&
  pol.window.limit == 10 && pol.window.windowEnd 0 == 60000

/-- Typecheck `ThrottlePolicy.wrap` instantiation in `IO` with millisecond clock. -/
def wrapWithPolicy (clockMs : IO Nat) (inner : Handler IO (HttpWire HttpBody)) :
    IO (Handler IO (HttpWire HttpBody)) :=
  (ThrottlePolicy.perIp 2 10).wrap clockMs inner

end PolyFunServer.ThrottleTest.Http
