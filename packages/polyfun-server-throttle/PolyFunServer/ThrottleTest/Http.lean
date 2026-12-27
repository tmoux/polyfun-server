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
  extractClientIp (some "[::1") == "unknown"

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

-- 5. Bounded/evicting `stepBounded` tests: fail closed at `maxKeys`, evict expired windows once
--    per window, partial eviction, `maxKeys = 0`, `cost > limit`, and existing expired key reset.
#guard
  let m0 : BoundedWindowState String Nat := {}
  let (d1, m1) := stepBounded testWindowCfg 2 1 "a" 1 m0
  let (d2, m2) := stepBounded testWindowCfg 2 1 "b" 1 m1
  -- Saturated in window 0: new key "c" triggers eviction once, fails closed, sets lastEvictWindow.
  let (d3, m3) := stepBounded testWindowCfg 2 1 "c" 1 m2
  -- Second flood key "d" skips eviction scan because lastEvictWindow = some 0.
  let (d3b, m3b) := stepBounded testWindowCfg 2 1 "d" 1 m3
  -- Existing key "a" still allowed within its quota (now 2/2).
  let (d4, m4) := stepBounded testWindowCfg 2 1 "a" 1 m3b
  -- Advance to window 1 (t = 10): existing key "a" resets in place without evicting "b".
  let (d5, m5) := stepBounded testWindowCfg 2 10 "a" 1 m4
  -- New key "c" in window 1 partially evicts expired "b", preserving active "a", and is admitted.
  let (d6, m6) := stepBounded testWindowCfg 2 10 "c" 1 m5
  -- cost > limit denied without inserting or evicting.
  let (d7, m7) := stepBounded testWindowCfg 2 10 "z" 99 m6
  -- maxKeys = 0 denies even cost = 0 cleanly.
  let (d8, m8) := stepBounded testWindowCfg 0 10 "x" 0 {}
  (d1 matches .allow) && (d2 matches .allow) &&
  (d3 matches .deny 10) && m3.entries.size == 2 && m3.lastEvictWindow == some 0 &&
  (d3b matches .deny 10) && m3b.entries.size == 2 && m3b.lastEvictWindow == some 0 &&
  (d4 matches .allow) && m4.entries.size == 2 &&
  (d5 matches .allow) && m5.entries.size == 2 && m5.entries["a"]? == some (1, 1) &&
  (d6 matches .allow) && m6.entries.size == 2 && m6.lastEvictWindow.isNone &&
  m6.entries["a"]? == some (1, 1) && m6.entries["b"]?.isNone &&
  m6.entries["c"]? == some (1, 1) &&
  (d7 matches .deny 20) && m7.entries.size == 2 &&
  (d8 matches .deny 20) && m8.entries.isEmpty

example (maxKeys now cost : Nat) (k : String) (st : BoundedWindowState String Nat)
    (hsize : st.entries.size ≤ maxKeys) :
    (stepBounded testWindowCfg maxKeys now k cost st).2.entries.size ≤ maxKeys :=
  stepBounded_size_le testWindowCfg maxKeys now k cost st hsize

example (maxKeys now cost : Nat) (k : String) (st : BoundedWindowState String Nat)
    (hwl : WithinLimit testWindowCfg (fun x : String ↦ st.entries[x]?)) :
    WithinLimit testWindowCfg
      (fun x : String ↦ (stepBounded testWindowCfg maxKeys now k cost st).2.entries[x]?) :=
  stepBounded_preserves_withinLimit testWindowCfg maxKeys now k cost st hwl

example (maxKeys now cost : Nat) (k : String) (st : BoundedWindowState String Nat)
    (hlt : st.entries.size < maxKeys) :
    let (d, st') := stepBounded testWindowCfg maxKeys now k cost st
    (d, fun x : String ↦ st'.entries[x]?) =
      step testWindowCfg (fun x : String ↦ st.entries[x]?) now k cost :=
  stepBounded_eq_of_lt testWindowCfg maxKeys now k cost st hlt

-- 6. Typecheck `mkConcurrentFixedWindow` instantiation in `IO` with millisecond clock.
def makeConcurrentLimiter (clockMs : IO Nat) : IO (Handler IO (RateLimitE String Nat)) :=
  mkConcurrentFixedWindow testWindowCfg clockMs delaySecondsFromMillis (maxKeys := 4096)

end PolyFunServer.ThrottleTest.Http
