import LSpec
import PolyFunServer.Throttle.Http

/-!
# Tests for `PolyFunServer.Throttle.Http`

Exercises `HttpThrottleConfig`, `httpThrottle`, `429 Too Many Requests` JSON body and
`retry-after` headers, health-check bypass, zero application calls on denial, per-key
isolation, non-unit costs, `delaySeconds`/`delaySecondsFromMillis`, all HTTP throttle laws,
and `mkConcurrentFixedWindow`.
-/

namespace PolyFunServer.ThrottleTest.Http

open LSpec PFunctor PolyFunServer.Core PolyFunServer.Api PolyFunServer.Throttle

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

private def httpThrottleSpec : Spec :=
  describe "HTTP throttling middleware" do
    it "bypasses exempted /health requests" do
      let req : HttpRequest HttpBody := ⟨.get, ["health"], [], [], .empty, some "1.2.3.4"⟩
      let (r1, st1, c1) := runReq 5 req WindowState.empty 0
      let (r2, st2, c2) := runReq 5 req st1 c1
      let (r3, _, c3) := runReq 5 req st2 c2
      expect (r1.status.toCode == 200 && r2.status.toCode == 200 &&
        r3.status.toCode == 200 && c3 == 3)
    it "enforces limit, returns 429 with Retry-After, isolates IPs, and resets" do
      let ip1Get : HttpRequest HttpBody := ⟨.get, ["api"], [], [], .empty, some "1.2.3.4"⟩
      let ip2Post : HttpRequest HttpBody := ⟨.post, ["api"], [], [], .empty, some "5.6.7.8"⟩
      let (r1, st1, c1) := runReq 5 ip1Get WindowState.empty 0
      let (r2, st2, c2) := runReq 6 ip1Get st1 c1
      let (r3, st3, c3) := runReq 7 ip1Get st2 c2
      let (r4, st4, c4) := runReq 7 ip2Post st3 c3
      let (r5, st5, c5) := runReq 8 ip2Post st4 c4
      let (r6, _, c6) := runReq 10 ip1Get st5 c5
      let okBody := match r3.body with
        | .json j =>
          j.getObjValAs? String "code" == .ok "too_many_requests" &&
          j.getObjValAs? String "message" == .ok "slow down"
        | _ => false
      expect (r1.status.toCode == 200 && c1 == 1 && r2.status.toCode == 200 && c2 == 2 &&
        r3.status.toCode == 429 && c3 == 2 &&
        lookupHeader r3.headers "retry-after" == some "3" && okBody &&
        r4.status.toCode == 200 && c4 == 3 && r5.status.toCode == 429 && c5 == 3 &&
        lookupHeader r5.headers "retry-after" == some "2" && r6.status.toCode == 200 && c6 == 4)

private def clientIpSpec : Spec :=
  describe "delaySecondsFromMillis and extractClientIp" do
    it "computes ceiling delay seconds and parses valid/invalid client addresses" do
      shouldBe (delaySecondsFromMillis 1000 1000) 0
      shouldBe (delaySecondsFromMillis 1000 1001) 1
      shouldBe (delaySecondsFromMillis 1000 2000) 1
      shouldBe (delaySecondsFromMillis 1000 2001) 2
      let goodCases : List (Option String × String) :=
        [ (some "127.0.0.1:54321", "127.0.0.1"), (some "127.0.0.1", "127.0.0.1")
        , (some "[::1]:54321", "::1"), (some "::1", "::1")
        , (some "[2001:0DB8::0001]:443", "2001:db8::1")
        , (some "127.0.0.1:65535", "127.0.0.1"), (some "[::1]", "::1") ]
      for (inp, exp) in goodCases do
        shouldBe (extractClientIp inp) exp
      let badCases : List (Option String) :=
        [ none, some "", some ":54321", some "[]:1234", some "[::1", some "[::1]junk"
        , some "127.0.0.1:abc", some "127.0.0.1:99999", some "[127.0.0.1]:80"
        , some "not:an:ip:junk", some "127.0.0.1:", some "[::1]:", some "[::1]:99999"
        , some "[::1]:abc", some "127.0.0.1:65536", some "[::1]]", some "   " ]
      for inp in badCases do
        shouldBe (extractClientIp inp) "unknown"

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

private def policySpec : Spec :=
  describe "HttpThrottleConfig.perIp and ThrottlePolicy.perIp" do
    it "extracts IP keys, honors exemptions and cost, and clamps retry-after" do
      let cfg := HttpThrottleConfig.perIp
        (exempt := fun r ↦ r.path == ["ping"])
        (cost := fun r ↦ if r.method == .post then 3 else 1)
        (message := "throttled")
      let ping : HttpRequest HttpBody := ⟨.get, ["ping"], [], [], .empty, some "127.0.0.1:1234"⟩
      let post : HttpRequest HttpBody := ⟨.post, ["api"], [], [], .empty, some "[::1]:54321"⟩
      let noAddr : HttpRequest HttpBody := ⟨.get, ["api"], [], [], .empty, none⟩
      let badAddr : HttpRequest HttpBody := ⟨.get, ["api"], [], [], .empty, some "[::1]junk"⟩
      let pol := ThrottlePolicy.perIp 10 60000
      expect (cfg.key ping == none && cfg.key post == some "::1" && cfg.cost post == 3 &&
        cfg.key noAddr == some "unknown" && cfg.key badAddr == some "unknown" &&
        cfg.retryAfterHeader 0 == "1" && cfg.retryAfterHeader 5 == "5" &&
        cfg.message == "throttled" && pol.window.limit == 10 && pol.window.windowEnd 0 == 60000)

open PolyFunServer.Schema PolyFunServer.Http
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

private structure Todo where
  id : Nat
  title : NonEmptyString
  deriving DecidableEq, Repr, Wire

private inductive TodoErr where
  | notFound
  deriving DecidableEq, Repr, Wire, HttpError

private routes TodoApi where
  health : GET "health" => PlainText | noRateLimit
  list   : GET "todos" => Array Todo
  create : POST "todos" [Body NonEmptyString] => Created Todo | tag "write"
  delete : DELETE "todos" / :id : Nat => Except TodoErr NoContent | rateCost 3

private def mkTodoBase : HttpApp :=
  let item : Todo := ⟨1, ⟨"buy milk", by decide⟩⟩
  HttpApp.ofRoutes TodoApi
    { health := pure "ok", list := pure #[item]
      create := fun t ↦ pure ⟨1, t⟩, delete := fun _ ↦ pure (.ok ()) }

private def withRateLimitSpec : Spec :=
  describe "HttpApp.withRateLimit (HasRateMatcher)" do
    it "honors inline noRateLimit, tag costs, rateCost, and withRateLimitFor on TodoApi" do
      let cfg : RateLimitConfig := { rateLimitPerWindow := 4, rateLimitWindowMs := 10000 }
      let app := mkTodoBase.withRateLimit cfg (tagCosts := [("write", some 2)]) (clock := pure 100)
      let cli ← TodoApi.testClient app
      match NonEmptyString.ofString? "buy milk" with
      | none => fail "non-empty literal failed"
      | some title =>
        for _ in [0:6] do
          expect ((← cli.health) matches .ok ⟨"ok"⟩)
        expect ((← cli.create title) matches .ok _)   -- used 2 / 4
        expect ((← cli.delete 1) matches .error (.rateLimited _)) -- 2 + 3 > 4
        expect ((← cli.create title) matches .ok _)   -- used 4 / 4
        expect ((← cli.create title) matches .error (.rateLimited _)) -- 4 + 2 > 4
        let appFor := mkTodoBase.withRateLimitFor TodoApi.verified
          { rateLimitPerWindow := 2, rateLimitWindowMs := 10000 } (clock := pure 100)
        let cliFor ← TodoApi.testClient appFor
        expect ((← cliFor.delete 1) matches .error (.rateLimited _))

/-- `LSpec` suite for `PolyFunServer.Throttle.Http`. -/
def spec : Spec :=
  describe "Throttle.Http" do
    httpThrottleSpec
    clientIpSpec
    policySpec
    withRateLimitSpec

/-- Typecheck `ThrottlePolicy.wrap` instantiation in `IO` with millisecond clock. -/
def wrapWithPolicy (clockMs : IO Nat) (inner : Handler IO (HttpWire HttpBody)) :
    IO (Handler IO (HttpWire HttpBody)) :=
  (ThrottlePolicy.perIp 2 10).wrap clockMs inner

end PolyFunServer.ThrottleTest.Http
