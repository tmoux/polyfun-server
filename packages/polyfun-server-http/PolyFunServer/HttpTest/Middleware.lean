import LSpec
import PolyFunServer.Http

/-!
# Unit and live TCP tests for `PolyFunServer.Http.Middleware` and `Observability`

Covers CORS preflight / credentials safety (including `Origin: *`) / duplicate `Origin` /
`Vary` propagation, defensive security headers, right-to-left trusted-proxy `X-Forwarded-For`
extraction (IPv4, IPv6, port stripping, spoofed-header rejection, `maxHops`), pluggable
compression hook (multi-header `Accept-Encoding`, duplicate `q=0`, `no-transform`,
`Content-Length` stripping), structured logging with `X-Request-Id` and exception logging,
`ServerMetrics`, `withConcurrencyCap`, `withBoundedRequestTimeout`, and
`withRequestTimeout` using deterministic `IO.Promise` latches instead of sleeps.
-/

namespace PolyFunServer.HttpTest

open LSpec PFunctor PolyFunServer.Api PolyFunServer.Http

/-- Assert equality in `IO` tests with a descriptive error message. -/
def checkEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"[{label}] expected {repr expected}, got {repr actual}")

/-- Poll `cond` using a 1ms libuv timer until it holds or `maxPolls` attempts elapse. -/
def waitUntil (label : String) (cond : IO Bool) (maxPolls : Nat := 2000) : IO Unit := do
  for _ in [0:maxPolls] do
    if ← cond then return ()
    let timer ← Std.Internal.UV.Timer.mk 1 false
    try
      let prom ← timer.next
      let _ ← IO.wait prom.result?
    finally
      try timer.stop catch _ => pure ()
  throw (IO.userError s!"[{label}] condition did not become true within {maxPolls} polls")

private def ioCase (label : String) (act : IO Unit) : Spec :=
  it label do
    match ← liftM (m := IO) act.toBaseIO with
    | .ok () => pure ()
    | .error err => fail (toString err)

private def testCompressor : ResponseCompressor where
  encoding := "fakezip"
  minBytes := 4
  compress bs := if bs.size ≥ 4 then some (ByteArray.mk #[0xF0, 0x9F]) else none

private def makeEchoHandler (slowGate? : Option (IO.Promise Unit) := none) :
    Handler IO (HttpWire HttpBody) :=
  ⟨fun req ↦ do
    if req.path == ["slow"] then
      if let some gate := slowGate? then
        let _ ← IO.wait gate.result?
      pure ⟨.ok, [], .raw "text/plain" "slow-done".toUTF8⟩
    else if req.path == ["fail"] then
      throw (IO.userError "boom")
    else
      let ip := req.remoteAddr.getD "none"
      pure ⟨.ok, [("x-frame-options", "SAMEORIGIN"), ("content-length", "22")],
        .raw "text/plain" s!"ip={ip};body=0123456789".toUTF8⟩⟩

private def testCorsCfg : CorsConfig :=
  { allowedOrigins := ["https://app.example"]
    allowCredentials := true
    allowedMethods := [.get, .post]
    allowedHeaders := ["content-type", "authorization"]
    exposedHeaders := ["x-request-id"]
    maxAgeSeconds := some 600 }

private def verifyCorsPreflight (corsH : Handler IO (HttpWire HttpBody))
    (corsCalls : IO.Ref Nat) : IO Unit := do
  let pfResp ← corsH ⟨.options, ["items"], [],
    [("origin", "https://app.example"), ("access-control-request-method", "POST")], .empty, none⟩
  checkEq "CORS preflight status" pfResp.status.toCode 204
  checkEq "CORS preflight ACAO" (lookupHeader pfResp.headers "access-control-allow-origin")
    (some "https://app.example")
  checkEq "CORS preflight creds"
    (lookupHeader pfResp.headers "access-control-allow-credentials") (some "true")
  checkEq "CORS preflight max-age"
    (lookupHeader pfResp.headers "access-control-max-age") (some "600")
  checkEq "CORS preflight short-circuits handler" (← corsCalls.get) 0
  let varyExpected := some "Origin, Access-Control-Request-Method, Access-Control-Request-Headers"
  let badPfResp ← corsH ⟨.options, ["items"], [],
    [("origin", "https://evil.example"), ("access-control-request-method", "POST")], .empty, none⟩
  checkEq "CORS disallowed preflight status" badPfResp.status.toCode 403
  checkEq "CORS disallowed preflight Vary" (lookupHeader badPfResp.headers "vary") varyExpected
  let dupOriginResp ← corsH ⟨.options, ["items"], [],
    [("origin", "https://app.example"), ("origin", "https://evil.example"),
     ("access-control-request-method", "POST")], .empty, none⟩
  checkEq "CORS duplicate Origin preflight rejected" dupOriginResp.status.toCode 403
  let badMethodResp ← corsH ⟨.options, ["items"], [],
    [("origin", "https://app.example"), ("access-control-request-method", "DELETE")],
    .empty, none⟩
  checkEq "CORS disallowed method preflight rejected" badMethodResp.status.toCode 403
  checkEq "CORS disallowed method Vary" (lookupHeader badMethodResp.headers "vary") varyExpected
  let dupMethodResp ← corsH ⟨.options, ["items"], [],
    [("origin", "https://app.example"), ("access-control-request-method", "GET"),
     ("access-control-request-method", "DELETE")], .empty, none⟩
  checkEq "CORS duplicate method preflight rejected" dupMethodResp.status.toCode 403

private def verifyCorsNormal : IO Unit := do
  let echoH := makeEchoHandler
  let corsCalls ← IO.mkRef 0
  let countedEcho : Handler IO (HttpWire HttpBody) :=
    ⟨fun req ↦ do corsCalls.modify (· + 1); echoH req⟩
  let corsH := (corsMiddleware testCorsCfg).wrap countedEcho
  verifyCorsPreflight corsH corsCalls
  let starCredCfg : CorsConfig := { allowedOrigins := ["*"], allowCredentials := true }
  checkEq "CORS wildcard + credentials rejected (named origin)"
    (starCredCfg.resolveOrigin "https://any.example") none
  checkEq "CORS wildcard + credentials rejected (Origin: *)"
    (starCredCfg.resolveOrigin "*") none
  let okResp ← corsH ⟨.get, ["items"], [], [("origin", "https://app.example")], .empty, none⟩
  checkEq "CORS normal ACAO" (lookupHeader okResp.headers "access-control-allow-origin")
    (some "https://app.example")
  checkEq "CORS normal expose" (lookupHeader okResp.headers "access-control-expose-headers")
    (some "x-request-id")
  checkEq "CORS normal Vary" (lookupHeader okResp.headers "vary") (some "Origin")
  let noOrigResp ← corsH ⟨.get, ["items"], [], [], .empty, none⟩
  checkEq "CORS missing Origin still emits Vary" (lookupHeader noOrigResp.headers "vary")
    (some "Origin")

private def verifySecurityAndProxy : IO Unit := do
  let echoH := makeEchoHandler
  let secH := (securityHeadersMiddleware
    { hsts := some "max-age=31536000", contentSecurityPolicy := some "default-src 'none'" }).wrap
    echoH
  let secResp ← secH ⟨.get, [], [], [], .empty, none⟩
  checkEq "nosniff added" (lookupHeader secResp.headers "x-content-type-options") (some "nosniff")
  checkEq "existing x-frame-options preserved" (lookupHeader secResp.headers "x-frame-options")
    (some "SAMEORIGIN")
  checkEq "referrer-policy added" (lookupHeader secResp.headers "referrer-policy")
    (some "no-referrer")
  checkEq "CSP added" (lookupHeader secResp.headers "content-security-policy")
    (some "default-src 'none'")
  checkEq "HSTS added" (lookupHeader secResp.headers "strict-transport-security")
    (some "max-age=31536000")
  let proxyCfg : TrustedProxyConfig :=
    { trustedProxies := ["10.0.0.1", "10.0.0.2", "2001:0DB8::0001"] }
  let proxyH := (trustedProxyMiddleware proxyCfg).wrap echoH
  let trustedReq : HttpRequest HttpBody :=
    ⟨.get, [], [],
      [("x-forwarded-for", "9.9.9.9, 203.0.113.7:51234, [2001:db8::1]:8080"),
       ("x-forwarded-for", "10.0.0.2:443")], .empty, some "10.0.0.1:44321"⟩
  checkEq "trusted proxy selects rightmost untrusted IP" (← proxyH trustedReq).body
    (.raw "text/plain" "ip=203.0.113.7;body=0123456789".toUTF8)
  let untrustedReq : HttpRequest HttpBody :=
    ⟨.get, [], [], [("x-forwarded-for", "1.2.3.4")], .empty, some "198.51.100.5:12345"⟩
  checkEq "untrusted peer ignores XFF" (← proxyH untrustedReq).body
    (.raw "text/plain" "ip=198.51.100.5;body=0123456789".toUTF8)
  checkEq "parseCanonicalHostIp? rejects malformed" (parseCanonicalHostIp? "[::1]junk") none
  checkEq "parseCanonicalHostIp? rejects bad port" (parseCanonicalHostIp? "127.0.0.1:abc") none
  checkEq "parseCanonicalHostIp? rejects huge port" (parseCanonicalHostIp? "127.0.0.1:99999") none
  checkEq "parseCanonicalHostIp? rejects bracket v4" (parseCanonicalHostIp? "[127.0.0.1]:80") none
  checkEq "parseCanonicalHostIp? rejects bad v6" (parseCanonicalHostIp? "not:an:ip:junk") none
  checkEq "parseCanonicalHostIp? canonicalizes v6" (parseCanonicalHostIp? "[2001:0DB8::0001]:443")
    (some "2001:db8::1")

private def verifyCompression : IO Unit := do
  let echoH := makeEchoHandler
  let compH := (compressionMiddleware testCompressor).wrap echoH
  let compResp ← compH
    ⟨.get, [], [], [("accept-encoding", "gzip"), ("accept-encoding", "fakezip;q=0.5")],
      .empty, none⟩
  checkEq "compressed content-encoding" (lookupHeader compResp.headers "content-encoding")
    (some "fakezip")
  checkEq "compressed vary" (lookupHeader compResp.headers "vary") (some "Accept-Encoding")
  checkEq "compressed strips Content-Length" (lookupHeader compResp.headers "content-length") none
  checkEq "compressed body" compResp.body (.raw "text/plain" (ByteArray.mk #[0xF0, 0x9F]))
  let headCompResp ← compH ⟨.head, [], [], [("accept-encoding", "fakezip")], .empty, none⟩
  checkEq "HEAD skips compression" (lookupHeader headCompResp.headers "content-encoding") none
  let etagResp := compressResponse testCompressor true
    ⟨.ok, [("etag", "\"abc\"")], .raw "text/plain" "0123456789".toUTF8⟩
  checkEq "strong ETag weakened on compress" (lookupHeader etagResp.headers "etag")
    (some "W/\"abc\"")
  let weakEtagResp := compressResponse testCompressor true
    ⟨.ok, [("etag", "W/\"abc\"")], .raw "text/plain" "0123456789".toUTF8⟩
  checkEq "weak ETag preserved on compress" (lookupHeader weakEtagResp.headers "etag")
    (some "W/\"abc\"")
  let emptyEtagResp := compressResponse testCompressor true
    ⟨.ok, [("etag", "")], .raw "text/plain" "0123456789".toUTF8⟩
  checkEq "empty ETag unchanged on compress" (lookupHeader emptyEtagResp.headers "etag") (some "")
  let dupZeroResp ← compH
    ⟨.get, [], [], [("accept-encoding", "fakezip;q=1, fakezip;q=0")], .empty, none⟩
  checkEq "duplicate q=0 denies compression" (lookupHeader dupZeroResp.headers "content-encoding")
    none
  checkEq "malformed explicit q blocks wildcard fallback"
    (acceptsEncoding ["fakezip;q=bad, *;q=1"] "fakezip") false
  let noTransResp := compressResponse testCompressor true
    ⟨.ok, [("cache-control", "public, no-transform")], .raw "text/plain" "0123456789".toUTF8⟩
  checkEq "no-transform skips compression" (lookupHeader noTransResp.headers "content-encoding")
    none

private def verifyLoggingAndMetrics : IO Unit := do
  let echoH := makeEchoHandler
  let logs ← IO.mkRef ([] : List RequestLogEvent)
  let logH ← withRequestLogging echoH fun ev ↦ logs.modify (ev :: ·)
  let lr1 ← logH ⟨.get, ["a"], [], [("x-request-id", "trace-42")], .empty, some "127.0.0.1:99"⟩
  checkEq "valid X-Request-Id echoed" (lookupHeader lr1.headers "x-request-id") (some "trace-42")
  let lr2 ← logH ⟨.get, ["b"], [], [("x-request-id", "bad id\r\n")], .empty, none⟩
  checkEq "invalid X-Request-Id replaced" (lookupHeader lr2.headers "x-request-id") (some "req-1")
  let _ ← try let _ ← logH ⟨.get, ["fail"], [], [], .empty, none⟩; pure () catch _ => pure ()
  let recorded ← logs.get
  checkEq "three log events emitted (including throw)" recorded.length 3
  checkEq "throwing request logged with status 500" (recorded.head?.map (·.status)) (some 500)
  let pureSrv : PFunctor.Handler Id (HttpWire HttpBody) :=
    ⟨fun _ ↦ (⟨.ok, [], .empty⟩ : Id (HttpResponse HttpBody))⟩
  let (trResp, trLog) :=
    (withRequestLogTrace pureSrv (fun _ ↦ "t-1") ⟨.get, ["p"], [], [], .empty, none⟩).run
  checkEq "withRequestLogTrace preserves status" trResp.status.toCode 200
  checkEq "withRequestLogTrace emits 1 event" trLog.length 1
  let metrics ← ServerMetrics.new
  let metH := withMetrics echoH metrics
  let _ ← metH ⟨.get, [], [], [], .empty, none⟩
  let _ ← try let _ ← metH ⟨.get, ["fail"], [], [], .empty, none⟩; pure () catch _ => pure ()
  let snap ← metrics.snapshot
  checkEq "metrics totalRequests" snap.totalRequests 2
  checkEq "metrics status2xx" snap.status2xx 1
  checkEq "metrics status5xx" snap.status5xx 1
  checkEq "metrics inFlight" snap.inFlight 0

private def verifyAdmissionCap : IO Unit := do
  let entered ← IO.Promise.new (α := Unit)
  let release ← IO.Promise.new (α := Unit)
  let gatedH : Handler IO (HttpWire HttpBody) :=
    ⟨fun _ ↦ do
      entered.resolve ()
      let _ ← IO.wait release.result?
      pure ⟨.ok, [], .empty⟩⟩
  let capH ← withConcurrencyCap gatedH 1 2
  let t1 ← IO.asTask (capH ⟨.get, [], [], [], .empty, none⟩)
  try
    let _ ← IO.wait entered.result?
    let busyResp ← capH ⟨.get, [], [], [], .empty, none⟩
    checkEq "concurrency cap 503" busyResp.status.toCode 503
    checkEq "concurrency cap Retry-After" (lookupHeader busyResp.headers "retry-after") (some "2")
  catch err =>
    release.resolve ()
    let _ ← IO.wait t1
    throw err
  release.resolve ()
  match ← IO.wait t1 with
  | .ok resp => checkEq "first request completed" resp.status.toCode 200
  | .error e => throw e

private def verifyTimeouts : IO Unit := do
  let zeroCalls ← IO.mkRef 0
  let zeroH : Handler IO (HttpWire HttpBody) :=
    ⟨fun _ ↦ do zeroCalls.modify (· + 1); pure ⟨.ok, [], .empty⟩⟩
  let zeroToResp ← (withRequestTimeout zeroH 0) ⟨.get, [], [], [], .empty, none⟩
  checkEq "timeoutMs=0 returns 504" zeroToResp.status.toCode 504
  checkEq "timeoutMs=0 does not invoke handler" (← zeroCalls.get) 0
  let bigToResp ← (withRequestTimeout zeroH (2 ^ 32)) ⟨.get, [], [], [], .empty, none⟩
  checkEq "timeoutMs=2^32 does not wrap to 0ms" bigToResp.status.toCode 200
  let gate1 ← IO.Promise.new (α := Unit)
  let toH := withRequestTimeout (makeEchoHandler (some gate1)) 40
  checkEq "fast request 200" (← toH ⟨.get, [], [], [], .empty, none⟩).status.toCode 200
  try checkEq "slow request 504" (← toH ⟨.get, ["slow"], [], [], .empty, none⟩).status.toCode 504
  finally gate1.resolve ()
  let gate2 ← IO.Promise.new (α := Unit)
  let boundedH ← withBoundedRequestTimeout (makeEchoHandler (some gate2)) 1 40 3
  try
    checkEq "bounded slow request 504"
      (← boundedH ⟨.get, ["slow"], [], [], .empty, none⟩).status.toCode 504
    checkEq "timed-out thread still holds concurrency slot (503)"
      (← boundedH ⟨.get, [], [], [], .empty, none⟩).status.toCode 503
  finally gate2.resolve ()
  waitUntil "timed-out slot released" do
    pure ((← boundedH ⟨.get, [], [], [], .empty, none⟩).status.toCode == 200)

private def verifyLiveMiddleware : IO Unit := do
  let echoH := makeEchoHandler
  let corsCfg : CorsConfig := { allowedOrigins := ["https://app.example"] }
  let liveHandler :=
    (securityHeadersMiddleware {}).wrap ((corsMiddleware corsCfg).wrap echoH)
  withServer ServerConfig.loopbackEphemeral liveHandler fun srv ↦ do
    let some localAddr := srv.localAddr
      | throw (IO.userError "expected bound localAddr")
    let liveReq : HttpRequest HttpBody :=
      ⟨.get, [], [], [("origin", "https://app.example")], .empty, none⟩
    match ← sendHttpRequest (ClientConfig.loopback localAddr.port) liveReq with
    | .ok r =>
      checkEq "live middleware 200" r.status.toCode 200
      checkEq "live CORS header" (lookupHeader r.headers "access-control-allow-origin")
        (some "https://app.example")
      checkEq "live nosniff header" (lookupHeader r.headers "x-content-type-options")
        (some "nosniff")
    | .error e => throw (IO.userError s!"live middleware error: {e}")

private def verifyMaxBodyAndStreamingMiddleware : IO Unit := do
  let calls ← IO.mkRef (0 : Nat)
  let inner : Handler IO (HttpWire HttpBody) := ⟨fun _ ↦ do
    calls.modify (· + 1)
    pure ⟨.ok, [], .empty⟩⟩
  let guarded := (maxBodySizeMiddleware 4).wrap inner
  let okResp ← guarded ⟨.post, [], [], [], .raw "text/plain" "1234".toUTF8, none⟩
  checkEq "maxBodySizeMiddleware accepts exact limit" okResp.status.toCode 200
  checkEq "maxBodySizeMiddleware called inner once" (← calls.get) 1
  let bigResp ← guarded ⟨.post, [], [], [], .raw "text/plain" "12345".toUTF8, none⟩
  checkEq "maxBodySizeMiddleware rejects oversize 413" bigResp.status.toCode 413
  checkEq "maxBodySizeMiddleware short-circuits" (← calls.get) 1
  let jsonResp ← guarded ⟨.post, [], [], [], .json (.str "abcd"), none⟩
  checkEq "maxBodySizeMiddleware rejects oversize json" jsonResp.status.toCode 413
  let zeroGuarded := (maxBodySizeMiddleware 0).wrap inner
  checkEq "maxBodySizeMiddleware limit 0 allows empty"
    (← zeroGuarded ⟨.get, [], [], [], .empty, none⟩).status.toCode 200
  checkEq "maxBodySizeMiddleware limit 0 rejects 1 byte"
    (← zeroGuarded ⟨.post, [], [], [], .raw "text/plain" "x".toUTF8, none⟩).status.toCode 413
  let capH ← withConcurrencyCap inner 1 2
  checkEq "withConcurrencyCap allows single call"
    (← capH ⟨.get, [], [], [], .empty, none⟩).status.toCode 200
  let streamEcho : Handler IO (HttpWire BodyStream) := ⟨fun req ↦
    pure ⟨.ok, [("x-seen-ip", req.remoteAddr.getD "none")], req.body⟩⟩
  let streamMw :=
    (securityHeadersMiddleware (Body := BodyStream) {}).andThen
      ((trustedProxyMiddleware (Body := BodyStream) { trustedProxies := ["10.0.0.1"] }).andThen
        (corsMiddleware (Body := BodyStream) { allowedOrigins := ["https://app.example"] }))
  let streamH := streamMw.wrap streamEcho
  let sReq : HttpRequest BodyStream :=
    ⟨.get, [], [], [("origin", "https://app.example"), ("x-forwarded-for", "203.0.113.7")],
      BodyStream.empty, some "10.0.0.1:8080"⟩
  let sResp ← streamH sReq
  checkEq "stream security header"
    (lookupHeader sResp.headers "x-content-type-options") (some "nosniff")
  checkEq "stream trusted proxy ip" (lookupHeader sResp.headers "x-seen-ip") (some "203.0.113.7")
  checkEq "stream CORS header"
    (lookupHeader sResp.headers "access-control-allow-origin") (some "https://app.example")
  let pfReq : HttpRequest BodyStream :=
    ⟨.options, [], [], [("origin", "https://evil.example"),
      ("access-control-request-method", "POST")], BodyStream.empty, none⟩
  checkEq "stream CORS preflight reject" (← streamH pfReq).status.toCode 403

/-- `LSpec` test suite for HTTP middleware and observability. -/
def middlewareSpec : Spec :=
  describe "Middleware and Observability" do
    ioCase "handles CORS preflight, credential safety, and Vary" verifyCorsNormal
    ioCase "applies security headers and trusted-proxy IP extraction" verifySecurityAndProxy
    ioCase "compresses eligible responses and respects q=0 and no-transform" verifyCompression
    ioCase "records structured logs, trace logs, and metrics" verifyLoggingAndMetrics
    ioCase "enforces server concurrency cap with 503 and Retry-After" verifyAdmissionCap
    ioCase "enforces request timeouts and releases bounded slots cleanly" verifyTimeouts
    ioCase "composes CORS and security headers over live TCP" verifyLiveMiddleware
    ioCase "enforces maxBodySizeMiddleware and polymorphic BodyStream stack"
      verifyMaxBodyAndStreamingMiddleware

end PolyFunServer.HttpTest
