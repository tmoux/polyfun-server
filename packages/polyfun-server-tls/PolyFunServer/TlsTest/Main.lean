import PolyFunServer.Tls

/-!
# Live loopback and zero-socket integration tests for `PolyFunServer.Tls`

Generates an ephemeral self-signed X.509 certificate with SAN `DNS:localhost,IP:127.0.0.1` via
`openssl req` and verifies:
1. Trusted CA + matching `serverName := "localhost"` round-trips JSON and populates `remoteAddr`.
2. Typed `ApiSpec` client over `httpsClient` round-trips cleanly.
3. Wrong `serverName`, missing CA, and empty `serverName` are rejected when verification is on.
4. IPv6 `effectiveHostHeader` brackets bare literals.
5. Oversize request body returns `413 Payload Too Large` over TLS.
6. Zero-socket `Std.Http.Internal.Mock` handshake and HTTP/1.1 exchange via `serveConnection`.
7. `TlsPool` keep-alive reuse over a shared `TlsClientCtx`.
8. Large (> 80 KiB) payloads and concurrent HTTPS requests without deadlock.
9. Streaming SSE responses over TLS via `withTlsStreamingServer`.
-/

namespace PolyFunServer.TlsTest

open PFunctor PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Http PolyFunServer.Tls
open scoped PolyFunServer.Api.Notation

/-- Sample JSON payload exchanged over HTTPS. -/
structure EchoMsg where
  /-- Message text. -/
  msg : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Echo endpoint API used for loopback HTTPS tests. -/
private abbrev echoApi : ApiSpec PUnit PUnit :=
  .ep ("echo" :> Body EchoMsg :> Post EchoMsg)

private def checkEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) :
    IO Unit := do
  if actual != expected then
    throw (IO.userError s!"[{label}] expected {repr expected}, got {repr actual}")

private def genTempCert (certPath keyPath : String) : IO Unit := do
  let res ← IO.Process.output
    { cmd := "openssl"
      args := #[ "req", "-x509", "-newkey", "rsa:2048", "-nodes"
               , "-keyout", keyPath, "-out", certPath
               , "-days", "1", "-subj", "/CN=localhost"
               , "-addext", "subjectAltName=DNS:localhost,IP:127.0.0.1" ] }
  if res.exitCode != 0 then
    throw (IO.userError s!"openssl req failed: {res.stderr}")

private def runMockTlsTest (certPath keyPath : String) : IO Unit := do
  let sctx ← tlsServerCtxNew certPath keyPath
  let cctx ← tlsClientCtxNew (some certPath) false
  let (mockCli, mockSrv) ← Std.Http.Internal.Mock.new
  let chCli ← TlsChannel.connect cctx mockCli "localhost"
  let chSrv ← TlsChannel.accept sctx mockSrv
  let stdH := toStdHandler ⟨fun _ ↦ pure ⟨.ok, [], .raw "text/plain" "mock-tls".toUTF8⟩⟩
  let srvTask ← IO.asTask (prio := .dedicated) do
    Std.Async.Async.block do
      chSrv.handshake (some 5000)
      let ctx ← Std.CancellationContext.new
      (Std.Http.Server.serveConnection chSrv stdH {}) ctx
  let cliCfg : TlsClientConfig :=
    { host := "127.0.0.1", port := 443, serverName := "localhost", caCertPath := some certPath }
  try
    let resp? ← Std.Async.Async.block do
      chCli.handshake (some 5000)
      sendRequestOverTransport cliCfg.toClientConfig chCli ⟨.get, ["m"], [], [], .empty, none⟩
    match resp? with
    | .ok r =>
      checkEq "Mock TLS status" r.status.toCode 200
      checkEq "Mock TLS body" r.body (.raw "text/plain" "mock-tls".toUTF8)
    | .error e => throw (IO.userError s!"Mock TLS failed: {e}")
  finally
    chCli.close
  match ← IO.wait srvTask with
  | .ok () => pure ()
  | .error e => throw e

private def runBasicTlsTests (baseClient : TlsClientConfig) (remoteSeen : IO.Ref (Option String)) :
    IO Unit := do
  let typedCli := echoApi.toClient ((httpClient echoApi).apply (httpsClient baseClient))
  match ← ExceptT.run (typedCli ⟨"secret"⟩) with
  | .ok (.ok reply) => checkEq "HTTPS typed echo" reply.msg "echo:secret"
  | other => throw (IO.userError s!"HTTPS typed echo failed: {repr other}")
  if (← remoteSeen.get).isNone then
    throw (IO.userError "expected remoteAddr to be populated over TLS")
  let badHostCfg := { baseClient with serverName := "wrong.example" }
  match ← sendHttpsRequest badHostCfg ⟨.get, ["echo"], [], [], .empty, none⟩ with
  | .error (.connectFailed _) => pure ()
  | other => throw (IO.userError s!"expected hostname failure, got {repr other}")
  let noCaCfg := { baseClient with caCertPath := none }
  match ← sendHttpsRequest noCaCfg ⟨.get, ["echo"], [], [], .empty, none⟩ with
  | .error (.connectFailed _) => pure ()
  | other => throw (IO.userError s!"expected CA verification failure, got {repr other}")
  let ipSanCfg := { baseClient with serverName := "127.0.0.1", ioTimeoutMs := 0 }
  let ipReq : HttpRequest HttpBody :=
    ⟨.post, ["echo"], [], [], .json (Lean.Json.mkObj [("msg", "ip")]), none⟩
  match ← sendHttpsRequest ipSanCfg ipReq with
  | .ok r => checkEq "HTTPS IP-literal SAN status" r.status.toCode 200
  | .error e => throw (IO.userError s!"HTTPS IP-literal SAN failed: {e}")
  let emptySniCfg := { baseClient with serverName := "", hostHeader := some "localhost" }
  match ← sendHttpsRequest emptySniCfg ⟨.get, ["echo"], [], [], .empty, none⟩ with
  | .error (.connectFailed _) => pure ()
  | other => throw (IO.userError s!"expected empty serverName rejection, got {repr other}")
  let ipv6Cfg : TlsClientConfig := { host := "::1", port := 8443, serverName := "::1" }
  checkEq "IPv6 effectiveHostHeader" ipv6Cfg.effectiveHostHeader "[::1]:8443"
  let bigPayload := String.ofList (List.replicate 200 'x')
  let bigReq : HttpRequest HttpBody :=
    ⟨.post, ["echo"], [], [], .raw "text/plain" bigPayload.toUTF8, none⟩
  match ← sendHttpsRequest baseClient bigReq with
  | .ok r => checkEq "HTTPS 413 oversize" r.status.toCode 413
  | .error e => throw (IO.userError s!"HTTPS 413 transport error: {e}")

private def runPoolAndConcurrencyTests (certPath keyPath : String) : IO Unit := do
  let srvCfg : TlsServerConfig :=
    { host := "127.0.0.1", port := 0, certPemPath := certPath, keyPemPath := keyPath
      maxBodyBytes := 256 * 1024 }
  let bigEcho : Handler IO (HttpWire HttpBody) :=
    ⟨fun req ↦ pure ⟨.ok, [], req.body⟩⟩
  withTlsServer srvCfg bigEcho fun srv ↦ do
    let baseClient : TlsClientConfig :=
      { host := "127.0.0.1", port := srv.localPort, serverName := "localhost"
        caCertPath := some certPath }
    TlsPool.withPool baseClient (poolCfg := { client := baseClient.toClientConfig, maxIdle := 4 })
      fun pool ↦ do
        for i in [0:4] do
          let body := ByteArray.mk (Array.replicate 1024 i.toUInt8)
          match ← pool.send ⟨.post, ["p"], [], [], .raw "application/octet-stream" body, none⟩ with
          | .ok r =>
            checkEq "TlsPool status" r.status.toCode 200
            checkEq "TlsPool body" r.body (.raw "application/octet-stream" body)
          | .error e => throw (IO.userError s!"TlsPool request failed: {e}")
        let largeBody := ByteArray.mk (Array.replicate 90000 0x5A)
        let tasks ← (List.range 4).mapM fun _ ↦ IO.asTask (prio := .dedicated) do
          pool.send ⟨.post, ["big"], [], [], .raw "application/octet-stream" largeBody, none⟩
        for t in tasks do
          match ← IO.wait t with
          | .ok (.ok r) =>
            checkEq "large TLS status" r.status.toCode 200
            match r.body with
            | .raw _ bs => checkEq "large TLS body size" bs.size largeBody.size
            | other => throw (IO.userError s!"unexpected large TLS body: {repr other}")
          | other => throw (IO.userError s!"concurrent TLS failed: {repr other}")

private def runStreamingTlsTest (certPath keyPath : String) : IO Unit := do
  let srvCfg : TlsServerConfig :=
    { host := "127.0.0.1", port := 0, certPemPath := certPath, keyPemPath := keyPath }
  let streamH (_req : StreamingRequest) : Std.Async.Async StreamingResponse :=
    sseResponseOfList
      [ { event? := some "tick", id? := some "1", data := "one" }
      , { event? := some "tick", id? := some "2", data := "two" } ]
  withTlsStreamingServer srvCfg streamH fun srv ↦ do
    let cliCfg : TlsClientConfig :=
      { host := "127.0.0.1", port := srv.localPort, serverName := "localhost"
        caCertPath := some certPath }
    match ← sendHttpsRequest cliCfg ⟨.get, ["events"], [], [], .empty, none⟩ with
    | .ok r =>
      checkEq "TLS SSE status" r.status.toCode 200
      let expected := "event: tick\nid: 1\ndata: one\n\nevent: tick\nid: 2\ndata: two\n\n"
      match r.body with
      | .raw _ bs => checkEq "TLS SSE payload" ((String.fromUTF8? bs).getD "") expected
      | other => throw (IO.userError s!"expected raw SSE body, got {repr other}")
    | .error e => throw (IO.userError s!"TLS SSE error: {e}")

/-- Run all zero-socket and live loopback HTTPS integration tests. -/
def runTests : IO Unit := do
  let pid ← IO.Process.getPID
  let certPath := s!"/tmp/polyfun_tls_test_{pid}.crt"
  let keyPath := s!"/tmp/polyfun_tls_test_{pid}.key"
  genTempCert certPath keyPath
  try
    runMockTlsTest certPath keyPath
    let remoteSeen ← IO.mkRef (none : Option String)
    let apiHandler : Handler IO (HttpWire HttpBody) :=
      (httpServer echoApi).apply
        (ApiSpec.ServerT.toPFunctorHandler (api := echoApi) fun body ↦
          pure ⟨s!"echo:{body.msg}"⟩)
    let serverHandler : Handler IO (HttpWire HttpBody) :=
      ⟨fun req ↦ do
        remoteSeen.set req.remoteAddr
        apiHandler req⟩
    let srvCfg : TlsServerConfig :=
      { host := "127.0.0.1", port := 0, certPemPath := certPath, keyPemPath := keyPath
        maxBodyBytes := 128 }
    withTlsServer srvCfg serverHandler fun srv ↦ do
      let baseClient : TlsClientConfig :=
        { host := "127.0.0.1", port := srv.localPort, serverName := "localhost"
          caCertPath := some certPath }
      runBasicTlsTests baseClient remoteSeen
    runPoolAndConcurrencyTests certPath keyPath
    runStreamingTlsTest certPath keyPath
    IO.println "PolyFunServer.Tls mock, pool, streaming, and loopback HTTPS tests passed!"
  finally
    try IO.FS.removeFile certPath catch _ => pure ()
    try IO.FS.removeFile keyPath catch _ => pure ()

end PolyFunServer.TlsTest

/-- Test executable entrypoint. -/
def main : IO Unit :=
  PolyFunServer.TlsTest.runTests
