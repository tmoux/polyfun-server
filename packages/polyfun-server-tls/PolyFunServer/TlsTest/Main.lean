import PolyFunServer.Tls

/-!
# Live loopback HTTPS/1.1 integration tests for `PolyFunServer.Tls`

Generates an ephemeral self-signed X.509 certificate with SAN `DNS:localhost,IP:127.0.0.1` via
`openssl req`, starts `withTlsServer` on `127.0.0.1:0`, and verifies:
1. Trusted CA + matching `serverName := "localhost"` succeeds with JSON round-trip & `remoteAddr`.
2. Typed `ApiSpec` client over `httpsClient` round-trips cleanly.
3. Wrong `serverName` fails TLS handshake (hostname verification enforced).
4. Missing CA (with `insecureSkipVerify := false`) fails TLS handshake.
5. Oversize request body returns `413 Payload Too Large` over TLS.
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
  .endpoint ("echo" :> ReqBody EchoMsg :> Post EchoMsg)

/-- Assert equality in `IO` tests with a descriptive error message. -/
private def checkEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) :
    IO Unit := do
  if actual != expected then
    throw (IO.userError s!"[{label}] expected {repr expected}, got {repr actual}")

/-- Generate a short-lived self-signed X.509 certificate for `localhost` / `127.0.0.1`. -/
private def genTempCert (certPath keyPath : String) : IO Unit := do
  let res ← IO.Process.output
    { cmd := "openssl"
      args := #[ "req", "-x509", "-newkey", "rsa:2048", "-nodes"
               , "-keyout", keyPath, "-out", certPath
               , "-days", "1", "-subj", "/CN=localhost"
               , "-addext", "subjectAltName=DNS:localhost,IP:127.0.0.1" ] }
  if res.exitCode != 0 then
    throw (IO.userError s!"openssl req failed: {res.stderr}")

/-- Run all live loopback HTTPS integration tests. -/
def runTests : IO Unit := do
  let pid ← IO.Process.getPID
  let certPath := s!"/tmp/polyfun_tls_test_{pid}.crt"
  let keyPath := s!"/tmp/polyfun_tls_test_{pid}.key"
  genTempCert certPath keyPath
  try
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
      { host := "127.0.0.1"
        port := 0
        certPemPath := certPath
        keyPemPath := keyPath
        maxBodyBytes := 128 }
    withTlsServer srvCfg serverHandler fun srv ↦ do
      let baseClient : TlsClientConfig :=
        { host := "127.0.0.1"
          port := srv.localPort
          serverName := "localhost"
          caCertPath := some certPath }
      -- 1. Verified HTTPS request via typed ApiSpec client.
      let typedCli :=
        echoApi.toClient ((httpClient echoApi).apply (httpsClient baseClient))
      match ← ExceptT.run (typedCli ⟨"secret"⟩) with
      | .ok (.ok reply) => checkEq "HTTPS typed echo" reply.msg "echo:secret"
      | other => throw (IO.userError s!"HTTPS typed echo failed: {repr other}")
      let seen ← remoteSeen.get
      if seen.isNone then
        throw (IO.userError "expected remoteAddr to be populated over TLS")
      -- 2. Wrong serverName fails hostname verification.
      let badHostCfg := { baseClient with serverName := "wrong.example" }
      match ← sendHttpsRequest badHostCfg ⟨.get, ["echo"], [], [], .empty, none⟩ with
      | .error (.connectFailed _) => pure ()
      | other => throw (IO.userError s!"expected hostname failure, got {repr other}")
      -- 3. Untrusted self-signed cert (no CA, insecureSkipVerify=false) fails verification.
      let noCaCfg := { baseClient with caCertPath := none }
      match ← sendHttpsRequest noCaCfg ⟨.get, ["echo"], [], [], .empty, none⟩ with
      | .error (.connectFailed _) => pure ()
      | other => throw (IO.userError s!"expected CA verification failure, got {repr other}")
      -- 4. Empty serverName with verification enabled is rejected (no silent bypass).
      let emptySniCfg := { baseClient with serverName := "", hostHeader := some "localhost" }
      match ← sendHttpsRequest emptySniCfg ⟨.get, ["echo"], [], [], .empty, none⟩ with
      | .error (.connectFailed _) => pure ()
      | other => throw (IO.userError s!"expected empty serverName rejection, got {repr other}")
      -- 5. IPv6 bare host header formatting wraps literal in brackets.
      let ipv6Cfg : TlsClientConfig := { host := "::1", port := 8443, serverName := "::1" }
      checkEq "IPv6 effectiveHostHeader" ipv6Cfg.effectiveHostHeader "[::1]:8443"
      -- 6. Oversize request body returns 413 over TLS.
      let bigPayload := String.ofList (List.replicate 200 'x')
      let bigReq : HttpRequest HttpBody :=
        ⟨.post, ["echo"], [], [], .raw "text/plain" bigPayload.toUTF8, none⟩
      match ← sendHttpsRequest baseClient bigReq with
      | .ok r => checkEq "HTTPS 413 oversize" r.status.toCode 413
      | .error e => throw (IO.userError s!"HTTPS 413 transport error: {e}")
    IO.println "PolyFunServer.Tls live loopback HTTPS tests passed!"
  finally
    try IO.FS.removeFile certPath catch _ => pure ()
    try IO.FS.removeFile keyPath catch _ => pure ()

end PolyFunServer.TlsTest

/-- Test executable entrypoint. -/
def main : IO Unit :=
  PolyFunServer.TlsTest.runTests
