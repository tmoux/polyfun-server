module

public import PolyFunServer.Http.Config

/-!
# TLS server and client configuration

Configuration records for `startTlsServer` / `serveTlsBlocking` / `withTlsServer` and
`sendHttpsRequest` / `httpsWireHandler` / `TlsPool`. Peer certificate and hostname verification
are enabled by default.
-/

@[expose] public section

namespace PolyFunServer.Tls

open PolyFunServer.Http

/-- Configuration for starting an HTTPS/1.1 server backed by OpenSSL memory BIOs. -/
structure TlsServerConfig where
  /-- Bind IP or hostname string (defaults to IPv4 loopback `"127.0.0.1"`). -/
  host : String := "127.0.0.1"
  /-- TCP port to listen on (`0` requests an OS-assigned ephemeral port). -/
  port : UInt16 := 8443
  /-- Path to PEM-encoded server certificate chain. -/
  certPemPath : String
  /-- Path to PEM-encoded server private key. -/
  keyPemPath : String
  /-- TCP listen backlog. -/
  backlog : UInt32 := 128
  /-- Maximum request body size in bytes before returning `413 Payload Too Large`. -/
  maxBodyBytes : Nat := 1024 * 1024
  /-- Optional maximum TLS handshake duration in milliseconds (`none` disables timeout). -/
  handshakeTimeoutMs : Option Nat := some 10000
  /-- Underlying `Std.Http.Config` limits, connection cap, and HTTP timeouts. -/
  httpConfig : Std.Http.Config := {}
  /-- Optional callback invoked when an application handler throws an unexpected `IO.Error`. -/
  onHandlerError : IO.Error → IO Unit := fun _ ↦ pure ()

/-- Derive the effective `Std.Http.Config` with bounded wire headroom above `maxBodyBytes`. -/
def TlsServerConfig.effectiveHttpConfig (cfg : TlsServerConfig) : Std.Http.Config :=
  { cfg.httpConfig with
    maxBodySize := wireBodyAllowance cfg.maxBodyBytes
    maxChunkSize := max 4096 (min cfg.httpConfig.maxChunkSize cfg.maxBodyBytes) }

/-- Configuration for making HTTPS/1.1 client requests backed by OpenSSL memory BIOs. -/
structure TlsClientConfig where
  /-- Target host or IP address (defaults to `"127.0.0.1"`). -/
  host : String := "127.0.0.1"
  /-- Target TCP port. -/
  port : UInt16 := 443
  /-- Server name used for TLS SNI and peer certificate hostname/IP verification. -/
  serverName : String := "localhost"
  /-- Optional path to PEM CA certificate bundle (`none` uses system default trust store). -/
  caCertPemPath : Option String := none
  /-- Disable certificate and hostname verification (testing only; defaults to `false`). -/
  insecureSkipVerify : Bool := false
  /-- Optional explicit `Host` header value (defaults to `serverName:port`). -/
  hostHeader : Option String := none
  /-- Maximum response body size in bytes. -/
  maxResponseBytes : Nat := 8 * 1024 * 1024
  /-- Read buffer chunk size in bytes. -/
  recvChunkSize : UInt64 := 8192
  /-- Optional connect/read/write timeout in milliseconds (`none` disables timeout). -/
  ioTimeoutMs : Option Nat := some 30000
  /-- Underlying HTTP/1.1 framing configuration. -/
  h1Config : Std.Http.Protocol.H1.Config := {}

/-- Effective HTTP `Host` header value for `TlsClientConfig` (bracketing bare IPv6 literals). -/
def TlsClientConfig.effectiveHostHeader (cfg : TlsClientConfig) : String :=
  match cfg.hostHeader with
  | some h => h
  | none => formatHostHeader cfg.serverName cfg.port

/-- Project `cfg` into a transport-agnostic `ClientConfig` for dialing and H1 exchange. -/
def TlsClientConfig.toClientConfig (cfg : TlsClientConfig) : ClientConfig :=
  { hostName := some cfg.host
    port := cfg.port
    hostHeader := some cfg.effectiveHostHeader
    maxResponseBytes := cfg.maxResponseBytes
    recvChunkSize := cfg.recvChunkSize
    connectTimeoutMs := cfg.ioTimeoutMs
    readTimeoutMs := cfg.ioTimeoutMs
    requestTimeoutMs := cfg.ioTimeoutMs
    h1Config := cfg.h1Config }

end PolyFunServer.Tls
