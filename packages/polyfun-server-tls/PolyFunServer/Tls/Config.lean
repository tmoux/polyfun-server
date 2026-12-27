module

public import Std.Http.Protocol.H1
public import Std.Net.Addr

/-!
# TLS server and client configuration

Configuration records for `startTlsServer` / `withTlsServer` and `sendHttpsRequest` /
`httpsClient`. Peer certificate and hostname verification are enabled by default.
-/

@[expose] public section

namespace PolyFunServer.Tls

/-- Configuration for starting an HTTPS/1.1 server backed by OpenSSL. -/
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
  /-- Socket read/write timeout in milliseconds (`0` disables timeout). -/
  ioTimeoutMs : UInt32 := 30000
  /-- Read buffer chunk size in bytes. -/
  recvChunkSize : UInt32 := 8192
  /-- Underlying HTTP/1.1 framing configuration. -/
  h1Config : Std.Http.Protocol.H1.Config := {}
  /-- Optional callback invoked when an application handler throws an unexpected `IO.Error`. -/
  onHandlerError : IO.Error → IO Unit := fun _ ↦ pure ()

/-- Configuration for making HTTPS/1.1 client requests backed by OpenSSL. -/
structure TlsClientConfig where
  /-- Target host or IP address (defaults to `"127.0.0.1"`). -/
  host : String := "127.0.0.1"
  /-- Target TCP port. -/
  port : UInt16 := 443
  /-- Server name used for TLS SNI and peer certificate hostname/IP verification. -/
  serverName : String := "localhost"
  /-- Optional path to PEM CA certificate bundle (`none` uses system default trust store). -/
  caCertPath : Option String := none
  /-- Disable certificate and hostname verification (testing only; defaults to `false`). -/
  insecureSkipVerify : Bool := false
  /-- Optional explicit `Host` header value (defaults to `serverName:port`). -/
  hostHeader : Option String := none
  /-- Maximum response body size in bytes. -/
  maxResponseBytes : Nat := 8 * 1024 * 1024
  /-- Read buffer chunk size in bytes. -/
  recvChunkSize : UInt32 := 8192
  /-- Connect/read/write socket timeout in milliseconds (`0` disables timeout). -/
  ioTimeoutMs : UInt32 := 30000
  /-- Underlying HTTP/1.1 framing configuration. -/
  h1Config : Std.Http.Protocol.H1.Config := {}

/-- Effective HTTP `Host` header value for `TlsClientConfig` (bracketing bare IPv6 literals). -/
def TlsClientConfig.effectiveHostHeader (cfg : TlsClientConfig) : String :=
  match cfg.hostHeader with
  | some h => h
  | none =>
    if cfg.serverName.contains ':' && !cfg.serverName.startsWith "[" then
      s!"[{cfg.serverName}]:{cfg.port}"
    else
      s!"{cfg.serverName}:{cfg.port}"

end PolyFunServer.Tls
