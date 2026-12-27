module

public import Std.Http.Server.Config
public import Std.Net.Addr

/-!
# HTTP runtime configuration

Configuration structures for the HTTP/1.1 server runtime (`ServerConfig`) and TCP
HTTP/1.1 client (`ClientConfig`), building directly on Lean's `Std.Net` and `Std.Http`.
-/

@[expose] public section

namespace PolyFunServer.Http

/-- Combine an IP address and port into a `Std.Net.SocketAddress`. -/
def mkSocketAddress (host : Std.Net.IPAddr) (port : UInt16) : Std.Net.SocketAddress :=
  match host with
  | .v4 ip => .v4 ⟨ip, port⟩
  | .v6 ip => .v6 ⟨ip, port⟩

/-- Configuration for starting an HTTP/1.1 server with `startServer` or `serveBlocking`. -/
structure ServerConfig where
  /-- Bind IP address (defaults to IPv4 loopback `127.0.0.1`). -/
  host : Std.Net.IPAddr := .v4 (.ofParts 127 0 0 1)
  /-- TCP port to listen on (`0` requests an OS-assigned ephemeral port). -/
  port : UInt16 := 8080
  /-- TCP listen backlog. -/
  backlog : UInt32 := 1024
  /-- Maximum request body size in bytes before rejecting with `413 Payload Too Large`. -/
  maxBodyBytes : Nat := 1024 * 1024
  /-- Underlying `Std.Http.Config` limits and timeouts. -/
  httpConfig : Std.Http.Config := {}
  /-- Optional callback invoked when an application handler throws an unexpected `IO.Error`. -/
  onHandlerError : IO.Error → IO Unit := fun _ ↦ pure ()

namespace ServerConfig

/-- Loopback configuration binding to an ephemeral port (`127.0.0.1:0`). -/
def loopbackEphemeral (maxBodyBytes : Nat := 1024 * 1024) : ServerConfig :=
  { host := .v4 (.ofParts 127 0 0 1)
    port := 0
    maxBodyBytes := maxBodyBytes }

/-- Combine `host` and `port` into a `Std.Net.SocketAddress`. -/
def socketAddress (cfg : ServerConfig) : Std.Net.SocketAddress :=
  mkSocketAddress cfg.host cfg.port

/-- Derive the effective `Std.Http.Config`, giving the H1 wire parser framing headroom above
`maxBodyBytes` so `toStdHandler` can enforce the exact decoded payload limit with structured
JSON `413` responses (including for chunked transfer encoding). -/
def effectiveHttpConfig (cfg : ServerConfig) : Std.Http.Config :=
  let wireAllowance :=
    max cfg.httpConfig.maxBodySize (cfg.maxBodyBytes + max 4096 cfg.maxBodyBytes)
  { cfg.httpConfig with
    maxBodySize := wireAllowance
    maxChunkSize := max cfg.httpConfig.maxChunkSize cfg.maxBodyBytes }

end ServerConfig

/-- Configuration for sending HTTP/1.1 requests over TCP via `sendHttpRequest`. -/
structure ClientConfig where
  /-- Target IP address (defaults to IPv4 loopback `127.0.0.1`). -/
  host : Std.Net.IPAddr := .v4 (.ofParts 127 0 0 1)
  /-- Target TCP port. -/
  port : UInt16 := 8080
  /-- Optional explicit `Host` header value; defaults to `host:port` (or `[ipv6]:port`). -/
  hostHeader : Option String := none
  /-- Maximum response body size in bytes. -/
  maxResponseBytes : Nat := 8 * 1024 * 1024
  /-- Size of each socket `recv` chunk in bytes (clamped to at least `1`). -/
  recvChunkSize : UInt64 := 8192
  /-- Optional TCP connect timeout in milliseconds (`none` disables the timeout). -/
  connectTimeoutMs : Option Nat := some 5000
  /-- Optional per-read socket timeout in milliseconds (`none` disables the timeout). -/
  readTimeoutMs : Option Nat := some 30000
  /-- Optional total request deadline in milliseconds (`none` disables the deadline). -/
  requestTimeoutMs : Option Nat := some 60000
  /-- Underlying HTTP/1.1 parser configuration. -/
  h1Config : Std.Http.Protocol.H1.Config := {}

namespace ClientConfig

/-- Loopback client configuration targeting `127.0.0.1:port`. -/
def loopback (port : UInt16) (maxResponseBytes : Nat := 8 * 1024 * 1024) : ClientConfig :=
  { host := .v4 (.ofParts 127 0 0 1)
    port := port
    maxResponseBytes := maxResponseBytes }

/-- Combine `host` and `port` into a `Std.Net.SocketAddress`. -/
def socketAddress (cfg : ClientConfig) : Std.Net.SocketAddress :=
  mkSocketAddress cfg.host cfg.port

/-- Effective `Host` header value sent when the request does not already specify one. -/
def effectiveHostHeader (cfg : ClientConfig) : String :=
  cfg.hostHeader.getD (toString cfg.socketAddress)

end ClientConfig

end PolyFunServer.Http
