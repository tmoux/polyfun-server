module

public import Std.Http.Server.Config
public import Std.Net.Addr
public import PolyFunServer.Api.Wire

/-!
# HTTP runtime configuration

Configuration structures for the HTTP/1.1 server runtime (`ServerConfig`) and TCP
HTTP/1.1 client (`ClientConfig`), building directly on Lean's `Std.Net` and `Std.Http`.
-/

@[expose] public section

namespace PolyFunServer.Http

/-- Compute HTTP/1.1 wire body allowance with bounded framing headroom above `maxBodyBytes`
so exact payload caps return structured `413` / `responseTooLarge` errors without inflating
small limits to a 64 MiB floor. -/
def wireBodyAllowance (maxBodyBytes : Nat) : Nat :=
  maxBodyBytes + max 4096 (min maxBodyBytes (64 * 1024))

/-- Combine an IP address and port into a `Std.Net.SocketAddress`. -/
def mkSocketAddress (host : Std.Net.IPAddr) (port : UInt16) : Std.Net.SocketAddress :=
  match host with
  | .v4 ip => .v4 ⟨ip, port⟩
  | .v6 ip => .v6 ⟨ip, port⟩

/-- Format a host string and port as an HTTP `Host` header value, bracketing bare IPv6 literals. -/
def formatHostHeader (host : String) (port : UInt16) : String :=
  let h := host.trimAscii.toString
  if h.contains ':' && !h.startsWith "[" then s!"[{h}]:{port}"
  else s!"{h}:{port}"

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

/-- Derive the effective `Std.Http.Config`, giving the H1 wire parser bounded framing headroom
above `maxBodyBytes` (without a 64 MiB floor) so `toStdHandler` can enforce the exact payload cap
with structured JSON `413` responses. -/
def effectiveHttpConfig (cfg : ServerConfig) : Std.Http.Config :=
  { cfg.httpConfig with
    maxBodySize := wireBodyAllowance cfg.maxBodyBytes
    maxChunkSize := max 4096 (min cfg.httpConfig.maxChunkSize cfg.maxBodyBytes) }

end ServerConfig

/-- Configuration for sending HTTP/1.1 requests over TCP via `sendHttpRequest`. -/
structure ClientConfig where
  /-- Target IP address (defaults to IPv4 loopback `127.0.0.1`). -/
  host : Std.Net.IPAddr := .v4 (.ofParts 127 0 0 1)
  /-- Optional DNS hostname or IP string overriding `host` (resolved via `Std.Async.DNS`). -/
  hostName? : Option String := none
  /-- Target TCP port. -/
  port : UInt16 := 8080
  /-- Optional explicit `Host` header value; defaults to `hostName:port` or `host:port`. -/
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

/-- Client configuration targeting a DNS hostname or IP string resolved asynchronously. -/
def forHost (host : String) (port : UInt16) (maxResponseBytes : Nat := 8 * 1024 * 1024) :
    ClientConfig :=
  { hostName? := some host
    port := port
    maxResponseBytes := maxResponseBytes }

/-- Combine `host` and `port` into a `Std.Net.SocketAddress`. -/
def socketAddress (cfg : ClientConfig) : Std.Net.SocketAddress :=
  mkSocketAddress cfg.host cfg.port

/-- Effective `Host` header value sent when the request does not already specify one. -/
def effectiveHostHeader (cfg : ClientConfig) : String :=
  match cfg.hostHeader with
  | some h => h
  | none =>
    match cfg.hostName? with
    | some h => formatHostHeader h cfg.port
    | none => toString cfg.socketAddress

/-- Parse an IPv4/IPv6 literal (optionally bracketed) or `"localhost"` into `Std.Net.IPAddr`. -/
def parseHostAddr (s : String) : Except String Std.Net.IPAddr :=
  let t := s.trimAscii.toString
  if t == "localhost" then .ok (.v4 (.ofParts 127 0 0 1))
  else if t.startsWith "[" && t.endsWith "]" then
    match PolyFunServer.Api.parseIpAddr ((t.drop 1).dropEnd 1).toString with
    | some (.v6 v6) => .ok (.v6 v6)
    | _ => .error s!"expected IP address or 'localhost', got '{s}'"
  else match PolyFunServer.Api.parseIpAddr t with
    | some ip => .ok ip
    | none => .error s!"expected IP address or 'localhost', got '{s}'"

end ClientConfig

end PolyFunServer.Http
