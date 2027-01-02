module

public import PolyFunServer.Http.App
public import PolyFunServer.Http.Pool
public import PolyFunServer.Tls.Channel
public import PolyFunServer.Tls.Config

/-!
# HTTPS/1.1 client runtime and connection pooling backed by OpenSSL memory BIOs

Reuses `PolyFunServer.Http.connectTarget`, `exchangeOverTransport`, and `TransportPool` over
`TlsChannel Std.Async.TCP.Socket.Client`. Eliminates duplicate HTTP/1.1 framing code and shares
a reusable `TlsClientCtx` across pooled and repeated HTTPS requests.
-/

public section

namespace PolyFunServer.Tls

open PFunctor PolyFunServer.Api PolyFunServer.Http Std.Async Std.Async.TCP

/-- Dial a TCP connection and complete the TLS handshake using `ctx` within a single deadline. -/
def connectTls (ctx : TlsClientCtx) (cfg : TlsClientConfig)
    (connectTimeoutMs? : Option Nat := cfg.toClientConfig.connectTimeoutMs) :
    Async (Except TransportError (TlsChannel Socket.Client)) := do
  let deadlineMs? ← (computeDeadlineMs connectTimeoutMs? : IO (Option Nat))
  match ← connectTarget cfg.toClientConfig connectTimeoutMs? with
  | .error err => return .error err
  | .ok sock =>
    let ch ← try TlsChannel.connect ctx sock cfg.serverName catch err =>
      try sock.close catch _ => pure ()
      return .error (.connectFailed (toString err))
    let rem? ← (effectiveTimeoutMs connectTimeoutMs? deadlineMs? : IO (Option Nat))
    try
      ch.handshake rem?
      return .ok ch
    catch err =>
      try ch.close catch _ => pure ()
      let msg := toString err
      return .error (if msg == errHandshakeTimedOut then .timedOut else .connectFailed msg)

/-- Keep-alive HTTPS/1.1 connection pool backed by a reusable `TlsClientCtx`. -/
abbrev TlsPool : Type := TransportPool (TlsChannel Socket.Client)

namespace TlsPool

/-- Create a `TlsPool` loading the CA trust store once into a shared `TlsClientCtx`.
Note: `poolCfg.client` is always overridden by `tlsCfg.toClientConfig`. -/
def new (tlsCfg : TlsClientConfig) (poolCfg : PoolConfig := { client := tlsCfg.toClientConfig }) :
    IO TlsPool := do
  let ctx ← TlsClientCtx.new tlsCfg.caCertPemPath tlsCfg.insecureSkipVerify
  let merged : PoolConfig := { poolCfg with client := tlsCfg.toClientConfig }
  TransportPool.new merged (fun t? ↦ connectTls ctx tlsCfg t?)

/-- Bracket an `IO` computation with a `TlsPool`, closing all pooled TLS sessions on exit.
Note: `poolCfg.client` is always overridden by `tlsCfg.toClientConfig`. -/
def withPool {α : Type} (tlsCfg : TlsClientConfig) (f : TlsPool → IO α)
    (poolCfg : PoolConfig := { client := tlsCfg.toClientConfig }) : IO α := do
  let pool ← TlsPool.new tlsCfg poolCfg
  try f pool finally pool.close

/-- Adapt `pool` into the unified `HttpClient` facade. -/
def toHttpClient (pool : TlsPool) : HttpClient where
  send := pool.send

end TlsPool

/-- Send a single HTTPS/1.1 request using an existing reusable `TlsClientCtx`
(with `Connection: close`). -/
def sendHttpsRequestWithCtx (ctx : TlsClientCtx) (cfg : TlsClientConfig)
    (req : HttpRequest HttpBody) : IO (Except TransportError (HttpResponse HttpBody)) := do
  let httpCfg := cfg.toClientConfig
  match toStdRequestHead httpCfg.effectiveHostHeader req with
  | .error msg => return .error (.invalidRequest msg)
  | .ok (head, reqBytes) =>
    Async.block do
      let deadlineMs? ← (computeDeadlineMs httpCfg.requestTimeoutMs : IO (Option Nat))
      let connTimeout? ←
        (effectiveTimeoutMs httpCfg.connectTimeoutMs deadlineMs? : IO (Option Nat))
      match ← connectTls ctx cfg connTimeout? with
      | .error err => return .error err
      | .ok ch =>
        try
          let outcome ← exchangeOverTransport httpCfg ch req head reqBytes false deadlineMs?
          return outcome.result.map Prod.fst
        finally ch.close

/-- Send a single HTTP/1.1 request over TLS (OpenSSL) and parse the response. -/
def sendHttpsRequest (cfg : TlsClientConfig) (req : HttpRequest HttpBody) :
    IO (Except TransportError (HttpResponse HttpBody)) := do
  let ctx ← try TlsClientCtx.new cfg.caCertPemPath cfg.insecureSkipVerify catch err =>
    return .error (.connectFailed (toString err))
  sendHttpsRequestWithCtx ctx cfg req

/-- Adapt a `TlsClientConfig` into the unified `HttpClient` facade. -/
def TlsClientConfig.toHttpClient (cfg : TlsClientConfig) : HttpClient where
  send := sendHttpsRequest cfg

/-- `PFunctor.Handler` sending requests over HTTPS/1.1 using OpenSSL. -/
@[expose, simps]
def httpsWireHandler (cfg : TlsClientConfig) :
    Handler (ExceptT TransportError IO) (HttpWire HttpBody) where
  toFun req := ExceptT.mk (sendHttpsRequest cfg req)

end PolyFunServer.Tls
