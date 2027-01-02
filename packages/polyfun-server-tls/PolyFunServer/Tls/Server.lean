module

public import PolyFunServer.Http.Server
public import PolyFunServer.Http.Stream
public import PolyFunServer.Http.Client
public import PolyFunServer.Http.Middleware
public import PolyFunServer.Tls.Channel
public import PolyFunServer.Tls.Config

/-!
# HTTPS/1.1 server runtime backed by `Std.Http.Server.serveConnection`

Accepts asynchronous TCP connections via `Std.Async.TCP.Socket.Server`, layers `TlsChannel`
over OpenSSL memory BIOs, and delegates all HTTP/1.1 parsing, framing, streaming, timeouts,
and graceful connection shutdown directly to `Std.Http.Server.serveConnection`.
-/

public section

namespace PolyFunServer.Tls

open PFunctor PolyFunServer.Api PolyFunServer.Http Std.Async Std.Async.TCP

/-- Resolve a bind host string (empty, IPv4, bracketed IPv6, bare IPv6, or hostname) to a socket
address. Rejects empty brackets `"[]"` and non-IPv6 literals inside brackets. -/
private def resolveBindAddr (host : String) (port : UInt16) : Async Std.Net.SocketAddress := do
  let raw := host.trimAscii.toString
  if raw.isEmpty then
    return mkSocketAddress (.v4 (.ofParts 0 0 0 0)) port
  if raw.startsWith "[" && raw.endsWith "]" then
    let inner := ((raw.drop 1).dropEnd 1).toString
    match parseIpAddr inner with
    | some (.v6 v6) => return mkSocketAddress (.v6 v6) port
    | _ => throw (IO.userError s!"invalid bracketed IPv6 bind host '{raw}'")
  match parseIpAddr raw with
  | some ip => return mkSocketAddress ip port
  | none =>
    let addrs ← Std.Async.DNS.getAddrInfo raw (toString port)
    match addrs[0]? with
    | some ip => return mkSocketAddress ip port
    | none => throw (IO.userError s!"failed to resolve bind host '{raw}'")

/-- Running OpenSSL-backed HTTPS/1.1 server handle. -/
structure TlsServer where
  /-- Bound local socket address (reflects ephemeral OS port when configured port is `0`). -/
  localAddr : Std.Net.SocketAddress
  /-- Bound local TCP port. -/
  localPort : UInt16
  /-- Cancellation context shared by the accept loop and active connection tasks. -/
  private context : Std.CancellationContext
  /-- Number of active tasks (accept loop plus in-flight TLS connections). -/
  private activeConnections : Std.Mutex Nat
  /-- Optional connection concurrency semaphore derived from `Std.Http.Config.maxConnections`. -/
  private connectionLimit : Option Std.Semaphore
  /-- Signalled once shutdown is requested and all active tasks have exited. -/
  private shutdownDone : Std.CancellationToken

/-- Signal `srv` to stop accepting new connections and cancel active connection loops. -/
def TlsServer.shutdown (srv : TlsServer) : IO Unit :=
  srv.context.cancel .shutdown

/-- Stop `srv` and wait until the accept loop and all active connections have exited. -/
def TlsServer.shutdownAndWait (srv : TlsServer) : IO Unit :=
  Async.block do
    srv.context.cancel .shutdown
    await (← srv.shutdownDone.wait)

/-- Wait until `srv` finishes shutting down. -/
def TlsServer.waitShutdown (srv : TlsServer) : IO Unit :=
  Async.block do
    await (← srv.shutdownDone.wait)

/-- Release an optional connection permit if acquired. -/
private def releasePermitIf (limit? : Option Std.Semaphore) (acquired : Bool) : BaseIO Unit :=
  if acquired then
    if let some limit := limit? then limit.release else pure ()
  else pure ()

/-- Release an already-counted task slot and signal `shutdownDone` once idle and cancelled. -/
private def finishTask (srv : TlsServer) (releasePermit : Bool := false) : BaseIO Unit := do
  releasePermitIf srv.connectionLimit releasePermit
  srv.activeConnections.atomically do
    modify (· - 1)
    if (← get) = 0 && (← srv.context.isCancelled) then srv.shutdownDone.cancel .shutdown

/-- Run `action` assuming `srv.activeConnections` was already incremented synchronously before
spawning, guaranteeing decrement and optional permit release on exit. -/
private def withCountedTask {α : Type} (srv : TlsServer) (releasePermit : Bool := false)
    (action : ContextAsync α) : ContextAsync α := do
  try action finally finishTask srv releasePermit

/-- Complete the TLS handshake and hand the `TlsChannel` to `Std.Http.Server.serveConnection`. -/
private def serveAcceptedTls {σ : Type} [Std.Http.Server.Handler σ]
    (sctx : TlsServerCtx) (cfg : TlsServerConfig) (effCfg : Std.Http.Config) (handler : σ)
    (client : Socket.Client) : ContextAsync Unit := do
  let extensions ←
    match (← EIO.toBaseIO client.getPeerName) with
    | .ok addr => pure <| Std.Http.Extensions.empty.insert (Std.Http.Server.RemoteAddr.mk addr)
    | .error _ => pure Std.Http.Extensions.empty
  let ch ← try TlsChannel.accept sctx client catch err =>
    try cfg.onHandlerError err catch _ => pure ()
    try client.close catch _ => pure ()
    return ()
  let ok ← try
      ch.handshake cfg.handshakeTimeoutMs (some (← ContextAsync.doneSelector))
      pure true
    catch err =>
      if !(← ContextAsync.isCancelled) then try cfg.onHandlerError err catch _ => pure ()
      try ch.close catch _ => pure ()
      pure false
  if ok then Std.Http.Server.serveConnection ch handler effCfg extensions

/-- Run the async TCP accept loop for `srv`, releasing permits on error and closing `listener`. -/
private def runAcceptLoop {σ : Type} [Std.Http.Server.Handler σ]
    (srv : TlsServer) (listener : Socket.Server) (sctx : TlsServerCtx)
    (cfg : TlsServerConfig) (effCfg : Std.Http.Config) (handler : σ) : ContextAsync Unit :=
  withCountedTask srv (action := do
    try
      while true do
        let permitAcquired ← match srv.connectionLimit with
          | some limit => await (← limit.acquire); pure true
          | none => pure false
        let accepted? ← try
            pure (Except.ok (← Selectable.one #[
              .case listener.acceptSelector (pure ∘ some),
              .case (← ContextAsync.doneSelector) (fun _ ↦ pure none) ]))
          catch err => pure (Except.error err)
        match accepted? with
        | .error err =>
          releasePermitIf srv.connectionLimit permitAcquired
          if ← ContextAsync.isCancelled then break
          try cfg.onHandlerError err catch _ => pure ()
          srv.context.cancel .shutdown; break
        | .ok none => releasePermitIf srv.connectionLimit permitAcquired; break
        | .ok (some client) =>
          -- Increment before spawning so shutdownAndWait cannot observe activeConnections = 0.
          srv.activeConnections.atomically (modify (· + 1))
          ContextAsync.background <| withCountedTask srv (releasePermit := permitAcquired)
            (action := serveAcceptedTls sctx cfg effCfg handler client)
    finally
      try listener.close catch _ => pure ())

/-- Start an OpenSSL-backed HTTPS/1.1 server for any `Std.Http.Server.Handler`. -/
def startStdTlsServer {σ : Type} [Std.Http.Server.Handler σ]
    (cfg : TlsServerConfig) (handler : σ) : IO TlsServer := do
  let sctx ← TlsServerCtx.new cfg.certPemPath cfg.keyPemPath
  let effCfg := cfg.effectiveHttpConfig
  let bindAddr ← Async.block (resolveBindAddr cfg.host cfg.port)
  let listener ← Socket.Server.mk
  try
    listener.bind bindAddr
    listener.listen cfg.backlog
    listener.noDelay
    let localAddr ← listener.getSockName
    let context ← Std.CancellationContext.new
    let activeConnections ← Std.Mutex.new 1
    let connectionLimit ←
      if effCfg.maxConnections == 0 then pure none
      else some <$> Std.Semaphore.new effCfg.maxConnections
    let shutdownDone ← Std.CancellationToken.new
    let srv : TlsServer :=
      { localAddr, localPort := localAddr.port, context, activeConnections
        connectionLimit, shutdownDone }
    Async.block do
      background ((runAcceptLoop srv listener sctx cfg effCfg handler) srv.context)
    pure srv
  catch err =>
    try listener.close catch _ => pure ()
    throw err

/-- Start an OpenSSL-backed HTTPS/1.1 server for a `PFunctor.Handler IO (HttpWire HttpBody)`. -/
def startTlsServer (cfg : TlsServerConfig) (handler : Handler IO (HttpWire HttpBody)) :
    IO TlsServer :=
  startStdTlsServer cfg (toStdHandler handler cfg.maxBodyBytes cfg.onHandlerError)

/-- Start an OpenSSL-backed HTTPS/1.1 server and block until it shuts down. -/
def serveTlsBlocking (cfg : TlsServerConfig) (handler : Handler IO (HttpWire HttpBody)) :
    IO Unit := do
  let srv ← startTlsServer cfg handler
  srv.waitShutdown

/-- Start an OpenSSL-backed streaming HTTPS/1.1 server (supports chunked bodies and SSE). -/
def startTlsStreamingServer (cfg : TlsServerConfig)
    (handler : StreamingRequest → Async StreamingResponse) : IO TlsServer :=
  startStdTlsServer cfg (toStdStreamingHandler handler cfg.onHandlerError)

/-- Bracket `action` with a running `TlsServer`, propagating action exceptions after shutdown. -/
private def bracketTlsServer {α : Type} (start : IO TlsServer) (action : TlsServer → IO α) :
    IO α := do
  let srv ← start
  let res ←
    try pure (Except.ok (← action srv))
    catch err => pure (Except.error err)
  try srv.shutdownAndWait
  catch shutdownErr =>
    match res with
    | .error actionErr => throw actionErr
    | .ok _ => throw shutdownErr
  match res with
  | .ok val => pure val
  | .error actionErr => throw actionErr

/-- Start an HTTPS/1.1 server, run `action`, and always shut down cleanly before returning. -/
def withTlsServer {α : Type} (cfg : TlsServerConfig) (handler : Handler IO (HttpWire HttpBody))
    (action : TlsServer → IO α) : IO α :=
  bracketTlsServer (startTlsServer cfg handler) action

/-- Start a streaming HTTPS/1.1 server, run `action`, and always shut down cleanly. -/
def withTlsStreamingServer {α : Type} (cfg : TlsServerConfig)
    (handler : StreamingRequest → Async StreamingResponse) (action : TlsServer → IO α) :
    IO α :=
  bracketTlsServer (startTlsStreamingServer cfg handler) action

end PolyFunServer.Tls
