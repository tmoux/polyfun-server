module

public import Std.Async.TCP
public import Std.Async.Timer
public import Std.Http.Protocol.H1
public import Std.Http.Transport
public import PolyFunServer.Core
public import PolyFunServer.Api.Middleware
public import PolyFunServer.Http.Config
public import PolyFunServer.Http.Codec

/-!
# HTTP/1.1 TCP client runtime

Implements a `PFunctor.Handler (ExceptT TransportError IO) (HttpWire HttpBody)` over
`Std.Async.TCP` driven by Lean's sans-I/O `Std.Http.Protocol.H1.Machine .sending` state
machine (supporting both `Content-Length` and chunked transfer encoding).
-/

public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Api Std.Async Std.Http.Protocol

/-- Transport-level errors returned by the TCP HTTP/1.1 client. -/
inductive TransportError where
  /-- Request could not be serialized to valid HTTP/1.1 headers. -/
  | invalidRequest (detail : String)
  /-- Failed to establish a TCP connection to the target address. -/
  | connectFailed (detail : String)
  /-- Socket read timed out before receiving a complete response. -/
  | timedOut
  /-- Socket read/write failure during the exchange. -/
  | ioError (detail : String)
  /-- HTTP/1.1 framing or protocol violation from the remote peer. -/
  | protocolError (detail : String)
  /-- Response body exceeded `ClientConfig.maxResponseBytes`. -/
  | responseTooLarge (limit : Nat)
  /-- Response declared JSON content-type but payload could not be decoded. -/
  | invalidResponseBody (detail : String)
  deriving DecidableEq, Repr

instance : ToString TransportError where
  toString
    | .invalidRequest d => s!"invalid request: {d}"
    | .connectFailed d => s!"connect failed: {d}"
    | .timedOut => "socket read timed out"
    | .ioError d => s!"I/O error: {d}"
    | .protocolError d => s!"HTTP protocol error: {d}"
    | .responseTooLarge n => s!"response body exceeded limit of {n} bytes"
    | .invalidResponseBody d => s!"invalid response body: {d}"

/-- Drain all immediately pullable body chunks from an H1 client state machine. -/
private partial def drainPulledBody (machine : H1.Machine .sending) (maxBytes : Nat)
    (pieces : List ByteArray) (total : Nat) :
    Except TransportError (H1.Machine .sending × List ByteArray × Nat) :=
  if !machine.canPullBodyNow then
    .ok (machine, pieces, total)
  else
    let (machine, pulled?) := machine.pullBody
    match pulled? with
    | none => .ok (machine, pieces, total)
    | some pulled =>
      let data := pulled.chunk.data
      let nextTotal := total + data.size
      if nextTotal > maxBytes then
        .error (.responseTooLarge maxBytes)
      else
        let nextPieces := if data.isEmpty then pieces else data :: pieces
        if pulled.final then
          .ok (machine, nextPieces, nextTotal)
        else
          drainPulledBody machine maxBytes nextPieces nextTotal

/-- Receive up to `recvSize` bytes from `socket`, honoring an optional per-read timeout. -/
private def recvWithTimeout (socket : Std.Async.TCP.Socket.Client) (recvSize : UInt64)
    (timeoutMs? : Option Nat) : Async (Except TransportError (Option ByteArray)) := do
  try
    match timeoutMs? with
    | none =>
      let chunk? ← socket.recv? recvSize
      pure (.ok chunk?)
    | some ms =>
      let timerSel ← Selector.sleep (Std.Time.Millisecond.Offset.ofNat ms)
      Selectable.one #[
        .case (socket.recvSelector recvSize) (fun chunk? ↦ pure (.ok chunk?)),
        .case timerSel (fun () ↦ pure (.error .timedOut))
      ]
  catch err =>
    pure (.error (.ioError (toString err)))

/-- Drive an `H1.Machine .sending` over a connected TCP socket until one complete
HTTP/1.1 response is received or a `TransportError` occurs. -/
private partial def exchangeOverSocket (config : ClientConfig)
    (socket : Std.Async.TCP.Socket.Client) (req : HttpRequest HttpBody)
    (head : Std.Http.Request.Head) (reqBytes : ByteArray) :
    Async (Except TransportError (HttpResponse HttpBody)) := do
  let wireAllowance :=
    max config.h1Config.maxBodySize
      (config.maxResponseBytes + max 4096 config.maxResponseBytes)
  let h1Cfg : H1.Config :=
    { config.h1Config with
      enableKeepAlive := false
      maxBodySize := wireAllowance
      maxChunkSize := max config.h1Config.maxChunkSize config.maxResponseBytes }
  let recvSize : UInt64 := max 1 config.recvChunkSize
  let m0 : H1.Machine .sending := { config := h1Cfg }
  let m1 := m0.setKnownSize (.fixed reqBytes.size)
  let m2 := if reqBytes.isEmpty then m1 else m1.sendData #[{ data := reqBytes }]
  let m3 := (m2.send head).userClosedBody
  loop recvSize m3 none [] 0 false
where
  loop (recvSize : UInt64) (machine : H1.Machine .sending)
      (respHead? : Option Std.Http.Response.Head)
      (pieces : List ByteArray) (total : Nat) (peerClosed : Bool) :
      Async (Except TransportError (HttpResponse HttpBody)) := do
    let (machine, stepRes) := machine.step
    if !stepRes.output.isEmpty then
      try
        Std.Http.Transport.sendAll socket stepRes.output.data
      catch err =>
        return .error (.ioError (toString err))
    let mut head? := respHead?
    let mut needData := false
    for ev in stepRes.events do
      match ev with
      | .endHeaders h =>
        if !h.status.isInterim then
          head? := some h
      | .needMoreData _ =>
        needData := true
      | .failed err =>
        match err with
        | .entityTooLarge => return .error (.responseTooLarge config.maxResponseBytes)
        | _ => return .error (.protocolError (toString err))
      | _ => pure ()
    let (machine, pieces, total) ←
      match drainPulledBody machine config.maxResponseBytes pieces total with
      | .ok triple => pure triple
      | .error err => return .error err
    if machine.failed then
      match machine.error with
      | some .entityTooLarge => return .error (.responseTooLarge config.maxResponseBytes)
      | some err => return .error (.protocolError (toString err))
      | none => return .error (.protocolError "HTTP state machine failed")
    let readerDone := machine.isReaderComplete || machine.isReaderClosed || machine.halted
    if readerDone then
      match head? with
      | none => return .error (.protocolError "connection closed before response headers")
      | some respHead =>
        let rawBytes := joinReversedChunks pieces total
        let ct? := (respHead.headers.get? Std.Http.Header.Name.contentType).map (·.value)
        let allowEmptyRaw :=
          respHead.status != .noContent && respHead.status != .notModified && req.method != .head
        match decodeWireBody ct? rawBytes allowEmptyRaw with
        | .error msg => return .error (.invalidResponseBody msg)
        | .ok body =>
          return .ok
            { status := respHead.status
              headers := headersToPairs respHead.headers
              body := body }
    else if needData || machine.canPullBody then
      if peerClosed then
        return .error (.protocolError "unexpected EOF while reading response")
      match ← recvWithTimeout socket recvSize config.readTimeoutMs with
      | .error err => return .error err
      | .ok (some bytes) =>
        if bytes.isEmpty then
          return .error (.ioError "zero-byte socket read")
        else
          loop recvSize (machine.feed bytes) head? pieces total false
      | .ok none =>
        loop recvSize machine.noMoreInput head? pieces total true
    else
      loop recvSize machine head? pieces total peerClosed

/-- Open and connect a TCP client socket, closing it if `connect` or `noDelay` fails. -/
private def connectSocket (addr : Std.Net.SocketAddress) :
    Async (Except TransportError Std.Async.TCP.Socket.Client) := do
  let s ←
    try
      pure (Except.ok (← (TCP.Socket.Client.mk : IO Std.Async.TCP.Socket.Client)))
    catch err =>
      pure (Except.error (TransportError.connectFailed (toString err)))
  match s with
  | .error err => return .error err
  | .ok sock =>
    try
      sock.connect addr
      sock.noDelay
      return .ok sock
    catch err =>
      try (sock.close : IO Unit) catch _ => pure ()
      return .error (.connectFailed (toString err))

/-- Send a single `HttpRequest HttpBody` over TCP and return the decoded `HttpResponse`. -/
def sendHttpRequest (config : ClientConfig) (req : HttpRequest HttpBody) :
    IO (Except TransportError (HttpResponse HttpBody)) :=
  match toStdRequestHead config.effectiveHostHeader req with
  | .error msg => pure (.error (.invalidRequest msg))
  | .ok (head, reqBytes) =>
    Async.block do
      match ← connectSocket config.socketAddress with
      | .error err => return .error err
      | .ok sock =>
        try
          exchangeOverSocket config sock req head reqBytes
        finally
          try (sock.close : IO Unit) catch _ => pure ()

/-- Wire-level HTTP/1.1 TCP client as a `PFunctor.Handler` in `ExceptT TransportError IO`. -/
@[expose, simps]
def tcpHttpClient (config : ClientConfig) :
    Handler (ExceptT TransportError IO) (HttpWire HttpBody) where
  toFun req := ExceptT.mk (sendHttpRequest config req)

/-- Derive a curried typed HTTP client for any stateless `ApiSpec PUnit PUnit` backed by
`tcpHttpClient`. -/
def apiClient (api : ApiSpec PUnit PUnit) (config : ClientConfig) :
    api.ClientT (ExceptT TransportError IO) ClientError :=
  api.toClient ((httpClient api).apply (tcpHttpClient config))

end PolyFunServer.Http
