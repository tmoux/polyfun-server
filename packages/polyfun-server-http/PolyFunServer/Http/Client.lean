module

public import Std.Async.TCP
public import Std.Async.Timer
public import Std.Http.Protocol.H1
public import Std.Http.Transport
public import PolyFunServer.Api.Middleware
public import PolyFunServer.Http.Config
public import PolyFunServer.Http.Codec

/-!
# HTTP/1.1 TCP client runtime

Implements a `PFunctor.Handler (ExceptT TransportError IO) (HttpWire HttpBody)` over
`Std.Async.TCP` driven by Lean's sans-I/O `Std.Http.Protocol.H1.Machine .sending` state
machine (supporting both `Content-Length` and chunked transfer encoding), with connect,
write, per-read, and overall request deadline timeouts plus reusable keep-alive socket
exchange primitives shared with `PolyFunServer.Http.Pool`.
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
  /-- Connect, write, read, or overall request deadline timed out. -/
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
    | .timedOut => "socket operation timed out"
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

/-- Compute the effective timeout (in ms) for the next socket operation given an optional
per-operation timeout and an optional absolute monotonic deadline. Returns `some 0` when the
deadline has already elapsed. -/
def effectiveTimeoutMs (opTimeoutMs? : Option Nat) (deadlineMs? : Option Nat) :
    IO (Option Nat) := do
  match deadlineMs? with
  | none => pure opTimeoutMs?
  | some deadline =>
    let now ← IO.monoMsNow
    if now ≥ deadline then
      pure (some 0)
    else
      let rem := deadline - now
      pure <| some <| match opTimeoutMs? with
        | none => rem
        | some r => min r rem

/-- Compute an absolute monotonic deadline (in ms) from an optional total request timeout. -/
def computeDeadlineMs (requestTimeoutMs? : Option Nat) : IO (Option Nat) := do
  match requestTimeoutMs? with
  | none => pure none
  | some total => pure (some ((← IO.monoMsNow) + total))

/-- Race an `Async (Except TransportError α)` against a cancellable `Std.Async.Sleep` timer,
stopping the timer on completion. Uses an atomic `IO.Ref.swap` claim so `onTimeout` and an `.ok`
return from `op` are mutually exclusive: if the timer claims ownership first, `op` returns
`.error .timedOut` even if it finishes before `onTimeout` completes. Returns `.error .timedOut`
deterministically (without calling `onTimeout`) when `timeoutMs? = some 0`. -/
def withTimeout {α : Type} [Inhabited α] (timeoutMs? : Option Nat)
    (op : Async (Except TransportError α)) (onTimeout : IO Unit := pure ()) :
    Async (Except TransportError α) := do
  match timeoutMs? with
  | none => op
  | some 0 => pure (.error .timedOut)
  | some ms =>
    let claimedRef ← (IO.mkRef false : IO (IO.Ref Bool))
    let sleeper ← Std.Async.Sleep.mk (Std.Time.Millisecond.Offset.ofNat ms)
    try
      let wrappedOp : Async (Except TransportError α) := do
        let res ←
          try
            op
          catch err =>
            let _ ← (claimedRef.swap true : IO Bool)
            throw err
        if ← (claimedRef.swap true : IO Bool) then
          pure (.error .timedOut)
        else
          pure res
      let timer : Async (Except TransportError α) := do
        if ← (claimedRef.get : IO Bool) then
          return .error .timedOut
        let fired ←
          try
            sleeper.wait
            pure true
          catch _ =>
            pure false
        if fired && !(← (claimedRef.swap true : IO Bool)) then
          try (onTimeout : IO Unit) catch _ => pure ()
        pure (.error .timedOut)
      Async.race wrappedOp timer
    finally
      try (claimedRef.swap true : IO Bool) |> fun _ ↦ pure () catch _ => pure ()
      try (sleeper.stop : IO Unit) catch _ => pure ()

/-- Receive up to `recvSize` bytes from `socket`, honoring per-read and total-deadline timeouts. -/
private def recvWithTimeout (socket : Std.Async.TCP.Socket.Client) (recvSize : UInt64)
    (readTimeoutMs? : Option Nat) (deadlineMs? : Option Nat) :
    Async (Except TransportError (Option ByteArray)) := do
  let eff? ← (effectiveTimeoutMs readTimeoutMs? deadlineMs? : IO (Option Nat))
  try
    match eff? with
    | none =>
      let chunk? ← socket.recv? recvSize
      pure (.ok chunk?)
    | some 0 =>
      pure (.error .timedOut)
    | some ms =>
      let timerSel ← Selector.sleep (Std.Time.Millisecond.Offset.ofNat ms)
      Selectable.one #[
        .case (socket.recvSelector recvSize) (fun chunk? ↦ pure (.ok chunk?)),
        .case timerSel (fun () ↦ pure (.error .timedOut))
      ]
  catch err =>
    pure (.error (.ioError (toString err)))

/-- Check whether any `Connection` header line contains the `close` token (case-insensitive). -/
def hasConnectionClose (headers : List (String × String)) : Bool :=
  headers.any fun (k, v) ↦
    normalizeHeaderName k == "connection" &&
      (v.splitOn ",").any fun tok ↦ asciiToLower tok.trimAscii.toString == "close"

/-- Outcome of a single HTTP/1.1 exchange over a connected socket. -/
structure ExchangeOutcome where
  /-- Result of the exchange: `(response, socketReusable)` on success. -/
  result : Except TransportError (HttpResponse HttpBody × Bool)
  /-- Whether any response bytes were received before completion/failure (used by `HttpPool`
  to decide whether retrying on a stale pooled socket is safe). -/
  receivedAnyBytes : Bool

/-- Protocol error message when the peer closes before sending response headers. -/
def errClosedBeforeHeaders : String := "connection closed before response headers"

/-- Protocol error message when the peer hits EOF mid-response. -/
def errUnexpectedEof : String := "unexpected EOF while reading response"

/-- Drive an `H1.Machine .sending` over a connected TCP socket until one complete
HTTP/1.1 response is received or a `TransportError` occurs. Returns `socketReusable = true`
only when keep-alive is enabled on both client config and machine, the peer stayed open,
the reader completed cleanly, and no trailing/pipelined bytes remain buffered. -/
partial def exchangeOverSocket (config : ClientConfig)
    (socket : Std.Async.TCP.Socket.Client) (req : HttpRequest HttpBody)
    (head : Std.Http.Request.Head) (reqBytes : ByteArray)
    (enableKeepAlive : Bool) (deadlineMs? : Option Nat := none) : Async ExchangeOutcome := do
  let effDeadline? ← match deadlineMs? with
    | some d => pure (some d)
    | none => (computeDeadlineMs config.requestTimeoutMs : IO (Option Nat))
  let effKeepAlive := enableKeepAlive && config.h1Config.enableKeepAlive
  let wireAllowance :=
    max config.h1Config.maxBodySize
      (config.maxResponseBytes + max 4096 config.maxResponseBytes)
  let h1Cfg : H1.Config :=
    { config.h1Config with
      enableKeepAlive := effKeepAlive
      maxBodySize := wireAllowance
      maxChunkSize := max config.h1Config.maxChunkSize config.maxResponseBytes }
  let recvSize : UInt64 := max 1 config.recvChunkSize
  let m0 : H1.Machine .sending := { config := h1Cfg }
  let m1 := m0.setKnownSize (.fixed reqBytes.size)
  let m2 := if reqBytes.isEmpty then m1 else m1.sendData #[{ data := reqBytes }]
  let m3 := (m2.send head).userClosedBody
  loop effKeepAlive effDeadline? recvSize m3 none [] 0 false false false
where
  loop (effKeepAlive : Bool) (deadlineMs? : Option Nat) (recvSize : UInt64)
      (machine : H1.Machine .sending) (respHead? : Option Std.Http.Response.Head)
      (pieces : List ByteArray) (total : Nat) (peerClosed : Bool) (gotBytes : Bool)
      (sawClose : Bool) :
      Async ExchangeOutcome := do
    let (machine, stepRes) := machine.step
    if !stepRes.output.isEmpty then
      let sendTimeout? ← (effectiveTimeoutMs config.readTimeoutMs deadlineMs? : IO (Option Nat))
      let doSend : Async (Except TransportError Unit) := do
        try
          Std.Http.Transport.sendAll socket stepRes.output.data
          pure (.ok ())
        catch err =>
          pure (.error (.ioError (toString err)))
      let closeSock : IO Unit := try (socket.close : IO Unit) catch _ => pure ()
      match ← withTimeout sendTimeout? doSend closeSock with
      | .ok () => pure ()
      | .error err => return ⟨.error err, gotBytes⟩
    let mut head? := respHead?
    let mut needData := false
    let mut gotNext := false
    let mut closeSeen := sawClose
    for ev in stepRes.events do
      match ev with
      | .endHeaders h =>
        if !h.status.isInterim then
          head? := some h
      | .needMoreData _ =>
        needData := true
      | .next =>
        gotNext := true
      | .close =>
        closeSeen := true
      | .failed err =>
        match err with
        | .entityTooLarge => return ⟨.error (.responseTooLarge config.maxResponseBytes), gotBytes⟩
        | .connectionClosed =>
          let msg := if head?.isNone then errClosedBeforeHeaders else errUnexpectedEof
          return ⟨.error (.protocolError msg), gotBytes⟩
        | _ => return ⟨.error (.protocolError (toString err)), gotBytes⟩
      | _ => pure ()
    let (machine, pieces, total) ←
      match drainPulledBody machine config.maxResponseBytes pieces total with
      | .ok triple => pure triple
      | .error err => return ⟨.error err, gotBytes⟩
    if machine.failed then
      match machine.error with
      | some .entityTooLarge =>
        return ⟨.error (.responseTooLarge config.maxResponseBytes), gotBytes⟩
      | some .connectionClosed =>
        let msg := if head?.isNone then errClosedBeforeHeaders else errUnexpectedEof
        return ⟨.error (.protocolError msg), gotBytes⟩
      | some err => return ⟨.error (.protocolError (toString err)), gotBytes⟩
      | none => return ⟨.error (.protocolError "HTTP state machine failed"), gotBytes⟩
    let readerDone :=
      gotNext || machine.isReaderComplete || machine.isReaderClosed || machine.halted
    if readerDone then
      match head? with
      | none =>
        return ⟨.error (.protocolError errClosedBeforeHeaders), gotBytes⟩
      | some respHead =>
        let rawBytes := joinReversedChunks pieces total
        let hdrPairs := headersToPairs respHead.headers
        let ct? := (respHead.headers.get? Std.Http.Header.Name.contentType).map (·.value)
        let allowEmptyRaw :=
          respHead.status != .noContent && respHead.status != .notModified && req.method != .head
        match decodeWireBody ct? rawBytes allowEmptyRaw with
        | .error msg => return ⟨.error (.invalidResponseBody msg), gotBytes⟩
        | .ok body =>
          let reusable :=
            effKeepAlive && machine.keepAlive && !peerClosed && !closeSeen &&
              !machine.isReaderClosed && !machine.halted && !machine.canPullBody &&
              machine.reader.remainingBytes == 0 && !hasConnectionClose hdrPairs
          return ⟨.ok ({ status := respHead.status, headers := hdrPairs, body := body }, reusable),
            gotBytes⟩
    else if needData || machine.canPullBody then
      if peerClosed then
        return ⟨.error (.protocolError errUnexpectedEof), gotBytes⟩
      match ← recvWithTimeout socket recvSize config.readTimeoutMs deadlineMs? with
      | .error err => return ⟨.error err, gotBytes⟩
      | .ok (some bytes) =>
        if bytes.isEmpty then
          return ⟨.error (.ioError "zero-byte socket read"), gotBytes⟩
        else
          loop effKeepAlive deadlineMs? recvSize (machine.feed bytes) head? pieces total
            false true closeSeen
      | .ok none =>
        loop effKeepAlive deadlineMs? recvSize machine.noMoreInput head? pieces total
          true gotBytes closeSeen
    else
      loop effKeepAlive deadlineMs? recvSize machine head? pieces total peerClosed gotBytes
        closeSeen

/-- Open and connect a TCP client socket, honoring `connectTimeoutMs?`. Stops the timeout timer
on completion and closes the socket on any error or timeout. -/
def connectSocket (addr : Std.Net.SocketAddress) (connectTimeoutMs? : Option Nat := some 5000) :
    Async (Except TransportError Std.Async.TCP.Socket.Client) := do
  let s ←
    try
      pure (Except.ok (← (TCP.Socket.Client.mk : IO Std.Async.TCP.Socket.Client)))
    catch err =>
      pure (Except.error (TransportError.connectFailed (toString err)))
  match s with
  | .error err => return .error err
  | .ok sock =>
    let doConnect : Async (Except TransportError Unit) := do
      try
        sock.connect addr
        sock.noDelay
        pure (.ok ())
      catch err =>
        pure (.error (.connectFailed (toString err)))
    let closeSock : IO Unit := try (sock.close : IO Unit) catch _ => pure ()
    match ← withTimeout connectTimeoutMs? doConnect closeSock with
    | .ok () => return .ok sock
    | .error err =>
      closeSock
      return .error err

/-- Send a single `HttpRequest HttpBody` over a fresh TCP connection and return the decoded
`HttpResponse`. -/
def sendHttpRequest (config : ClientConfig) (req : HttpRequest HttpBody) :
    IO (Except TransportError (HttpResponse HttpBody)) :=
  match toStdRequestHead config.effectiveHostHeader req with
  | .error msg => pure (.error (.invalidRequest msg))
  | .ok (head, reqBytes) => do
    let deadlineMs? ← computeDeadlineMs config.requestTimeoutMs
    let connTimeout? ← effectiveTimeoutMs config.connectTimeoutMs deadlineMs?
    Async.block do
      match ← connectSocket config.socketAddress connTimeout? with
      | .error err => return .error err
      | .ok sock =>
        try
          let outcome ← exchangeOverSocket config sock req head reqBytes false deadlineMs?
          pure (outcome.result.map Prod.fst)
        finally
          try (sock.close : IO Unit) catch _ => pure ()

/-- Wire-level HTTP/1.1 TCP client as a `PFunctor.Handler` in `ExceptT TransportError IO`. -/
@[expose, simps]
def tcpHttpClient (config : ClientConfig) :
    Handler (ExceptT TransportError IO) (HttpWire HttpBody) where
  toFun req := ExceptT.mk (sendHttpRequest config req)

/-- Derive a curried typed HTTP client for any stateless `ApiSpec PUnit PUnit` backed by
`tcpHttpClient`. -/
def apiClient (api : ApiSpec PUnit PUnit) (config : ClientConfig)
    (hff : api.isFocusFree = true := by rfl) :
    api.ClientT (ExceptT TransportError IO) ClientError :=
  api.toClient ((httpClient api).apply (tcpHttpClient config)) hff

end PolyFunServer.Http
