module

public import Std.Async.DNS
public import Std.Async.TCP
public import Std.Async.Timer
public import Std.Http.Protocol.H1
public import Std.Http.Transport
public import PolyFunServer.Api.Middleware
public import PolyFunServer.Http.Config
public import PolyFunServer.Http.Codec

/-!
# HTTP/1.1 Async transport client runtime

Implements an `Async` HTTP/1.1 client parameterized over `[Std.Http.Transport t]`, driven by
Lean's sans-I/O `Std.Http.Protocol.H1.Machine .sending` state machine, with race-free
cancellable timeouts, asynchronous DNS resolution via `Std.Async.DNS.getAddrInfo`, bounded
wire body allowances, and reusable keep-alive exchange primitives shared with
`PolyFunServer.Http.Pool`.
-/

public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Api Std.Async Std.Http.Protocol

/-- Transport-level errors returned by the HTTP/1.1 client. -/
inductive TransportError where
  /-- Request could not be serialized to valid HTTP/1.1 headers. -/
  | invalidRequest (detail : String)
  /-- Failed to resolve or connect to the target address. -/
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
  if !machine.canPullBodyNow then .ok (machine, pieces, total)
  else
    let (machine, pulled?) := machine.pullBody
    match pulled? with
    | none => .ok (machine, pieces, total)
    | some pulled =>
      let data := pulled.chunk.data
      let nextTotal := total + data.size
      if nextTotal > maxBytes then .error (.responseTooLarge maxBytes)
      else
        let nextPieces := if data.isEmpty then pieces else data :: pieces
        if pulled.final then .ok (machine, nextPieces, nextTotal)
        else drainPulledBody machine maxBytes nextPieces nextTotal

/-- Compute the effective timeout (in ms) for the next operation given an optional per-operation
timeout and an optional absolute monotonic deadline (`some 0` when elapsed). -/
def effectiveTimeoutMs (opTimeoutMs? : Option Nat) (deadlineMs? : Option Nat) :
    IO (Option Nat) := do
  match deadlineMs? with
  | none => pure opTimeoutMs?
  | some deadline =>
    let now ← IO.monoMsNow
    if now ≥ deadline then pure (some 0)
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
stopping the timer on completion. Uses a single `IO.Promise` guarded by an atomic `IO.Ref.swap`
claim so at most one branch wins: once `op` claims ownership, the timer can neither invoke
`onTimeout` nor return `.timedOut`. Returns `.error .timedOut` immediately for `some 0`. -/
def withTimeout {α : Type} (timeoutMs? : Option Nat)
    (op : Async (Except TransportError α)) (onTimeout : IO Unit := pure ()) :
    Async (Except TransportError α) := do
  match timeoutMs? with
  | none => op
  | some 0 => pure (.error .timedOut)
  | some ms =>
    let claimedRef ← (IO.mkRef false : IO (IO.Ref Bool))
    let prom ← (IO.Promise.new (α := Except IO.Error (Except TransportError α)) : IO _)
    let sleeper ← Std.Async.Sleep.mk (Std.Time.Millisecond.Offset.ofNat ms)
    try
      Std.Async.background do
        try
          let res ← op
          if !(← (claimedRef.swap true : IO Bool)) then prom.resolve (.ok res)
        catch err =>
          if !(← (claimedRef.swap true : IO Bool)) then prom.resolve (.error err)
      Std.Async.background do
        let fired ← try sleeper.wait; pure true catch _ => pure false
        if fired && !(← (claimedRef.swap true : IO Bool)) then
          try (onTimeout : IO Unit) catch _ => pure ()
          prom.resolve (.ok (.error .timedOut))
      Async.ofPromise (pure prom)
    finally
      try (claimedRef.swap true : IO Bool) |> fun _ ↦ pure () catch _ => pure ()
      try (sleeper.stop : IO Unit) catch _ => pure ()

/-- Receive up to `recvSize` bytes from `conn`, honoring per-read and total-deadline timeouts.
Transports with non-application control frames or partial records may yield `some #[]` from
`recvSelector`; wait again within the same fixed deadline up to a bounded retry count. -/
private def recvWithTimeout {t : Type} [Std.Http.Transport t] (conn : t) (recvSize : UInt64)
    (readTimeoutMs? : Option Nat) (deadlineMs? : Option Nat) :
    Async (Except TransportError (Option ByteArray)) := do
  let eff? ← (effectiveTimeoutMs readTimeoutMs? deadlineMs? : IO (Option Nat))
  try
    match eff? with
    | none => pure (.ok (← Std.Http.Transport.recv conn recvSize))
    | some 0 => pure (.error .timedOut)
    | some ms =>
      let readEnd := (← IO.monoMsNow) + ms
      for _ in [0:32768] do
        let now ← IO.monoMsNow
        if now ≥ readEnd then return .error .timedOut
        let rem := min (readEnd - now) (UInt64.size - 1)
        let timerSel ← Selector.sleep (Std.Time.Millisecond.Offset.ofNat rem)
        let sel := Std.Http.Transport.recvSelector conn recvSize
        match ← Selectable.one #[
          .case sel (fun chunk? ↦ pure (some chunk?)),
          .case timerSel (fun () ↦ pure none)
        ] with
        | none => return .error .timedOut
        | some none => return .ok none
        | some (some bs) => if !bs.isEmpty then return .ok (some bs)
      return .error (.ioError "exceeded empty-read retry limit")
  catch err =>
    pure (.error (.ioError (toString err)))

/-- Check whether any `Connection` header line contains the `close` token (case-insensitive). -/
def hasConnectionClose (headers : List (String × String)) : Bool :=
  headers.any fun (k, v) ↦
    normalizeHeaderName k == "connection" &&
      (v.splitOn ",").any fun tok ↦ asciiToLower tok.trimAscii.toString == "close"

/-- Outcome of a single HTTP/1.1 exchange over a connected transport. -/
structure ExchangeOutcome where
  /-- Result of the exchange: `(response, transportReusable)` on success. -/
  result : Except TransportError (HttpResponse HttpBody × Bool)
  /-- Whether any response bytes were received before completion/failure. -/
  receivedAnyBytes : Bool

/-- Protocol error message when the peer closes before sending response headers. -/
def errClosedBeforeHeaders : String := "connection closed before response headers"

/-- Protocol error message when the peer hits EOF mid-response. -/
def errUnexpectedEof : String := "unexpected EOF while reading response"

private def mapH1Error (maxBytes : Nat) (hasHeaders : Bool) (err : H1.Error) : TransportError :=
  match err with
  | .entityTooLarge => .responseTooLarge maxBytes
  | .connectionClosed =>
    .protocolError (if hasHeaders then errUnexpectedEof else errClosedBeforeHeaders)
  | _ => .protocolError (toString err)

private structure ClientStepState where
  head? : Option Std.Http.Response.Head
  needData : Bool := false
  gotNext : Bool := false
  sawClose : Bool

private def processClientEvents (maxBytes : Nat) (events : Array (H1.Event .sending))
    (initHead? : Option Std.Http.Response.Head) (initClose : Bool) :
    Except TransportError ClientStepState := Id.run do
  let mut st : ClientStepState := { head? := initHead?, sawClose := initClose }
  for ev in events do
    match ev with
    | .endHeaders h => if !h.status.isInterim then st := { st with head? := some h }
    | .needMoreData _ => st := { st with needData := true }
    | .next => st := { st with gotNext := true }
    | .close => st := { st with sawClose := true }
    | .failed err => return .error (mapH1Error maxBytes st.head?.isSome err)
    | _ => pure ()
  return .ok st

private def sendMachineOutput {t : Type} [Std.Http.Transport t] (config : ClientConfig)
    (conn : t) (output : Array ByteArray) (deadlineMs? : Option Nat) :
    Async (Except TransportError Unit) := do
  if output.isEmpty then return .ok ()
  let sendTimeout? ← (effectiveTimeoutMs config.readTimeoutMs deadlineMs? : IO (Option Nat))
  let doSend : Async (Except TransportError Unit) := do
    try
      Std.Http.Transport.sendAll conn output
      pure (.ok ())
    catch err =>
      pure (.error (.ioError (toString err)))
  let closeConn : IO Unit := try (Std.Http.Transport.close conn : IO Unit) catch _ => pure ()
  withTimeout sendTimeout? doSend closeConn

private def finalizeClientResponse (req : HttpRequest HttpBody) (effKeepAlive : Bool)
    (machine : H1.Machine .sending) (head? : Option Std.Http.Response.Head)
    (pieces : List ByteArray) (total : Nat) (peerClosed sawClose gotBytes : Bool) :
    ExchangeOutcome :=
  match head? with
  | none => ⟨.error (.protocolError errClosedBeforeHeaders), gotBytes⟩
  | some respHead =>
    let rawBytes := joinReversedChunks pieces total
    let hdrPairs := headersToPairs respHead.headers
    let ct? := (respHead.headers.get? Std.Http.Header.Name.contentType).map (·.value)
    let allowEmptyRaw :=
      respHead.status != .noContent && respHead.status != .notModified && req.method != .head
    match decodeWireBody ct? rawBytes allowEmptyRaw with
    | .error msg => ⟨.error (.invalidResponseBody msg), gotBytes⟩
    | .ok body =>
      let reusable :=
        effKeepAlive && machine.keepAlive && !peerClosed && !sawClose &&
          !machine.isReaderClosed && !machine.halted && !machine.canPullBody &&
          machine.reader.remainingBytes == 0 && !hasConnectionClose hdrPairs
      ⟨.ok ({ status := respHead.status, headers := hdrPairs, body := body }, reusable), gotBytes⟩

private partial def exchangeLoop {t : Type} [Std.Http.Transport t] (config : ClientConfig)
    (conn : t) (req : HttpRequest HttpBody) (effKeepAlive : Bool)
    (deadlineMs? : Option Nat) (recvSize : UInt64) (machine : H1.Machine .sending)
    (respHead? : Option Std.Http.Response.Head) (pieces : List ByteArray) (total : Nat)
    (peerClosed gotBytes sawClose : Bool) : Async ExchangeOutcome := do
  let (machine, stepRes) := machine.step
  match ← sendMachineOutput config conn stepRes.output.data deadlineMs? with
  | .error err => return ⟨.error err, gotBytes⟩
  | .ok () => pure ()
  let stepSt ← match processClientEvents config.maxResponseBytes stepRes.events respHead? sawClose
    with
    | .ok s => pure s
    | .error err => return ⟨.error err, gotBytes⟩
  let (machine, pieces, total) ←
    match drainPulledBody machine config.maxResponseBytes pieces total with
    | .ok triple => pure triple
    | .error err => return ⟨.error err, gotBytes⟩
  if machine.failed then
    let err := match machine.error with
      | some e => mapH1Error config.maxResponseBytes stepSt.head?.isSome e
      | none => .protocolError "HTTP state machine failed"
    return ⟨.error err, gotBytes⟩
  let done := stepSt.gotNext || machine.isReaderComplete || machine.isReaderClosed || machine.halted
  if done then
    return finalizeClientResponse req effKeepAlive machine stepSt.head? pieces total
      peerClosed stepSt.sawClose gotBytes
  if !(stepSt.needData || machine.canPullBody) then
    return ← exchangeLoop config conn req effKeepAlive deadlineMs? recvSize machine stepSt.head?
      pieces total peerClosed gotBytes stepSt.sawClose
  if peerClosed then return ⟨.error (.protocolError errUnexpectedEof), gotBytes⟩
  match ← recvWithTimeout conn recvSize config.readTimeoutMs deadlineMs? with
  | .error err => return ⟨.error err, gotBytes⟩
  | .ok (some bytes) =>
    if bytes.isEmpty then return ⟨.error (.ioError "zero-byte socket read"), gotBytes⟩
    exchangeLoop config conn req effKeepAlive deadlineMs? recvSize (machine.feed bytes)
      stepSt.head? pieces total false true stepSt.sawClose
  | .ok none =>
    exchangeLoop config conn req effKeepAlive deadlineMs? recvSize machine.noMoreInput
      stepSt.head? pieces total true gotBytes stepSt.sawClose

/-- Drive an `H1.Machine .sending` over any `[Std.Http.Transport t]` until one complete
HTTP/1.1 response is received or a `TransportError` occurs. -/
def exchangeOverTransport {t : Type} [Std.Http.Transport t] (config : ClientConfig)
    (conn : t) (req : HttpRequest HttpBody)
    (head : Std.Http.Request.Head) (reqBytes : ByteArray)
    (enableKeepAlive : Bool) (deadlineMs? : Option Nat := none) : Async ExchangeOutcome := do
  let effDeadline? ← match deadlineMs? with
    | some d => pure (some d)
    | none => (computeDeadlineMs config.requestTimeoutMs : IO (Option Nat))
  let effKeepAlive := enableKeepAlive && config.h1Config.enableKeepAlive
  let h1Cfg : H1.Config :=
    { config.h1Config with
      enableKeepAlive := effKeepAlive
      maxBodySize := wireBodyAllowance config.maxResponseBytes
      maxChunkSize := max 4096 (min config.h1Config.maxChunkSize config.maxResponseBytes) }
  let recvSize : UInt64 := max 1 config.recvChunkSize
  let m0 : H1.Machine .sending := { config := h1Cfg }
  let m1 := m0.setKnownSize (.fixed reqBytes.size)
  let m2 := if reqBytes.isEmpty then m1 else m1.sendData #[{ data := reqBytes }]
  let m3 := (m2.send head).userClosedBody
  exchangeLoop config conn req effKeepAlive effDeadline? recvSize m3 none [] 0 false false false

/-- TCP-specialized alias for `exchangeOverTransport`. -/
abbrev exchangeOverSocket : ClientConfig → Std.Async.TCP.Socket.Client → HttpRequest HttpBody →
    Std.Http.Request.Head → ByteArray → Bool → Option Nat → Async ExchangeOutcome :=
  @exchangeOverTransport Std.Async.TCP.Socket.Client _

private def stripHostBrackets (s : String) : String :=
  if s.startsWith "[" && s.endsWith "]" && s.length ≥ 2 then
    ((s.drop 1).dropEnd 1).toString
  else
    s

/-- Resolve `config`'s target endpoint into one or more `SocketAddress` values, using literal
IP parsing when possible and `Std.Async.DNS.getAddrInfo` for hostnames. -/
def resolveTarget (config : ClientConfig) :
    Async (Except TransportError (Array Std.Net.SocketAddress)) := do
  match config.hostName? with
  | none => return .ok #[config.socketAddress]
  | some raw =>
    let host := stripHostBrackets raw.trimAscii.toString
    if host.isEmpty then return .error (.connectFailed "empty hostname")
    if let some v4 := Std.Net.IPv4Addr.ofString host then
      return .ok #[.v4 ⟨v4, config.port⟩]
    if let some v6 := Std.Net.IPv6Addr.ofString host then
      return .ok #[.v6 ⟨v6, config.port⟩]
    try
      let ips ← Std.Async.DNS.getAddrInfo host (toString config.port)
      if ips.isEmpty then return .error (.connectFailed s!"DNS returned no addresses for '{host}'")
      return .ok (ips.map fun ip ↦ mkSocketAddress ip config.port)
    catch err =>
      return .error (.connectFailed s!"DNS resolution failed for '{host}': {err}")

/-- Open and connect a TCP client socket, honoring `connectTimeoutMs?`. Stops the timeout timer
on completion and closes the socket on any error or timeout. -/
def connectSocket (addr : Std.Net.SocketAddress) (connectTimeoutMs? : Option Nat := some 5000) :
    Async (Except TransportError Std.Async.TCP.Socket.Client) := do
  let s ← try pure (Except.ok (← (TCP.Socket.Client.mk : IO Std.Async.TCP.Socket.Client)))
          catch err => pure (Except.error (TransportError.connectFailed (toString err)))
  match s with
  | .error err => return .error err
  | .ok sock =>
    let doConnect : Async (Except TransportError Unit) := do
      try sock.connect addr; sock.noDelay; pure (.ok ())
      catch err => pure (.error (.connectFailed (toString err)))
    let closeSock : IO Unit := try (sock.close : IO Unit) catch _ => pure ()
    match ← withTimeout connectTimeoutMs? doConnect closeSock with
    | .ok () => return .ok sock
    | .error err => closeSock; return .error err

/-- Resolve `config` and connect to the first reachable address within a single deadline. -/
def connectTarget (config : ClientConfig)
    (connectTimeoutMs? : Option Nat := config.connectTimeoutMs) :
    Async (Except TransportError Std.Async.TCP.Socket.Client) := do
  let deadlineMs? ← (computeDeadlineMs connectTimeoutMs? : IO (Option Nat))
  let addrs ← match ← withTimeout connectTimeoutMs? (resolveTarget config) with
    | .ok list => pure list
    | .error err => return .error err
  let mut lastErr : TransportError := .connectFailed "no target addresses available"
  for addr in addrs do
    let rem? ← (effectiveTimeoutMs connectTimeoutMs? deadlineMs? : IO (Option Nat))
    if rem? == some 0 then return .error .timedOut
    match ← connectSocket addr rem? with
    | .ok sock => return .ok sock
    | .error .timedOut => return .error .timedOut
    | .error err => lastErr := err
  return .error lastErr

/-- Send a single `HttpRequest HttpBody` over an already-connected `[Std.Http.Transport t]`,
sending `Connection: close` (`enableKeepAlive := false`). -/
def sendRequestOverTransport {t : Type} [Std.Http.Transport t] (config : ClientConfig)
    (conn : t) (req : HttpRequest HttpBody) :
    Async (Except TransportError (HttpResponse HttpBody)) := do
  match toStdRequestHead config.effectiveHostHeader req with
  | .error msg => return .error (.invalidRequest msg)
  | .ok (head, reqBytes) =>
    let outcome ← exchangeOverTransport config conn req head reqBytes false none
    return outcome.result.map Prod.fst

/-- Send a single `HttpRequest HttpBody` asynchronously over a fresh TCP connection. -/
def sendHttpRequestAsync (config : ClientConfig) (req : HttpRequest HttpBody) :
    Async (Except TransportError (HttpResponse HttpBody)) := do
  match toStdRequestHead config.effectiveHostHeader req with
  | .error msg => return .error (.invalidRequest msg)
  | .ok (head, reqBytes) =>
    let deadlineMs? ← (computeDeadlineMs config.requestTimeoutMs : IO (Option Nat))
    let connTimeout? ← (effectiveTimeoutMs config.connectTimeoutMs deadlineMs? : IO (Option Nat))
    match ← connectTarget config connTimeout? with
    | .error err => return .error err
    | .ok sock =>
      try
        let outcome ← exchangeOverTransport config sock req head reqBytes false deadlineMs?
        return outcome.result.map Prod.fst
      finally
        try (sock.close : IO Unit) catch _ => pure ()

/-- Send a single `HttpRequest HttpBody` over a fresh TCP connection and return the decoded
`HttpResponse`. -/
def sendHttpRequest (config : ClientConfig) (req : HttpRequest HttpBody) :
    IO (Except TransportError (HttpResponse HttpBody)) :=
  Async.block (sendHttpRequestAsync config req)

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
