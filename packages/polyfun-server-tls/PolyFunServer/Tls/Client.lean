module

public import PolyFunServer.Http.Client
public import PolyFunServer.Tls.Ffi
public import PolyFunServer.Tls.Config

/-!
# HTTPS/1.1 client runtime backed by OpenSSL

Drives Lean's sans-I/O `Std.Http.Protocol.H1.Machine .sending` over OpenSSL `TlsConn` handles,
reusing `PolyFunServer.Http.Codec` and `PolyFunServer.Http.TransportError`. Peer certificate
chain and hostname/IP verification are enabled by default.
-/

public section

namespace PolyFunServer.Tls

open PFunctor PolyFunServer.Api PolyFunServer.Http Std.Http.Protocol

/-- Drain all immediately pullable response body chunks from an H1 client state machine. -/
private partial def drainRespBody (machine : H1.Machine .sending) (maxBytes : Nat)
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
        if pulled.final then .ok (machine, nextPieces, nextTotal)
        else drainRespBody machine maxBytes nextPieces nextTotal

/-- Send a single HTTP/1.1 request over TLS (OpenSSL) and parse the response. -/
partial def sendHttpsRequest (cfg : TlsClientConfig) (req : HttpRequest HttpBody) :
    IO (Except TransportError (HttpResponse HttpBody)) := do
  let (head, reqBytes) ←
    match toStdRequestHead cfg.effectiveHostHeader req with
    | .ok pair => pure pair
    | .error msg => return .error (.invalidRequest msg)
  let conn ←
    try
      tlsClientConnect cfg.host cfg.port cfg.serverName cfg.caCertPath
        cfg.insecureSkipVerify cfg.ioTimeoutMs
    catch err =>
      return .error (.connectFailed (toString err))
  try
    let wireAllowance :=
      max cfg.h1Config.maxBodySize (cfg.maxResponseBytes + max 4096 cfg.maxResponseBytes)
    let h1Cfg : H1.Config :=
      { cfg.h1Config with
        enableKeepAlive := false
        maxBodySize := wireAllowance
        maxChunkSize := max cfg.h1Config.maxChunkSize cfg.maxResponseBytes }
    let recvSize : UInt32 := max 1 cfg.recvChunkSize
    let m0 : H1.Machine .sending := { config := h1Cfg }
    let m1 := m0.setKnownSize (.fixed reqBytes.size)
    let m2 := if reqBytes.isEmpty then m1 else m1.sendData #[{ data := reqBytes }]
    let m3 := (m2.send head).userClosedBody
    loop conn req recvSize m3 none [] 0 false
  catch err =>
    return .error (.ioError (toString err))
  finally
    tlsClose conn
where
  loop (conn : TlsConn) (req : HttpRequest HttpBody) (recvSize : UInt32)
      (machine : H1.Machine .sending) (respHead? : Option Std.Http.Response.Head)
      (pieces : List ByteArray) (total : Nat) (peerClosed : Bool) :
      IO (Except TransportError (HttpResponse HttpBody)) := do
    let (machine, stepRes) := machine.step
    if !stepRes.output.isEmpty then
      tlsWriteChunks conn stepRes.output.data
    let mut head? := respHead?
    let mut needData := false
    let mut gotNext := false
    for ev in stepRes.events do
      match ev with
      | .endHeaders h =>
        if !h.status.isInterim then head? := some h
      | .needMoreData _ => needData := true
      | .next => gotNext := true
      | .failed .entityTooLarge =>
        return .error (.responseTooLarge cfg.maxResponseBytes)
      | .failed .connectionClosed =>
        let msg := if head?.isNone then errClosedBeforeHeaders else errUnexpectedEof
        return .error (.protocolError msg)
      | .failed err =>
        return .error (.protocolError (toString err))
      | _ => pure ()
    let (machine, pieces, total) ←
      match drainRespBody machine cfg.maxResponseBytes pieces total with
      | .ok triple => pure triple
      | .error err => return .error err
    if machine.failed then
      match machine.error with
      | some .entityTooLarge => return .error (.responseTooLarge cfg.maxResponseBytes)
      | some .connectionClosed =>
        let msg := if head?.isNone then errClosedBeforeHeaders else errUnexpectedEof
        return .error (.protocolError msg)
      | some err => return .error (.protocolError (toString err))
      | none => return .error (.protocolError "HTTP state machine failed")
    let readerDone :=
      gotNext || machine.isReaderComplete || machine.isReaderClosed || machine.halted
    if readerDone then
      match head? with
      | none => return .error (.protocolError errClosedBeforeHeaders)
      | some respHead =>
        let rawBytes := joinReversedChunks pieces total
        let hdrPairs := headersToPairs respHead.headers
        let ct? := (respHead.headers.get? Std.Http.Header.Name.contentType).map (·.value)
        let allowEmptyRaw :=
          respHead.status != .noContent && respHead.status != .notModified && req.method != .head
        match decodeWireBody ct? rawBytes allowEmptyRaw with
        | .error msg => return .error (.invalidResponseBody msg)
        | .ok body =>
          return .ok { status := respHead.status, headers := hdrPairs, body := body }
    else if needData || machine.canPullBody then
      if peerClosed then
        return .error (.protocolError errUnexpectedEof)
      let bytes ← tlsRead conn recvSize
      if bytes.isEmpty then
        loop conn req recvSize machine.noMoreInput head? pieces total true
      else
        loop conn req recvSize (machine.feed bytes) head? pieces total false
    else
      loop conn req recvSize machine head? pieces total peerClosed

/-- `PFunctor.Handler` sending requests over HTTPS/1.1 using OpenSSL. -/
@[expose, simps]
def httpsClient (cfg : TlsClientConfig) :
    Handler (ExceptT TransportError IO) (HttpWire HttpBody) where
  toFun req := ExceptT.mk (sendHttpsRequest cfg req)

end PolyFunServer.Tls
