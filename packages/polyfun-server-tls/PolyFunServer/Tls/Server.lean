module

public import PolyFunServer.Core
public import PolyFunServer.Http.Codec
public import PolyFunServer.Tls.Ffi
public import PolyFunServer.Tls.Config

/-!
# HTTPS/1.1 server runtime backed by OpenSSL

Drives Lean's sans-I/O `Std.Http.Protocol.H1.Machine .receiving` over accepted OpenSSL `TlsConn`
handles, reusing `PolyFunServer.Http.Codec` for wire conversion, enforcing `maxBodyBytes`
(`413 Payload Too Large`), populating `HttpRequest.remoteAddr`, and shutting down cleanly.
-/

public section

namespace PolyFunServer.Tls

open PFunctor PolyFunServer.Api PolyFunServer.Http Std.Http.Protocol

/-- Drain all immediately pullable request body chunks from an H1 server state machine. -/
private partial def drainReqBody (machine : H1.Machine .receiving) (maxBytes : Nat)
    (pieces : List ByteArray) (total : Nat) :
    Except Unit (H1.Machine .receiving × List ByteArray × Nat) :=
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
        .error ()
      else
        let nextPieces := if data.isEmpty then pieces else data :: pieces
        if pulled.final then .ok (machine, nextPieces, nextTotal)
        else drainReqBody machine maxBytes nextPieces nextTotal

/-- Serialize a pure `HttpResponse HttpBody` into `(Response.Head, payloadBytes)`. -/
private def toStdResponseHead (resp : HttpResponse HttpBody) :
    Std.Http.Response.Head × ByteArray :=
  let (bytes, defaultCt?) := encodeWireBody resp.body
  let baseHeaders := stripFramingHeaders (pairsToHeaders resp.headers)
  let headers :=
    match defaultCt? with
    | some ct =>
      if baseHeaders.contains Std.Http.Header.Name.contentType then baseHeaders
      else (baseHeaders.insert? "content-type" ct).getD baseHeaders
    | none => baseHeaders
  ({ status := resp.status, version := .v11, headers := headers }, bytes)

/-- Write an HTTP/1.1 response onto `conn` using a fresh response writer step. Rejects `1xx`
interim statuses cleanly by substituting `500 Internal Server Error`. -/
private partial def writeResponse (machine : H1.Machine .receiving) (conn : TlsConn)
    (resp : HttpResponse HttpBody) : IO (H1.Machine .receiving) := do
  let safeResp :=
    if resp.status.isInformational then
      (HttpError.internalServerError "handler returned interim 1xx status").toHttpResponse
    else
      resp
  let (respHead, respBytes) := toStdResponseHead safeResp
  let m1 := machine.setKnownSize (.fixed respBytes.size)
  let m2 := if respBytes.isEmpty then m1 else m1.sendData #[{ data := respBytes }]
  let m3 := (m2.send respHead).userClosedBody
  flush m3
where
  flush (m : H1.Machine .receiving) : IO (H1.Machine .receiving) := do
    let (m', stepRes) := m.step
    if !stepRes.output.isEmpty then
      tlsWriteChunks conn stepRes.output.data
      flush m'
    else
      pure m'

/-- Handle a single HTTP/1.1 request/response exchange on an accepted `TlsConn`. -/
private partial def serveConnection (cfg : TlsServerConfig)
    (handler : Handler IO (HttpWire HttpBody)) (conn : TlsConn) (peerAddr : String) : IO Unit := do
  let wireAllowance :=
    max cfg.h1Config.maxBodySize (cfg.maxBodyBytes + max 4096 cfg.maxBodyBytes)
  let h1Cfg : H1.Config :=
    { cfg.h1Config with
      enableKeepAlive := false
      maxBodySize := wireAllowance
      maxChunkSize := max cfg.h1Config.maxChunkSize cfg.maxBodyBytes }
  let recvSize : UInt32 := max 1 cfg.recvChunkSize
  let m0 : H1.Machine .receiving := { config := h1Cfg }
  try
    tlsConnHandshake conn
    loop recvSize m0 none [] 0 false
  catch _ =>
    pure ()
  finally
    tlsClose conn
where
  loop (recvSize : UInt32) (machine : H1.Machine .receiving)
      (reqHead? : Option Std.Http.Request.Head) (pieces : List ByteArray) (total : Nat)
      (peerClosed : Bool) : IO Unit := do
    let (machine, stepRes) := machine.step
    if !stepRes.output.isEmpty then
      tlsWriteChunks conn stepRes.output.data
    let mut head? := reqHead?
    let mut needData := false
    let mut gotNext := false
    let mut sawContinue := false
    for ev in stepRes.events do
      match ev with
      | .endHeaders h => head? := some h
      | .needMoreData _ => needData := true
      | .next => gotNext := true
      | .«continue» => sawContinue := true
      | .failed .entityTooLarge =>
        return
      | .failed _ => return
      | _ => pure ()
    if sawContinue then
      loop recvSize (machine.canContinue .«continue») head? pieces total peerClosed
      return
    let (machine, pieces, total) ←
      match drainReqBody machine cfg.maxBodyBytes pieces total with
      | .ok triple => pure triple
      | .error () =>
        let err := HttpError.payloadTooLarge
          s!"request body exceeds maximum size of {cfg.maxBodyBytes} bytes"
        let _ ← writeResponse machine conn err.toHttpResponse
        return
    if machine.failed then
      let (_, errRes) := machine.step
      if !errRes.output.isEmpty then
        tlsWriteChunks conn errRes.output.data
      return
    let readerDone :=
      gotNext || machine.isReaderComplete || machine.isReaderClosed || machine.halted
    if readerDone then
      match head? with
      | none => return
      | some reqHead =>
        match reqHead.uri with
        | .asteriskForm =>
          let _ ← writeResponse machine conn
            (HttpError.badRequest "asterisk-form request target is not supported").toHttpResponse
        | _ =>
          let ct? := (reqHead.headers.get? Std.Http.Header.Name.contentType).map (·.value)
          let rawBytes := joinReversedChunks pieces total
          match decodeWireBody ct? rawBytes with
          | .error msg =>
            let _ ← writeResponse machine conn (HttpError.badRequest msg).toHttpResponse
          | .ok body =>
            let wireReq := fromStdRequestHead reqHead body (some peerAddr)
            let wireResp ←
              try
                (handler wireReq : IO (HttpResponse HttpBody))
              catch err =>
                try cfg.onHandlerError err catch _ => pure ()
                pure (HttpError.internalServerError "internal server error").toHttpResponse
            let _ ← writeResponse machine conn wireResp
    else if needData || machine.canPullBody then
      if peerClosed then return
      let bytes ← tlsRead conn recvSize
      if bytes.isEmpty then
        loop recvSize machine.noMoreInput head? pieces total true
      else
        loop recvSize (machine.feed bytes) head? pieces total false
    else
      loop recvSize machine head? pieces total peerClosed

/-- Running OpenSSL-backed HTTPS/1.1 server handle. -/
structure TlsServer where
  /-- Bound local TCP port (useful when `TlsServerConfig.port = 0`). -/
  localPort : UInt16
  /-- Internal listening socket handle. -/
  listener : TlsListener
  /-- Internal shutdown flag stopping the accept loop. -/
  stopping : IO.Ref Bool
  /-- Background accept-loop task. -/
  acceptTask : Task (Except IO.Error Unit)

/-- Signal `srv` to stop accepting new connections and close its listening socket. -/
def TlsServer.shutdown (srv : TlsServer) : IO Unit := do
  srv.stopping.set true
  tlsListenerClose srv.listener

/-- Stop `srv` and wait for the accept loop task to exit. -/
def TlsServer.shutdownAndWait (srv : TlsServer) : IO Unit := do
  srv.shutdown
  let _ ← IO.wait srv.acceptTask

/-- Start an OpenSSL-backed HTTPS/1.1 server bound to `cfg.host:cfg.port`. Each accepted TLS
connection is serviced in a dedicated task. -/
def startTlsServer (cfg : TlsServerConfig) (handler : Handler IO (HttpWire HttpBody)) :
    IO TlsServer := do
  let sctx ← tlsServerCtxNew cfg.certPemPath cfg.keyPemPath
  let (listener, actualPort) ← tlsListenerBind cfg.host cfg.port cfg.backlog
  let stopping ← IO.mkRef false
  let acceptTask ← IO.asTask (prio := .dedicated) do
    while !(← stopping.get) do
      let accepted? ←
        try
          pure (some (← tlsListenerAccept listener sctx cfg.ioTimeoutMs))
        catch _ =>
          pure none
      match accepted? with
      | none =>
        if ← stopping.get then break
      | some (conn, peerAddr) =>
        let _ ← IO.asTask (prio := .dedicated) (serveConnection cfg handler conn peerAddr)
  pure { localPort := actualPort, listener, stopping, acceptTask }

/-- Start an HTTPS/1.1 server, execute `action` with the running `TlsServer` handle, and always
shut down the listener cleanly before returning. -/
def withTlsServer {α : Type} (cfg : TlsServerConfig) (handler : Handler IO (HttpWire HttpBody))
    (action : TlsServer → IO α) : IO α := do
  let srv ← startTlsServer cfg handler
  try
    action srv
  finally
    srv.shutdownAndWait

end PolyFunServer.Tls
