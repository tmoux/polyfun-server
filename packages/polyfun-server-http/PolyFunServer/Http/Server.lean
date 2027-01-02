module

public import Std.Http.Server
public import PolyFunServer.Core
public import PolyFunServer.Http.Config
public import PolyFunServer.Http.StdBridge

/-!
# HTTP/1.1 server runtime

Adapts a `PFunctor.Handler IO (HttpWire HttpBody)` into Lean's asynchronous
`Std.Http.Server` runtime with bounded request body reads (`413 Payload Too Large`),
JSON body decoding (`400 Bad Request`), peer address extraction, and graceful shutdown.
-/

public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Api Std.Async

/-- Outcome of reading a bounded request body from a `Std.Http.Body.Stream`. -/
private inductive BodyReadResult where
  | ok (bytes : ByteArray)
  | tooLarge
  | cancelled

/-- Read all chunks from `stream` in `ContextAsync`, rejecting immediately when a known
fixed `Content-Length` exceeds `maxBodyBytes`, stopping if streamed chunks exceed it, and
bounding total chunk reads to `maxBodyBytes + 1024`. -/
private def readBoundedBody (stream : Std.Http.Body.Stream) (maxBodyBytes : Nat) :
    ContextAsync BodyReadResult := do
  let maxChunks := maxBodyBytes + 1024
  match ← (stream.getKnownSize : Async (Option Std.Http.Body.Length)) with
  | some (.fixed n) =>
    if n > maxBodyBytes then
      (stream.close : Async Unit)
      return .tooLarge
    else
      loop maxChunks [] 0
  | _ => loop maxChunks [] 0
where
  loop : Nat → List ByteArray → Nat → ContextAsync BodyReadResult
    | fuel, pieces, total => do
      match ← Std.Http.Body.Stream.NextChunk.nextChunk stream with
      | none =>
        if ← (stream.isClosed : Async Bool) then
          return .ok (joinReversedChunks pieces total)
        else
          return .cancelled
      | some chunk =>
        match fuel with
        | 0 =>
          (stream.close : Async Unit)
          return .tooLarge
        | f + 1 =>
          let nextTotal := total + chunk.data.size
          if nextTotal > maxBodyBytes then
            (stream.close : Async Unit)
            return .tooLarge
          else
            loop f (if chunk.data.isEmpty then pieces else chunk.data :: pieces) nextTotal

/-- Convert a pure-wire `PFunctor.Handler IO (HttpWire HttpBody)` into a
`Std.Http.Server.StatelessHandler`. -/
def toStdHandler (handler : Handler IO (HttpWire HttpBody))
    (maxBodyBytes : Nat := 1024 * 1024)
    (onHandlerError : IO.Error → IO Unit := fun _ ↦ pure ()) :
    Std.Http.Server.StatelessHandler :=
  Std.Http.Server.Handler.ofFn fun stdReq ↦ do
    match validateRequestTarget stdReq.line with
    | .error err => toStdResponse err.toHttpResponse
    | .ok () =>
      match ← readBoundedBody stdReq.body maxBodyBytes with
      | .cancelled =>
        throw (IO.userError "request cancelled while reading body")
      | .tooLarge =>
        let err := HttpError.payloadTooLarge
          s!"request body exceeds maximum size of {maxBodyBytes} bytes"
        toStdResponse err.toHttpResponse
      | .ok bytes =>
        let contentType? :=
          (stdReq.line.headers.get? Std.Http.Header.Name.contentType).map (·.value)
        match decodeWireBody contentType? bytes with
        | .error msg =>
          toStdResponse (HttpError.badRequest msg).toHttpResponse
        | .ok wireBody =>
          let remoteAddr :=
            (stdReq.extensions.get Std.Http.Server.RemoteAddr).map toString
          let wireReq := fromStdRequestHead stdReq.line wireBody remoteAddr
          let wireResp ←
            try
              (handler wireReq : IO (HttpResponse HttpBody))
            catch err =>
              try onHandlerError err catch _ => pure ()
              pure (HttpError.internalServerError "internal server error").toHttpResponse
          match ← tryToStdResponse wireResp with
          | .ok stdResp => pure stdResp
          | .error msg =>
            try onHandlerError (IO.userError msg) catch _ => pure ()
            toStdResponse (HttpError.internalServerError "internal server error").toHttpResponse

/-- Start an asynchronous HTTP/1.1 server bound to `config.socketAddress`. -/
def startServer (config : ServerConfig) (handler : Handler IO (HttpWire HttpBody)) :
    Async Std.Http.Server :=
  Std.Http.Server.serve
    config.socketAddress
    (toStdHandler handler config.maxBodyBytes config.onHandlerError)
    config.effectiveHttpConfig
    config.backlog

/-- Start an HTTP/1.1 server and block until it shuts down. -/
def serveBlocking (config : ServerConfig) (handler : Handler IO (HttpWire HttpBody)) : IO Unit :=
  Async.block do
    let srv ← startServer config handler
    srv.waitShutdown

/-- Start an HTTP/1.1 server, execute `action` with the running server handle
(exposing `srv.localAddr` for ephemeral port discovery), and always shut the server
down cleanly before returning. -/
def withServer {α : Type} (config : ServerConfig) (handler : Handler IO (HttpWire HttpBody))
    (action : Std.Http.Server → IO α) : IO α := do
  let srv ← Async.block (startServer config handler)
  let res ←
    try
      pure (Except.ok (← action srv))
    catch err =>
      pure (Except.error err)
  try
    Async.block srv.shutdownAndWait
  catch shutdownErr =>
    match res with
    | .error actionErr => throw actionErr
    | .ok _ => throw shutdownErr
  match res with
  | .ok val => pure val
  | .error actionErr => throw actionErr

end PolyFunServer.Http
