module

public import Std.Http.Server
public import PolyFunServer.Http.Config
public import PolyFunServer.Http.Codec
public import PolyFunServer.Http.Middleware

/-!
# Streaming HTTP bodies and Server-Sent Events (SSE)

Zero-buffering streaming request/response support over Lean's native `Std.Http.Body.Stream`
and `Std.Http.Body.Any`:

* `BodyStream`: minimal pull-based byte-chunk stream (`nextChunk`, `close`) with bounded
  reading (`readAllBounded`) and adapters for `Std.Http.Body.Stream`.
* `SseEvent` / `SseEvent.encode`: pure Server-Sent Events encoder sanitizing CR/LF/NUL from
  `event:` / `id:` fields and handling `\r\n`, `\n`, and lone `\r` line endings in `data:`.
* `StreamingRequest` / `StreamingResponse` / `sseResponse` / `sseResponseOfList`.
* `toStdStreamingHandler` / `startStreamingServer` / `withStreamingServer`: streams response
  chunks directly onto `Std.Http.Server` via `Std.Http.Body.stream` (chunked transfer encoding)
  without buffering the full payload in memory.
-/

public section

namespace PolyFunServer.Http

open PolyFunServer.Api Std.Async

/-! ## Pull-based byte stream -/

/-- Pull-based asynchronous byte-chunk stream. `nextChunk` yields `none` at EOF; `close` is
idempotent and releases any underlying resources. -/
structure BodyStream where
  /-- Read the next byte chunk (`none` signals end-of-stream). -/
  nextChunk : IO (Option ByteArray)
  /-- Close the stream and release underlying resources (idempotent). -/
  close : IO Unit := pure ()

namespace BodyStream

/-- An immediately-empty stream. -/
def empty : BodyStream where
  nextChunk := pure none

/-- Construct a `BodyStream` yielding each non-empty chunk in `chunks` sequentially. -/
def ofList (chunks : List ByteArray) : IO BodyStream := do
  let ref ← IO.mkRef (chunks.filter fun bs ↦ !bs.isEmpty)
  pure
    { nextChunk := ref.modifyGet fun
        | [] => (none, [])
        | hd :: tl => (some hd, tl)
      close := ref.set [] }

/-- Wrap a `Std.Http.Body.Stream` as a pull-based `BodyStream` without pre-buffering.
Note: `nextChunk`/`close` bridge via `Async.block`; prefer bounded reads and avoid stalling
more concurrent streaming readers than the runtime worker pool. -/
def ofStdStream (stream : Std.Http.Body.Stream) : BodyStream where
  nextChunk := do
    match ← Async.block (Std.Http.Body.Stream.recv stream) with
    | none => pure none
    | some chunk => pure (some chunk.data)
  close :=
    try Async.block (Std.Http.Body.Stream.close stream) catch _ => pure ()

/-- Read the entire stream into memory up to `maxBytes`. Always attempts to close the stream
(swallowing close errors so prior errors are never masked) and returns `.error` if the total
exceeds `maxBytes`. -/
partial def readAllBounded (stream : BodyStream) (maxBytes : Nat) :
    IO (Except String ByteArray) := do
  try
    loop [] 0
  finally
    try stream.close catch _ => pure ()
where
  loop (pieces : List ByteArray) (total : Nat) : IO (Except String ByteArray) := do
    match ← stream.nextChunk with
    | none => pure (.ok (joinReversedChunks pieces total))
    | some chunk =>
      let nextTotal := total + chunk.size
      if nextTotal > maxBytes then
        pure (.error s!"stream body exceeds maximum size of {maxBytes} bytes")
      else
        let nextPieces := if chunk.isEmpty then pieces else chunk :: pieces
        loop nextPieces nextTotal

end BodyStream

/-! ## Server-Sent Events (SSE) -/

/-- A single Server-Sent Event frame (`text/event-stream`). -/
structure SseEvent where
  /-- Optional event type name (`event: <name>`). CR/LF/NUL characters are stripped on encode. -/
  event? : Option String := none
  /-- Optional event identifier (`id: <id>`). CR/LF/NUL characters are stripped on encode. -/
  id? : Option String := none
  /-- Optional client reconnection delay in milliseconds (`retry: <ms>`). -/
  retryMs? : Option Nat := none
  /-- Event payload text; split on `\r\n`, `\n`, and lone `\r` so every line is prefixed with
  `data: ` (preventing SSE field and blank-line event injection). -/
  data : String
  deriving DecidableEq, Repr

/-- Strip CR, LF, and NUL characters from single-line SSE header fields (`event`, `id`). -/
private def stripSseFieldCtls (s : String) : String :=
  String.ofList (s.toList.filter fun c ↦ c != '\r' && c != '\n' && c != '\x00')

/-- Split `s` on every WHATWG SSE line ending (`\r\n`, `\n`, or lone `\r`). -/
private def splitSseLines (s : String) : List String :=
  go s.toList [] []
where
  go : List Char → List Char → List String → List String
    | [], cur, acc => (String.ofList cur.reverse :: acc).reverse
    | '\r' :: '\n' :: rest, cur, acc =>
      go rest [] (String.ofList cur.reverse :: acc)
    | '\r' :: rest, cur, acc =>
      go rest [] (String.ofList cur.reverse :: acc)
    | '\n' :: rest, cur, acc =>
      go rest [] (String.ofList cur.reverse :: acc)
    | c :: rest, cur, acc => go rest (c :: cur) acc

/-- Encode an `SseEvent` into its UTF-8 wire framing terminated by `\n\n`. -/
def SseEvent.encode (ev : SseEvent) : ByteArray :=
  let eventLine :=
    match ev.event? with
    | some name => [s!"event: {stripSseFieldCtls name}"]
    | none => []
  let idLine :=
    match ev.id? with
    | some id => [s!"id: {stripSseFieldCtls id}"]
    | none => []
  let retryLine :=
    match ev.retryMs? with
    | some ms => [s!"retry: {ms}"]
    | none => []
  let dataLines := (splitSseLines ev.data).map fun line ↦ s!"data: {line}"
  let allLines := eventLine ++ idLine ++ retryLine ++ dataLines
  (String.intercalate "\n" allLines ++ "\n\n").toUTF8

/-! ## Streaming HTTP request / response types and server bridge -/

/-- HTTP request exposing its payload as an unbuffered `BodyStream`. -/
structure StreamingRequest where
  /-- HTTP method. -/
  method : Std.Http.Method
  /-- Decoded path segments (`/` = `[]`). -/
  path : List String
  /-- Decoded query parameters. -/
  query : List (String × Option String)
  /-- Normalized lowercase request headers. -/
  headers : List (String × String)
  /-- Optional peer address populated from `Std.Http.Server.RemoteAddr`. -/
  remoteAddr : Option String := none
  /-- Streaming request body. -/
  body : BodyStream

/-- HTTP response carrying a lazily-produced `BodyStream`. -/
structure StreamingResponse where
  /-- HTTP response status. -/
  status : Std.Http.Status := .ok
  /-- Response headers. -/
  headers : List (String × String) := []
  /-- Streaming response body. -/
  body : BodyStream

/-- Build a `StreamingResponse` configured for Server-Sent Events (`text/event-stream`).
Deduplicates `content-type`, `cache-control`, and `x-accel-buffering` from `extraHeaders`
so the SSE framing headers are never emitted twice. -/
def sseResponse (events : BodyStream) (extraHeaders : List (String × String) := []) :
    StreamingResponse where
  status := .ok
  headers :=
    let cleaned :=
      stripHeader (stripHeader (stripHeader extraHeaders "content-type") "cache-control")
        "x-accel-buffering"
    ("content-type", "text/event-stream; charset=utf-8") ::
    ("cache-control", "no-cache") ::
    ("x-accel-buffering", "no") :: cleaned
  body := events

/-- Build a `StreamingResponse` emitting a finite list of `SseEvent` frames incrementally. -/
def sseResponseOfList (events : List SseEvent)
    (extraHeaders : List (String × String) := []) : IO StreamingResponse := do
  let stream ← BodyStream.ofList (events.map SseEvent.encode)
  pure (sseResponse stream extraHeaders)

/-- Loop pumping non-empty chunks from `src` into `dst` until EOF or `dst` closes. -/
private partial def pumpLoop (src : BodyStream) (dst : Std.Http.Body.Stream) : Async Unit := do
  if ← dst.isClosed then
    return
  match ← (src.nextChunk : IO (Option ByteArray)) with
  | none => return
  | some chunk =>
    if !chunk.isEmpty then
      dst.send { data := chunk }
    pumpLoop src dst

/-- Pump chunks from `src` into `dst` inside `Async`, closing `src` on completion, error, or
early client disconnect, and reporting non-disconnect producer errors to `onError`. Rethrows
errors so `Std.Http.Body.stream` terminates `dst` with `closeWithError`. -/
private def pumpStream (src : BodyStream) (dst : Std.Http.Body.Stream)
    (onError : IO.Error → IO Unit) : Async Unit := do
  try
    pumpLoop src dst
  catch err =>
    if toString err != "channel closed" then
      try (onError err : IO Unit) catch _ => pure ()
    throw err
  finally
    try (src.close : IO Unit) catch _ => pure ()

/-- Convert a streaming request handler into a `Std.Http.Server.StatelessHandler`. Request
bodies are passed through unbuffered (call `req.body.readAllBounded` to enforce a payload cap),
and response chunks are streamed directly via `Std.Http.Body.stream` (chunked transfer
encoding). -/
def toStdStreamingHandler (handler : StreamingRequest → IO StreamingResponse)
    (onHandlerError : IO.Error → IO Unit := fun _ ↦ pure ()) :
    Std.Http.Server.StatelessHandler :=
  Std.Http.Server.Handler.ofFns
    (onRequest := fun stdReq ↦ do
      match stdReq.line.uri with
      | .asteriskForm =>
        toStdResponse
          (HttpError.badRequest "asterisk-form request target is not supported").toHttpResponse
      | _ =>
        let remoteAddr := (stdReq.extensions.get Std.Http.Server.RemoteAddr).map toString
        let req : StreamingRequest :=
          { method := stdReq.line.method
            path := extractPathSegments stdReq.line.uri
            query := extractQueryParams stdReq.line.uri
            headers := headersToPairs stdReq.line.headers
            remoteAddr := remoteAddr
            body := BodyStream.ofStdStream stdReq.body }
        let resp? ←
          try
            pure (Except.ok (← (handler req : IO StreamingResponse)))
          catch err =>
            try req.body.close catch _ => pure ()
            try onHandlerError err catch _ => pure ()
            pure (Except.error err)
        match resp? with
        | .error _ =>
          toStdResponse (HttpError.internalServerError "internal server error").toHttpResponse
        | .ok sResp =>
          let outStream ←
            (Std.Http.Body.stream (fun dst ↦ pumpStream sResp.body dst onHandlerError) :
              Async Std.Http.Body.Stream)
          let headers := stripFramingHeaders (pairsToHeaders sResp.headers)
          let stdResp : Std.Http.Response Std.Http.Body.Any :=
            { line := { status := sResp.status, version := .v11, headers := headers }
              body := Std.Http.Body.Any.ofBody outStream }
          return stdResp)
    (onFailure := fun err ↦ try onHandlerError err catch _ => pure ())

/-- Start an asynchronous streaming HTTP/1.1 server bound to `config.socketAddress`.
Note: streaming handlers must enforce `config.maxBodyBytes` explicitly via
`req.body.readAllBounded` if bounded request buffering is desired. -/
def startStreamingServer (config : ServerConfig)
    (handler : StreamingRequest → IO StreamingResponse) : Async Std.Http.Server :=
  Std.Http.Server.serve
    config.socketAddress
    (toStdStreamingHandler handler config.onHandlerError)
    config.effectiveHttpConfig
    config.backlog

/-- Start a streaming HTTP/1.1 server, run `action`, and always shut down cleanly. -/
def withStreamingServer {α : Type} (config : ServerConfig)
    (handler : StreamingRequest → IO StreamingResponse)
    (action : Std.Http.Server → IO α) : IO α := do
  let srv ← Async.block (startStreamingServer config handler)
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
