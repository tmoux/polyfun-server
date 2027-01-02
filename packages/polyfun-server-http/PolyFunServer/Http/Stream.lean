module

public import Std.Http.Server
public import PolyFunServer.Http.Config
public import PolyFunServer.Http.StdBridge
public import PolyFunServer.Http.Middleware

/-!
# Streaming HTTP bodies and Server-Sent Events (SSE)

Zero-buffering streaming request/response support natively in `Std.Async.Async` over Lean's
`Std.Http.Body.Stream` and `Std.Http.Body.Any`:

* `BodyStream`: pull-based `Async` byte-chunk stream (`nextChunk`, `close`) with bounded
  reading (`readAllBounded`) and zero-`Async.block` adapter `ofStdStream`.
* `SseEvent` / `SseEvent.encode`: pure Server-Sent Events encoder sanitizing CR/LF/NUL from
  `event:` / `id:` fields and handling `\r\n`, `\n`, and lone `\r` line endings in `data:`.
* `StreamingRequest := HttpRequest BodyStream` / `StreamingResponse := HttpResponse BodyStream`.
* `toStdStreamingHandler` / `startStreamingServer` / `withStreamingServer`: streams response
  chunks directly onto `Std.Http.Server` via `Std.Http.Body.stream` (chunked transfer encoding).
-/

public section

namespace PolyFunServer.Http

open PolyFunServer.Api Std.Async

/-! ## Pull-based `Async` byte stream -/

/-- Pull-based `Async` byte-chunk stream. `nextChunk` yields `none` at EOF; `close` is idempotent
and releases any underlying resources without blocking worker-pool threads. -/
structure BodyStream where
  /-- Read the next byte chunk (`none` signals end-of-stream). -/
  nextChunk : Async (Option ByteArray)
  /-- Close the stream and release underlying resources (idempotent). -/
  close : Async Unit := pure ()

namespace BodyStream

/-- An immediately-empty stream. -/
def empty : BodyStream where
  nextChunk := pure none

instance : EmptyCollection BodyStream := ⟨empty⟩
instance : ToWireErrorBody BodyStream := ⟨fun _ ↦ empty⟩

/-- Construct a `BodyStream` yielding each non-empty chunk in `chunks` sequentially. -/
def ofList (chunks : List ByteArray) : IO BodyStream := do
  let ref ← IO.mkRef (chunks.filter fun bs ↦ !bs.isEmpty)
  pure
    { nextChunk := ref.modifyGet fun
        | [] => (none, [])
        | hd :: tl => (some hd, tl)
      close := ref.set [] }

/-- Wrap a `Std.Http.Body.Stream` as an `Async`-native `BodyStream` without pre-buffering or
blocking worker-pool threads. -/
def ofStdStream (stream : Std.Http.Body.Stream) : BodyStream where
  nextChunk := do
    match ← Std.Http.Body.Stream.recv stream with
    | none => pure none
    | some chunk => pure (some chunk.data)
  close :=
    try Std.Http.Body.Stream.close stream catch _ => pure ()

/-- Read the entire stream into memory up to `maxBytes` (and at most `maxChunks` chunks to
prevent infinite empty-chunk loops) natively in `Async`. Always attempts to close the stream
(swallowing close errors) and returns `.error` if either bound is exceeded. -/
def readAllBounded (stream : BodyStream) (maxBytes : Nat)
    (maxChunks : Nat := maxBytes + 1024) : Async (Except String ByteArray) := do
  try loop maxChunks [] 0
  finally try stream.close catch _ => pure ()
where
  loop : Nat → List ByteArray → Nat → Async (Except String ByteArray)
    | fuel, pieces, total => do
      match ← stream.nextChunk with
      | none => pure (.ok (joinReversedChunks pieces total))
      | some chunk =>
        match fuel with
        | 0 => pure (.error s!"stream body exceeded maximum chunk count of {maxChunks}")
        | f + 1 =>
          let nextTotal := total + chunk.size
          if nextTotal > maxBytes then
            pure (.error s!"stream body exceeds maximum size of {maxBytes} bytes")
          else
            loop f (if chunk.isEmpty then pieces else chunk :: pieces) nextTotal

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
    | '\r' :: '\n' :: rest, cur, acc => go rest [] (String.ofList cur.reverse :: acc)
    | '\r' :: rest, cur, acc => go rest [] (String.ofList cur.reverse :: acc)
    | '\n' :: rest, cur, acc => go rest [] (String.ofList cur.reverse :: acc)
    | c :: rest, cur, acc => go rest (c :: cur) acc

/-- Encode an `SseEvent` into its UTF-8 wire framing terminated by `\n\n`. -/
def SseEvent.encode (ev : SseEvent) : ByteArray :=
  let eventLine := match ev.event? with
    | some name => [s!"event: {stripSseFieldCtls name}"]
    | none => []
  let idLine := match ev.id? with
    | some id => [s!"id: {stripSseFieldCtls id}"]
    | none => []
  let retryLine := match ev.retryMs? with
    | some ms => [s!"retry: {ms}"]
    | none => []
  let dataLines := (splitSseLines ev.data).map fun line ↦ s!"data: {line}"
  (String.intercalate "\n" (eventLine ++ idLine ++ retryLine ++ dataLines) ++ "\n\n").toUTF8

/-! ## Streaming HTTP request / response aliases and server bridge -/

/-- HTTP request exposing its payload as an unbuffered `Async` `BodyStream`. -/
abbrev StreamingRequest := HttpRequest BodyStream

/-- HTTP response carrying a lazily-produced `Async` `BodyStream`. -/
abbrev StreamingResponse := HttpResponse BodyStream

/-- Build a `StreamingResponse` configured for Server-Sent Events (`text/event-stream`),
deduplicating `content-type`, `cache-control`, and `x-accel-buffering` from `extraHeaders`. -/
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
  if ← dst.isClosed then return
  match ← src.nextChunk with
  | none => return
  | some chunk =>
    if !chunk.isEmpty then dst.send { data := chunk }
    pumpLoop src dst

/-- Pump chunks from `src` into `dst` inside `Async`, closing `src` on completion, error, or
early client disconnect, and reporting non-disconnect producer errors to `onError`. -/
private def pumpStream (src : BodyStream) (dst : Std.Http.Body.Stream)
    (onError : IO.Error → IO Unit) : Async Unit := do
  try pumpLoop src dst
  catch err =>
    if toString err != "channel closed" then
      try (onError err : IO Unit) catch _ => pure ()
    throw err
  finally
    try src.close catch _ => pure ()

private def finishStreamingResp (sResp : StreamingResponse) (omitBody : Bool)
    (onHandlerError : IO.Error → IO Unit) :
    Async (Std.Http.Response Std.Http.Body.Any) := do
  let invalid := do
    try sResp.body.close catch _ => pure ()
    toStdResponse (HttpError.internalServerError "internal server error").toHttpResponse
  if sResp.status.isInformational then
    try onHandlerError (IO.userError "handler returned interim 1xx status") catch _ => pure ()
    return ← invalid
  let headers ← match pairsToHeaders sResp.headers with
    | .ok hs => pure (stripFramingHeaders hs)
    | .error msg =>
      try onHandlerError (IO.userError msg) catch _ => pure ()
      return ← invalid
  if omitBody then
    try sResp.body.close catch _ => pure ()
    return { line := { status := sResp.status, version := .v11, headers := headers }
             body := Std.Http.Body.Any.ofBody Std.Http.Body.Empty.mk }
  let outStream ← Std.Http.Body.stream (fun dst ↦ pumpStream sResp.body dst onHandlerError)
  return { line := { status := sResp.status, version := .v11, headers := headers }
           body := Std.Http.Body.Any.ofBody outStream }

/-- Convert an `Async` streaming handler into a `Std.Http.Server.StatelessHandler`. Validates
request targets, response status, and headers without silently dropping invalid headers. -/
def toStdStreamingHandler (handler : StreamingRequest → Async StreamingResponse)
    (onHandlerError : IO.Error → IO Unit := fun _ ↦ pure ()) :
    Std.Http.Server.StatelessHandler :=
  Std.Http.Server.Handler.ofFns
    (onRequest := fun stdReq ↦ do
      match validateRequestTarget stdReq.line with
      | .error err => toStdResponse err.toHttpResponse
      | .ok () =>
        let req : StreamingRequest :=
          { method := stdReq.line.method
            path := extractPathSegments stdReq.line.uri
            query := extractQueryParams stdReq.line.uri
            headers := headersToPairs stdReq.line.headers
            remoteAddr := (stdReq.extensions.get Std.Http.Server.RemoteAddr).map toString
            body := BodyStream.ofStdStream stdReq.body }
        let resp? ←
          try pure (Except.ok (← handler req))
          catch err =>
            try req.body.close catch _ => pure ()
            try onHandlerError err catch _ => pure ()
            pure (Except.error err)
        match resp? with
        | .error _ =>
          toStdResponse (HttpError.internalServerError "internal server error").toHttpResponse
        | .ok sResp =>
          let omitBody :=
            req.method == .head || sResp.status == .noContent || sResp.status == .notModified
          finishStreamingResp sResp omitBody onHandlerError)
    (onFailure := fun err ↦ try onHandlerError err catch _ => pure ())

/-- Start an asynchronous streaming HTTP/1.1 server bound to `config.socketAddress`. -/
def startStreamingServer (config : ServerConfig)
    (handler : StreamingRequest → Async StreamingResponse) : Async Std.Http.Server :=
  Std.Http.Server.serve
    config.socketAddress
    (toStdStreamingHandler handler config.onHandlerError)
    config.effectiveHttpConfig
    config.backlog

/-- Start a streaming HTTP/1.1 server, run `action`, and always shut down cleanly. -/
def withStreamingServer {α : Type} (config : ServerConfig)
    (handler : StreamingRequest → Async StreamingResponse)
    (action : Std.Http.Server → IO α) : IO α := do
  let srv ← Async.block (startStreamingServer config handler)
  let res ← try pure (Except.ok (← action srv)) catch err => pure (Except.error err)
  try Async.block srv.shutdownAndWait
  catch shutdownErr =>
    match res with
    | .error actionErr => throw actionErr
    | .ok _ => throw shutdownErr
  match res with
  | .ok val => pure val
  | .error actionErr => throw actionErr

end PolyFunServer.Http
