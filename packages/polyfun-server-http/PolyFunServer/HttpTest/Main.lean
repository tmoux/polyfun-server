import PolyFunServer.Http

/-!
# Live loopback TCP integration tests for `PolyFunServer.Http`

Starts a real HTTP/1.1 server on `127.0.0.1:0` and exercises typed clients, query
parameters, percent-encoded paths, headers, JSON and raw binary bodies, typed errors,
`400`/`404`/`405`/`413` responses, `RemoteAddr` capture, and `systemSecondsClock`.
-/

namespace PolyFunServer.HttpTest

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Http
open scoped PolyFunServer.Api.Notation

/-- Sample JSON item exchanged over TCP. -/
structure Note where
  /-- Note id. -/
  id : Nat
  /-- Note text. -/
  text : String
  deriving DecidableEq, Repr

instance : HasSchema Note :=
  HasSchema.ofRetraction (α := Nat × String) (fun (n : Note) ↦ (n.id, n.text))
    (fun (id, text) ↦ ⟨id, text⟩)

/-- Typed domain error for loopback tests. -/
inductive NoteErr where
  /-- Note does not exist. -/
  | notFound
  deriving DecidableEq, Repr

instance : HasSchema NoteErr :=
  HasSchema.ofPrism (α := String)
    (fun | .notFound => "not_found")
    (fun | "not_found" => .ok .notFound | s => .error (.parseError "NoteErr" s))

instance : HttpErrorCodec NoteErr where
  toStatus | .notFound => .notFound

/-- `GET /` root health endpoint. -/
abbrev rootEp : Endpoint PUnit PUnit :=
  Get PlainText

/-- `GET /notes/:id?tag=<String>&full` with optional header and typed error response. -/
abbrev getNoteEp : Endpoint PUnit PUnit :=
  "notes" :> Capture "id" Nat :> QueryParam "tag" String :> QueryFlag "full" :>
    Header "x-req" String :> Get (WithHeader "x-echo" String (Except NoteErr Note))

/-- `POST /notes` accepting JSON and returning `201 Created`. -/
abbrev createNoteEp : Endpoint PUnit PUnit :=
  "notes" :> ReqBody Note :> PostCreated Note

/-- `POST /raw` accepting raw octet-stream bytes. -/
abbrev rawEchoEp : Endpoint PUnit PUnit :=
  "raw" :> RawBody "application/octet-stream" :> Post PlainText

/-- `GET /echo/:seg` echoing a percent-decoded path capture as `PlainText` (including empty). -/
abbrev pathEchoEp : Endpoint PUnit PUnit :=
  "echo" :> Capture "seg" String :> Get PlainText

/-- `DELETE /notes/:id` returning `204 No Content`. -/
abbrev deleteNoteEp : Endpoint PUnit PUnit :=
  "notes" :> Capture "id" Nat :> DeleteNoContent

/-- Combined loopback test API. -/
abbrev testApi : ApiSpec PUnit PUnit :=
  rootEp :<|> getNoteEp :<|> createNoteEp :<|> rawEchoEp :<|> pathEchoEp :<|> deleteNoteEp

/-- Pure `IO` handlers for `testApi`. -/
def testHandlers : testApi.ServerT IO :=
  ⟨pure (PlainText.mk "alive"),
   fun id tag full hdr ↦ do
     if id == 1 then
       let suffix := tag.getD "none" ++ (if full then ":full" else "")
       pure ⟨hdr.getD "missing", .ok ⟨1, s!"note-{suffix}"⟩⟩
     else
       pure ⟨hdr.getD "missing", .error .notFound⟩,
   fun note ↦ pure ⟨note.id + 100, note.text⟩,
   fun bytes ↦ pure (PlainText.mk s!"bytes:{bytes.size}"),
   fun seg ↦ pure (PlainText.mk (if seg == "empty" then "" else seg)),
   fun _id ↦ pure ()⟩

/-- Assert a boolean condition with a clear failure message. -/
def assertEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"[{label}] expected {repr expected}, got {repr actual}")

/-- Run all live loopback HTTP/1.1 tests. -/
def runTests : IO Unit := do
  -- Sanity-check wall and monotonic clocks.
  let secs ← systemSecondsClock
  let millis ← systemMillisClock
  let mono1 ← monotonicMillisClock
  let mono2 ← monotonicMillisClock
  if secs == 0 || millis == 0 then
    throw (IO.userError s!"expected positive wall clock, got secs={secs}, millis={millis}")
  if mono2 < mono1 then
    throw (IO.userError s!"expected monotonic clock, got {mono1} then {mono2}")
  let remoteSeen ← IO.mkRef (none : Option String)
  let handlerErrors ← IO.mkRef (0 : Nat)
  let baseHandler := (httpServer testApi).apply testHandlers.toPFunctorHandler
  let instrumentedHandler : Handler IO (HttpWire HttpBody) :=
    ⟨fun req ↦ do
      if req.remoteAddr.isSome then
        remoteSeen.set req.remoteAddr
      if req.path == ["boom"] then
        throw (IO.userError "simulated handler crash")
      baseHandler req⟩
  -- Small body limit (256 bytes) + throwing onHandlerError callback to test guard safety.
  let cfg : ServerConfig :=
    { ServerConfig.loopbackEphemeral (maxBodyBytes := 256) with
      onHandlerError := fun _ ↦ do
        handlerErrors.modify (· + 1)
        throw (IO.userError "callback failure should be swallowed") }
  withServer cfg instrumentedHandler fun srv ↦ do
    let some localAddr := srv.localAddr
      | throw (IO.userError "expected bound localAddr on server")
    let clientCfg := ClientConfig.loopback localAddr.port
    let client := apiClient testApi clientCfg
    -- 1. Root GET / -> PlainText
    let rRoot : Except TransportError (Except ClientError PlainText) ← client.left.run
    assertEq "GET /" rRoot (.ok (.ok ⟨"alive"⟩))
    -- 2. GET /notes/1?tag=hello%20world&full with custom request + response header
    let rGet : Except TransportError (Except ClientError
        (WithHeader "x-echo" String (Except NoteErr Note))) ←
      (client.right.left 1 (some "hello world") true (some "trace-7")).run
    match rGet with
    | .ok (.ok ⟨hdrVal, body⟩) =>
      assertEq "GET /notes/1 header" hdrVal "trace-7"
      assertEq "GET /notes/1 body" body (.ok ⟨1, "note-hello world:full"⟩)
    | other => throw (IO.userError s!"[GET /notes/1] unexpected result: {repr other}")
    -- 3. Typed 404 domain error round-trip
    let rNotFound : Except TransportError (Except ClientError
        (WithHeader "x-echo" String (Except NoteErr Note))) ←
      (client.right.left 99 none false none).run
    match rNotFound with
    | .ok (.ok ⟨hdrVal, body⟩) =>
      assertEq "GET /notes/99 header" hdrVal "missing"
      assertEq "GET /notes/99 body" body (.error .notFound)
    | other => throw (IO.userError s!"[GET /notes/99] unexpected result: {repr other}")
    -- 4. POST /notes JSON body -> 201 Created
    let rCreate : Except TransportError (Except ClientError Note) ←
      (client.right.right.left ⟨5, "created!"⟩).run
    assertEq "POST /notes" rCreate (.ok (.ok ⟨105, "created!"⟩))
    -- 5. POST /raw non-empty and empty binary body round-trips
    let payload := ByteArray.mk #[1, 2, 3, 4, 5]
    let rRaw : Except TransportError (Except ClientError PlainText) ←
      (client.right.right.right.left payload).run
    assertEq "POST /raw" rRaw (.ok (.ok ⟨"bytes:5"⟩))
    let rRawEmpty : Except TransportError (Except ClientError PlainText) ←
      (client.right.right.right.left ByteArray.empty).run
    assertEq "POST /raw empty" rRawEmpty (.ok (.ok ⟨"bytes:0"⟩))
    -- 6. Percent-encoded path capture and empty PlainText response round-trips
    let rPathEnc : Except TransportError (Except ClientError PlainText) ←
      (client.right.right.right.right.left "hello world/v1").run
    assertEq "GET /echo percent-encoded" rPathEnc (.ok (.ok ⟨"hello world/v1"⟩))
    let rEmptyText : Except TransportError (Except ClientError PlainText) ←
      (client.right.right.right.right.left "empty").run
    assertEq "GET /echo empty PlainText" rEmptyText (.ok (.ok ⟨""⟩))
    -- 7. DELETE /notes/1 -> 204 No Content
    let rDel : Except TransportError (Except ClientError Unit) ←
      (client.right.right.right.right.right 1).run
    assertEq "DELETE /notes/1" rDel (.ok (.ok ()))
    -- 8. Raw wire checks: 404, 405, 400, exact 413 boundary with JSON body, charset, 500.
    let resp404 ← sendHttpRequest clientCfg ⟨.get, ["nope"], [], [], .empty, none⟩
    match resp404 with
    | .ok r => assertEq "404 status" r.status.toCode 404
    | .error e => throw (IO.userError s!"404 transport error: {e}")
    let resp405 ← sendHttpRequest clientCfg ⟨.delete, ["notes"], [], [], .empty, none⟩
    match resp405 with
    | .ok r =>
      assertEq "405 status" r.status.toCode 405
      assertEq "405 Allow header" (lookupHeader r.headers "allow") (some "POST")
    | .error e => throw (IO.userError s!"405 transport error: {e}")
    let resp400 ← sendHttpRequest clientCfg
      ⟨.post, ["notes"], [], [], .raw "application/json" "{not valid json".toUTF8, none⟩
    match resp400 with
    | .ok r => assertEq "400 malformed JSON" r.status.toCode 400
    | .error e => throw (IO.userError s!"400 transport error: {e}")
    let respCharset ← sendHttpRequest clientCfg
      ⟨.post, ["notes"], [], [("content-type", "application/json; charset=utf-8"),
        ("content-length", "999999")],
       .raw "application/json; charset=utf-8"
         (HasSchema.encodeJson (Note.mk 7 "ok")).compress.toUTF8, none⟩
    match respCharset with
    | .ok r => assertEq "JSON charset + stripped Content-Length" r.status.toCode 201
    | .error e => throw (IO.userError s!"charset request error: {e}")
    let exact256 := ByteArray.mk (Array.replicate 256 0x41)
    let resp256 ← sendHttpRequest clientCfg
      ⟨.post, ["raw"], [], [], .raw "application/octet-stream" exact256, none⟩
    match resp256 with
    | .ok r => assertEq "256-byte exact limit accepted" r.status.toCode 200
    | .error e => throw (IO.userError s!"256-byte error: {e}")
    let over257 := ByteArray.mk (Array.replicate 257 0x41)
    let resp413 ← sendHttpRequest clientCfg
      ⟨.post, ["raw"], [], [], .raw "application/octet-stream" over257, none⟩
    match resp413 with
    | .ok r =>
      assertEq "413 oversized body status" r.status.toCode 413
      match r.body with
      | .json _ => pure ()
      | other => throw (IO.userError s!"expected JSON 413 body, got {repr other}")
    | .error e => throw (IO.userError s!"413 transport error: {e}")
    let resp500 ← sendHttpRequest clientCfg ⟨.get, ["boom"], [], [], .empty, none⟩
    match resp500 with
    | .ok r =>
      assertEq "500 handler crash status" r.status.toCode 500
      match r.body with
      | .json _ => pure ()
      | other => throw (IO.userError s!"expected JSON 500 body, got {repr other}")
    | .error e => throw (IO.userError s!"500 transport error: {e}")
    assertEq "onHandlerError called once" (← handlerErrors.get) 1
    -- 9. Client transport error cases: responseTooLarge, duplicate Host.
    let tinyClientCfg := ClientConfig.loopback localAddr.port (maxResponseBytes := 2)
    let respTooLarge ← sendHttpRequest tinyClientCfg ⟨.get, [], [], [], .empty, none⟩
    match respTooLarge with
    | .error (.responseTooLarge 2) => pure ()
    | other => throw (IO.userError s!"expected responseTooLarge 2, got {repr other}")
    let respDupHost ← sendHttpRequest clientCfg
      ⟨.get, [], [], [("host", "a"), ("host", "b")], .empty, none⟩
    match respDupHost with
    | .error (.invalidRequest _) => pure ()
    | other => throw (IO.userError s!"expected invalidRequest for duplicate Host, got {repr other}")
    -- 10. Verify RemoteAddr was populated on the server side.
    let seen ← remoteSeen.get
    if seen.isNone then
      throw (IO.userError "expected RemoteAddr to be populated by Std.Http.Server")
  -- 11. Verify withServer propagates action exceptions cleanly after shutdown.
  let propagated ←
    try
      withServer (ServerConfig.loopbackEphemeral) baseHandler fun _ ↦
        throw (IO.userError "expected-action-error")
      pure false
    catch _ => pure true
  assertEq "withServer propagates exception" propagated true
  -- 12. Verify connectFailed on closed port (port 1 on loopback is refused).
  let connFail ← sendHttpRequest (ClientConfig.loopback 1) ⟨.get, [], [], [], .empty, none⟩
  match connFail with
  | .error (.connectFailed _) => pure ()
  | other => throw (IO.userError s!"expected connectFailed, got {repr other}")
  IO.println "PolyFunServer.Http loopback tests passed!"

end PolyFunServer.HttpTest

/-- Test executable entrypoint. -/
def main : IO Unit :=
  PolyFunServer.HttpTest.runTests
