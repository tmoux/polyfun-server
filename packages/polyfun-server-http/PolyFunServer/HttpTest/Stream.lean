import PolyFunServer.Http

/-!
# Unit and live TCP tests for `PolyFunServer.Http.Stream`

Covers `SseEvent.encode` (multi-line `data:` with `\r\n`, `\n`, lone `\r`, `\r\r\n`,
CRLF/NUL sanitization in `event:`/`id:`, `retry:`), `BodyStream.readAllBounded`,
`sseResponse` header deduplication, live TCP streaming SSE responses, `HEAD` requests,
handler-error propagation, and unbuffered streaming request body consumption.
-/

namespace PolyFunServer.HttpTest

open PolyFunServer.Api PolyFunServer.Http

private def checkEqStream {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) :
    IO Unit := do
  if actual != expected then
    throw (IO.userError s!"[{label}] expected {repr expected}, got {repr actual}")

private def runPureStreamTests : IO Unit := do
  let ev : SseEvent :=
    { event? := some "tick\r\nevil:1\x00"
      id? := some "42\n\r"
      retryMs? := some 1500
      data := "line1\r\nline2\nline3\rinject:bad\r\r\nend" }
  let encoded := (String.fromUTF8? ev.encode).getD ""
  checkEqStream "SseEvent.encode framing" encoded
    ("event: tickevil:1\nid: 42\nretry: 1500\n" ++
     "data: line1\ndata: line2\ndata: line3\ndata: inject:bad\ndata: \ndata: end\n\n")
  let emptyEv := (String.fromUTF8? (SseEvent.encode { data := "" })).getD ""
  checkEqStream "SseEvent empty data" emptyEv "data: \n\n"
  let sseR := sseResponse BodyStream.empty
    [("content-type", "text/plain"), ("cache-control", "public"), ("x-custom", "1")]
  checkEqStream "sseResponse single content-type"
    (lookupHeaderAll sseR.headers "content-type") ["text/event-stream; charset=utf-8"]
  checkEqStream "sseResponse preserves extra header"
    (lookupHeader sseR.headers "x-custom") (some "1")
  let sOk ← BodyStream.ofList ["ab".toUTF8, ByteArray.empty, "cde".toUTF8]
  match ← Std.Async.Async.block (sOk.readAllBounded 5) with
  | .ok bs => checkEqStream "readAllBounded ok" bs.data "abcde".toUTF8.data
  | .error e => throw (IO.userError s!"readAllBounded failed: {e}")
  let sBig ← BodyStream.ofList ["abcd".toUTF8, "efgh".toUTF8]
  match ← Std.Async.Async.block (sBig.readAllBounded 6) with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "expected readAllBounded error on oversize stream")

private def streamTestHandler (req : StreamingRequest) : Std.Async.Async StreamingResponse := do
  if req.path == ["events"] then
    sseResponseOfList
      [ { event? := some "msg", id? := some "1", data := "hello" }
      , { event? := some "msg", id? := some "2", data := "world\nline2" }
      , { event? := some "done", id? := some "3", data := "bye" } ]
  else if req.path == ["fail"] then
    throw (IO.userError "stream-handler-boom")
  else if req.path == ["bad-hdr"] then
    pure { status := .ok, headers := [("bad\r\nhdr", "1")], body := BodyStream.empty }
  else if req.path == ["upload"] then
    match ← req.body.readAllBounded 10 with
    | .error msg =>
      pure { status := .payloadTooLarge
             headers := [("content-type", "text/plain")]
             body := ← BodyStream.ofList [msg.toUTF8] }
    | .ok bytes =>
      pure { status := .ok
             headers := [("content-type", "text/plain")]
             body := ← BodyStream.ofList [s!"got:{bytes.size}".toUTF8] }
  else
    pure { status := .notFound, body := BodyStream.empty }

private def verifyLiveStreamRoutes (cCfg : ClientConfig) (errors : IO.Ref Nat) : IO Unit := do
  match ← sendHttpRequest cCfg ⟨.get, ["events"], [], [], .empty, none⟩ with
  | .ok r =>
    checkEqStream "SSE status" r.status.toCode 200
    checkEqStream "SSE content-type" (lookupHeader r.headers "content-type")
      (some "text/event-stream; charset=utf-8")
    let expected :=
      "event: msg\nid: 1\ndata: hello\n\n" ++
      "event: msg\nid: 2\ndata: world\ndata: line2\n\n" ++
      "event: done\nid: 3\ndata: bye\n\n"
    match r.body with
    | .raw _ bs => checkEqStream "SSE payload" ((String.fromUTF8? bs).getD "") expected
    | other => throw (IO.userError s!"expected raw SSE body, got {repr other}")
  | .error e => throw (IO.userError s!"SSE request error: {e}")
  match ← sendHttpRequest cCfg ⟨.head, ["events"], [], [], .empty, none⟩ with
  | .ok r =>
    checkEqStream "HEAD SSE status" r.status.toCode 200
    checkEqStream "HEAD SSE empty body" r.body .empty
  | .error e => throw (IO.userError s!"HEAD SSE error: {e}")
  match ← sendHttpRequest cCfg ⟨.get, ["fail"], [], [], .empty, none⟩ with
  | .ok r => checkEqStream "failing stream handler 500" r.status.toCode 500
  | .error e => throw (IO.userError s!"fail stream error: {e}")
  checkEqStream "onHandlerError called" (← errors.get) 1
  match ← sendHttpRequest cCfg ⟨.get, ["bad-hdr"], [], [], .empty, none⟩ with
  | .ok r => checkEqStream "bad header stream handler 500" r.status.toCode 500
  | .error e => throw (IO.userError s!"bad header stream error: {e}")
  checkEqStream "onHandlerError called for bad header" (← errors.get) 2
  match ← sendHttpRequest cCfg
      ⟨.post, ["upload"], [], [], .raw "application/octet-stream" "123456".toUTF8, none⟩ with
  | .ok r =>
    checkEqStream "upload ok status" r.status.toCode 200
    checkEqStream "upload ok body" r.body (.raw "text/plain" "got:6".toUTF8)
  | .error e => throw (IO.userError s!"upload ok error: {e}")
  match ← sendHttpRequest cCfg
      ⟨.post, ["upload"], [], [], .raw "application/octet-stream" "01234567890".toUTF8, none⟩ with
  | .ok r => checkEqStream "upload oversize status" r.status.toCode 413
  | .error e => throw (IO.userError s!"upload oversize error: {e}")

/-- Run all streaming & SSE tests. -/
def runStreamTests : IO Unit := do
  runPureStreamTests
  let errors ← IO.mkRef 0
  let cfg := { ServerConfig.loopbackEphemeral with
    onHandlerError := fun _ ↦ errors.modify (· + 1) }
  withStreamingServer cfg streamTestHandler fun srv ↦ do
    let some localAddr := srv.localAddr
      | throw (IO.userError "expected bound localAddr")
    verifyLiveStreamRoutes (ClientConfig.loopback localAddr.port) errors
  IO.println "PolyFunServer.Http streaming & SSE tests passed!"

end PolyFunServer.HttpTest
