import LSpec
import PolyFunServer.Http

/-!
# Unit and live TCP tests for `PolyFunServer.Http.Stream`

Covers `SseEvent.encode` (multi-line `data:` with `\r\n`, `\n`, lone `\r`, `\r\r\n`,
CRLF/NUL sanitization in `event:`/`id:`, `retry:`), `BodyStream.readAllBounded`,
`sseResponse` header deduplication, live TCP streaming SSE responses, `HEAD` requests,
handler-error propagation, and unbuffered streaming request body consumption.
-/

namespace PolyFunServer.HttpTest.Stream

open LSpec PolyFunServer.Api PolyFunServer.Http

private def expectEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) :
    IO Unit := do
  if actual != expected then
    throw (IO.userError s!"[{label}] expected {repr expected}, got {repr actual}")

private def ioCase (label : String) (act : IO Unit) : Spec :=
  it label do
    match ← liftM (m := IO) act.toBaseIO with
    | .ok () => pure ()
    | .error err => fail (toString err)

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

private def pureStreamSpec : Spec :=
  describe "Pure streaming and SSE helpers" do
    it "sanitizes CR/LF/NUL and splits all SSE line endings" do
      let ev : SseEvent :=
        { event? := some "tick\r\nevil:1\x00"
          id? := some "42\n\r"
          retryMs? := some 1500
          data := "line1\r\nline2\nline3\rinject:bad\r\r\nend" }
      let encoded := (String.fromUTF8? ev.encode).getD ""
      let expected :=
        "event: tickevil:1\nid: 42\nretry: 1500\n" ++
        "data: line1\ndata: line2\ndata: line3\ndata: inject:bad\ndata: \ndata: end\n\n"
      shouldBe encoded expected
      shouldBe ((String.fromUTF8? (SseEvent.encode { data := "" })).getD "") "data: \n\n"
    it "deduplicates sseResponse headers while preserving custom headers" do
      let sseR := sseResponse BodyStream.empty
        [("content-type", "text/plain"), ("cache-control", "public"), ("x-custom", "1")]
      shouldBe (lookupHeaderAll sseR.headers "content-type") ["text/event-stream; charset=utf-8"]
      shouldBe (lookupHeader sseR.headers "x-custom") (some "1")
    ioCase "readAllBounded accepts exact streams and rejects oversize streams" do
      let sOk ← BodyStream.ofList ["ab".toUTF8, ByteArray.empty, "cde".toUTF8]
      match ← Std.Async.Async.block (sOk.readAllBounded 5) with
      | .ok bs => expectEq "readAllBounded ok" bs.data "abcde".toUTF8.data
      | .error e => throw (IO.userError s!"readAllBounded failed: {e}")
      let sBig ← BodyStream.ofList ["abcd".toUTF8, "efgh".toUTF8]
      match ← Std.Async.Async.block (sBig.readAllBounded 6) with
      | .error _ => pure ()
      | .ok _ => throw (IO.userError "expected readAllBounded error on oversize stream")

private def verifySseAndHead (cCfg : ClientConfig) : IO Unit := do
  match ← sendHttpRequest cCfg ⟨.get, ["events"], [], [], .empty, none⟩ with
  | .ok r =>
    expectEq "SSE status" r.status.toCode 200
    expectEq "SSE content-type" (lookupHeader r.headers "content-type")
      (some "text/event-stream; charset=utf-8")
    let expected :=
      "event: msg\nid: 1\ndata: hello\n\n" ++
      "event: msg\nid: 2\ndata: world\ndata: line2\n\n" ++
      "event: done\nid: 3\ndata: bye\n\n"
    match r.body with
    | .raw _ bs => expectEq "SSE payload" ((String.fromUTF8? bs).getD "") expected
    | other => throw (IO.userError s!"expected raw SSE body, got {repr other}")
  | .error e => throw (IO.userError s!"SSE request error: {e}")
  match ← sendHttpRequest cCfg ⟨.head, ["events"], [], [], .empty, none⟩ with
  | .ok r =>
    expectEq "HEAD SSE status" r.status.toCode 200
    expectEq "HEAD SSE empty body" r.body .empty
  | .error e => throw (IO.userError s!"HEAD SSE error: {e}")

private def verifyErrorsAndUpload (cCfg : ClientConfig) (errors : IO.Ref Nat) : IO Unit := do
  match ← sendHttpRequest cCfg ⟨.get, ["fail"], [], [], .empty, none⟩ with
  | .ok r => expectEq "failing stream handler 500" r.status.toCode 500
  | .error e => throw (IO.userError s!"fail stream error: {e}")
  expectEq "onHandlerError called" (← errors.get) 1
  match ← sendHttpRequest cCfg ⟨.get, ["bad-hdr"], [], [], .empty, none⟩ with
  | .ok r => expectEq "bad header stream handler 500" r.status.toCode 500
  | .error e => throw (IO.userError s!"bad header stream error: {e}")
  expectEq "onHandlerError called for bad header" (← errors.get) 2
  match ← sendHttpRequest cCfg
      ⟨.post, ["upload"], [], [], .raw "application/octet-stream" "123456".toUTF8, none⟩ with
  | .ok r =>
    expectEq "upload ok status" r.status.toCode 200
    expectEq "upload ok body" r.body (.raw "text/plain" "got:6".toUTF8)
  | .error e => throw (IO.userError s!"upload ok error: {e}")
  match ← sendHttpRequest cCfg
      ⟨.post, ["upload"], [], [], .raw "application/octet-stream" "01234567890".toUTF8, none⟩ with
  | .ok r => expectEq "upload oversize status" r.status.toCode 413
  | .error e => throw (IO.userError s!"upload oversize error: {e}")

/-- `LSpec` test suite for streaming bodies and SSE. -/
def spec : Spec :=
  describe "Streaming and SSE" do
    pureStreamSpec
    ioCase "serves SSE, HEAD, error hooks, and bounded uploads over live TCP" do
      let errors ← IO.mkRef 0
      let cfg := { ServerConfig.loopbackEphemeral with
        onHandlerError := fun _ ↦ errors.modify (· + 1) }
      withStreamingServer cfg streamTestHandler fun srv ↦ do
        let some localAddr := srv.localAddr
          | throw (IO.userError "expected bound localAddr")
        let cCfg := ClientConfig.loopback localAddr.port
        verifySseAndHead cCfg
        verifyErrorsAndUpload cCfg errors

end PolyFunServer.HttpTest.Stream
