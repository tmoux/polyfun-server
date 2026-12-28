import PolyFunServer.Http
import PolyFunServer.HttpTest.Middleware
import PolyFunServer.HttpTest.Stream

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

instance : ErrorStatus NoteErr where
  toStatus | .notFound => .notFound

/-- `GET /` root health endpoint. -/
abbrev rootEp : Endpoint PUnit PUnit :=
  Get PlainText

/-- `GET /notes/:id?tag=<String>&full` with optional header and typed error response. -/
abbrev getNoteEp : Endpoint PUnit PUnit :=
  "notes" :> Capture "id" Nat :> Query "tag" (Option String) :> Query "full" Bool :>
    Header "x-req" (Option String) :> Get (WithHeader "x-echo" String (Except NoteErr Note))

/-- `POST /notes` accepting JSON and returning `201 Created`. -/
abbrev createNoteEp : Endpoint PUnit PUnit :=
  "notes" :> Body Note :> Post (Created Note)

/-- `POST /raw` accepting raw octet-stream bytes. -/
abbrev rawEchoEp : Endpoint PUnit PUnit :=
  "raw" :> RawBody "application/octet-stream" :> Post PlainText

/-- `GET /echo/:seg` echoing a percent-decoded path capture as `PlainText` (including empty). -/
abbrev pathEchoEp : Endpoint PUnit PUnit :=
  "echo" :> Capture "seg" String :> Get PlainText

/-- `DELETE /notes/:id` returning `204 No Content`. -/
abbrev deleteNoteEp : Endpoint PUnit PUnit :=
  "notes" :> Capture "id" Nat :> Delete (NoContent)

/-- Combined loopback test API. -/
abbrev testApi : ApiSpec PUnit PUnit :=
  rootEp :<|> getNoteEp :<|> createNoteEp :<|> rawEchoEp :<|> pathEchoEp :<|> deleteNoteEp

/-- Pure `IO` handlers for `testApi`. -/
def testHandlers : testApi.ServerT IO :=
  (pure (PlainText.mk "alive") : IO PlainText) :<|>
  (fun id tag full hdr ↦ do
     if id == 1 then
       let suffix := tag.getD "none" ++ (if full then ":full" else "")
       pure ⟨hdr.getD "missing", .ok ⟨1, s!"note-{suffix}"⟩⟩
     else
       pure ⟨hdr.getD "missing", .error .notFound⟩) :<|>
  (fun note ↦ pure ⟨note.id + 100, note.text⟩) :<|>
  (fun bytes ↦ pure (PlainText.mk s!"bytes:{bytes.size}")) :<|>
  (fun seg ↦ pure (PlainText.mk (if seg == "empty" then "" else seg))) :<|>
  (fun _id ↦ pure ())

/-- Assert a boolean condition with a clear failure message. -/
def assertEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"[{label}] expected {repr expected}, got {repr actual}")

/-- Run a minimal raw TCP server serving a scripted list of `(response, closeAfter)` pairs,
re-accepting when the client closes an idle socket, tracking total accepted connections, and
always closing sockets before returning. -/
private def withRawServer (responses : List (String × Bool))
    (f : UInt16 → IO.Ref Nat → IO Unit) : IO Unit := do
  let srvSock ← (Std.Async.TCP.Socket.Server.mk : IO Std.Async.TCP.Socket.Server)
  srvSock.bind (mkSocketAddress (.v4 (.ofParts 127 0 0 1)) 0)
  srvSock.listen 8
  let addr ← srvSock.getSockName
  let acceptCount ← IO.mkRef 0
  let task ← IO.asTask do
    Std.Async.Async.block do
      let mut conn? : Option Std.Async.TCP.Socket.Client := none
      try
        for (respStr, closeAfter) in responses do
          let c ← match conn? with
            | some existing =>
              match ← existing.recv? 4096 with
              | some _ => pure existing
              | none =>
                try (existing.close : IO Unit) catch _ => pure ()
                conn? := none
                acceptCount.modify (· + 1)
                let next ← srvSock.accept
                let _ ← next.recv? 4096
                pure next
            | none =>
              acceptCount.modify (· + 1)
              let next ← srvSock.accept
              let _ ← next.recv? 4096
              pure next
          c.send respStr.toUTF8
          if closeAfter then
            try (c.close : IO Unit) catch _ => pure ()
            conn? := none
          else
            conn? := some c
      finally
        if let some c := conn? then
          try (c.close : IO Unit) catch _ => pure ()
        try (srvSock.close : IO Unit) catch _ => pure ()
  try
    f addr.port acceptCount
  finally
    try (srvSock.close : IO Unit) catch _ => pure ()
    let _ ← IO.wait task

/-- Verify `HttpPool` keep-alive reuse, `204`/`HEAD`/`Content-Length: 0`, multiple `Connection`
headers, stale-socket retry (GET vs POST), HTTP/1.0, trailing bytes, `maxIdle = 0`, idle expiry,
and timeout non-retry. -/
private def runPoolTests : IO Unit := do
  -- 5 requests on 1 keep-alive socket (including 204, HEAD, Content-Length: 0), then
  -- Connection: close (second connection), then another keep-alive request (still conn #2).
  withRawServer [
    ("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nok", false),
    ("HTTP/1.1 204 No Content\r\n\r\n", false),
    ("HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n", false),
    ("HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n", false),
    ("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nhi", false),
    ("HTTP/1.1 200 OK\r\nConnection: keep-alive\r\n" ++
      "Connection: close\r\nContent-Length: 3\r\n\r\nbye", true),
    ("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nok", true)
  ] fun kaPort kaAccepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback kaPort, maxIdle := 4 } fun pool ↦ do
      match ← pool.send ⟨.get, ["a"], [], [], .empty, none⟩ with
      | .ok r => assertEq "ka 200" r.status.toCode 200
      | .error e => throw (IO.userError s!"ka 200 error: {e}")
      match ← pool.send ⟨.delete, ["b"], [], [], .empty, none⟩ with
      | .ok r => assertEq "ka 204" r.status.toCode 204
      | .error e => throw (IO.userError s!"ka 204 error: {e}")
      match ← pool.send ⟨.head, ["c"], [], [], .empty, none⟩ with
      | .ok r => assertEq "ka HEAD" r.status.toCode 200
      | .error e => throw (IO.userError s!"ka HEAD error: {e}")
      match ← pool.send ⟨.get, ["d"], [], [], .empty, none⟩ with
      | .ok r => assertEq "ka CL:0" r.status.toCode 200
      | .error e => throw (IO.userError s!"ka CL:0 error: {e}")
      match ← pool.send ⟨.get, ["e"], [], [], .empty, none⟩ with
      | .ok r => assertEq "ka 5th reuse" r.status.toCode 200
      | .error e => throw (IO.userError s!"ka 5th error: {e}")
      assertEq "ka reused 1 TCP connection" (← kaAccepts.get) 1
      match ← pool.send ⟨.get, ["f"], [], [], .empty, none⟩ with
      | .ok r => assertEq "ka multi-connection close" r.status.toCode 200
      | .error e => throw (IO.userError s!"ka multi-conn error: {e}")
      match ← pool.send ⟨.get, ["g"], [], [], .empty, none⟩ with
      | .ok r => assertEq "ka after close" r.status.toCode 200
      | .error e => throw (IO.userError s!"ka after close error: {e}")
      assertEq "ka opened 2nd TCP connection after close" (← kaAccepts.get) 2
  -- Stale retry: GET retries on fresh conn; POST does NOT retry.
  withRawServer [
    ("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 5\r\n\r\nfirst", true),
    ("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 9\r\n\r\nrecovered", true)
  ] fun stalePort staleAccepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback stalePort } fun pool ↦ do
      match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
      | .ok r =>
        match r.body with
        | .raw _ bs => assertEq "stale GET req1" (String.fromUTF8? bs) (some "first")
        | other => throw (IO.userError s!"unexpected req1 body: {repr other}")
      | .error e => throw (IO.userError s!"stale GET req1 error: {e}")
      IO.sleep 30
      match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
      | .ok r =>
        match r.body with
        | .raw _ bs => assertEq "stale GET req2" (String.fromUTF8? bs) (some "recovered")
        | other => throw (IO.userError s!"unexpected req2 body: {repr other}")
      | .error e => throw (IO.userError s!"stale GET req2 error: {e}")
      assertEq "stale GET dialed fresh conn" (← staleAccepts.get) 2
  withRawServer [
    ("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nok", true)
  ] fun postPort postAccepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback postPort } fun pool ↦ do
      match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
      | .ok r => assertEq "stale POST setup" r.status.toCode 200
      | .error e => throw (IO.userError s!"stale POST setup error: {e}")
      IO.sleep 30
      match ← pool.send ⟨.post, [], [], [], .empty, none⟩ with
      | .error _ => pure ()
      | .ok r => throw (IO.userError s!"expected POST failure without retry, got {r.status.toCode}")
      assertEq "stale POST did not dial 2nd conn" (← postAccepts.get) 1
  -- HTTP/1.0, trailing bytes, maxIdle=0, idleTimeoutMs, and connectTimeoutMs=some 0.
  withRawServer [
    ("HTTP/1.0 200 OK\r\nContent-Length: 2\r\n\r\nv1", true),
    ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nokEXTRA", true),
    ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", true)
  ] fun miscPort miscAccepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback miscPort } fun pool ↦ do
      match ← pool.send ⟨.get, ["h10"], [], [], .empty, none⟩ with
      | .ok r => assertEq "HTTP/1.0 status" r.status.toCode 200
      | .error e => throw (IO.userError s!"HTTP/1.0 error: {e}")
      match ← pool.send ⟨.get, ["trail"], [], [], .empty, none⟩ with
      | .ok r => assertEq "trailing bytes status" r.status.toCode 200
      | .error e => throw (IO.userError s!"trailing bytes error: {e}")
      match ← pool.send ⟨.get, ["after"], [], [], .empty, none⟩ with
      | .ok r => assertEq "after trailing status" r.status.toCode 200
      | .error e => throw (IO.userError s!"after trailing error: {e}")
      assertEq "HTTP/1.0 and trailing bytes not reused" (← miscAccepts.get) 3
  withRawServer [
    ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", false),
    ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", true)
  ] fun max0Port max0Accepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback max0Port, maxIdle := 0 } fun pool ↦ do
      let _ ← pool.send ⟨.get, [], [], [], .empty, none⟩
      let _ ← pool.send ⟨.get, [], [], [], .empty, none⟩
      assertEq "maxIdle=0 opens new connection each time" (← max0Accepts.get) 2
  let zeroConnCfg := { ClientConfig.loopback 1 with connectTimeoutMs := some 0 }
  match ← sendHttpRequest zeroConnCfg ⟨.get, [], [], [], .empty, none⟩ with
  | .error .timedOut => pure ()
  | other => throw (IO.userError s!"expected connectTimeoutMs=0 timedOut, got {repr other}")
  withRawServer [
    ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", false),
    ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", true)
  ] fun idlePort idleAccepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback idlePort, idleTimeoutMs := 20 }
      fun pool ↦ do
      let _ ← pool.send ⟨.get, [], [], [], .empty, none⟩
      IO.sleep 45
      let _ ← pool.send ⟨.get, [], [], [], .empty, none⟩
      assertEq "idleTimeoutMs evicted old socket" (← idleAccepts.get) 2
  -- `.timedOut` on a reused socket does NOT retry (no doubled wait).
  let slowSock ← (Std.Async.TCP.Socket.Server.mk : IO Std.Async.TCP.Socket.Server)
  slowSock.bind (mkSocketAddress (.v4 (.ofParts 127 0 0 1)) 0)
  slowSock.listen 4
  let slowAddr ← slowSock.getSockName
  let slowAccepts ← IO.mkRef 0
  let slowTask ← IO.asTask do
    Std.Async.Async.block do
      slowAccepts.modify (· + 1)
      let c ← slowSock.accept
      try
        let _ ← c.recv? 1024
        c.send "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok".toUTF8
        let _ ← c.recv? 1024
        Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 250)
      finally
        try (c.close : IO Unit) catch _ => pure ()
        try (slowSock.close : IO Unit) catch _ => pure ()
  try
    let slowCfg := { ClientConfig.loopback slowAddr.port with
      readTimeoutMs := some 60, requestTimeoutMs := some 500 }
    HttpPool.withPool { client := slowCfg, maxRetriesOnStale := 2 } fun pool ↦ do
      let _ ← pool.send ⟨.get, [], [], [], .empty, none⟩
      let t0 ← IO.monoMsNow
      match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
      | .error .timedOut => pure ()
      | other => throw (IO.userError s!"expected reused timedOut, got {repr other}")
      let elapsed := (← IO.monoMsNow) - t0
      assertEq "reused timeout did not retry (no extra accept)" (← slowAccepts.get) 1
      if elapsed ≥ 180 then
        throw (IO.userError s!"reused timeout took too long ({elapsed}ms), likely retried")
  finally
    try (slowSock.close : IO Unit) catch _ => pure ()
    let _ ← IO.wait slowTask

/-- Exercise `HttpPool` `maxInFlight` concurrency cap, `acquireTimeoutMs` (including `some 0`),
slot leak freedom after timeout, `maxInFlight = some 0`, and `HttpPool.close` waking blocked
waiters. Uses `IO.Promise` latches instead of blind sleeps for holder synchronization. -/
private def runPoolConcurrencyTests : IO Unit := do
  -- `maxInFlight = some 0` fails immediately instead of deadlocking.
  HttpPool.withPool { client := ClientConfig.loopback 1, maxInFlight := some 0 } fun zeroPool ↦ do
    match ← zeroPool.send ⟨.get, [], [], [], .empty, none⟩ with
    | .error (.ioError _) => pure ()
    | other => throw (IO.userError s!"expected maxInFlight=0 error, got {repr other}")
  let stats ← Std.Mutex.new ((0 : Nat), (0 : Nat))
  let enteredRef ← IO.mkRef (none : Option (IO.Promise Unit))
  let releaseRef ← IO.mkRef (none : Option (IO.Promise Unit))
  let slowHandler : Handler IO (HttpWire HttpBody) :=
    ⟨fun req ↦ do
      stats.atomically do
        let (cur, peak) ← get
        let cur' := cur + 1
        set (cur', max peak cur')
      try
        if req.path == ["latch"] then
          if let some p ← enteredRef.get then p.resolve ()
          if let some rel ← releaseRef.get then
            let _ ← IO.wait rel.result?
        else
          IO.sleep 80
        pure ⟨.ok, [], .raw "text/plain; charset=utf-8" "ok".toUTF8⟩
      finally
        stats.atomically do
          let (cur, peak) ← get
          set (cur - 1, peak)⟩
  withServer ServerConfig.loopbackEphemeral slowHandler fun srv ↦ do
    let some localAddr := srv.localAddr
      | throw (IO.userError "expected bound localAddr on concurrency server")
    let clientCfg := ClientConfig.loopback localAddr.port
    -- 1. 6 concurrent requests with maxInFlight = some 2 -> peak ≤ 2 and all 6 succeed.
    HttpPool.withPool { client := clientCfg, maxIdle := 4, maxInFlight := some 2,
                        acquireTimeoutMs := some 3000 } fun pool ↦ do
      let mut tasks : Array
          (Task (Except IO.Error (Except TransportError (HttpResponse HttpBody)))) := #[]
      for _ in [0:6] do
        let t ← IO.asTask (pool.send ⟨.get, [], [], [], .empty, none⟩)
        tasks := tasks.push t
      for t in tasks do
        match ← IO.wait t with
        | .ok (.ok r) => assertEq "maxInFlight req status" r.status.toCode 200
        | .ok (.error e) => throw (IO.userError s!"maxInFlight transport error: {e}")
        | .error e => throw e
    let (curAfter1, peak) ← stats.atomically get
    assertEq "all handlers exited after maxInFlight test" curAfter1 0
    if peak > 2 || peak == 0 then
      throw (IO.userError s!"expected 1 ≤ peak ≤ 2 with maxInFlight=2, got peak={peak}")
    -- 2. acquireTimeoutMs (both `some 0` and `some 50`) times out without leaking slots.
    HttpPool.withPool { client := clientCfg, maxInFlight := some 1,
                        acquireTimeoutMs := some 50 } fun pool ↦ do
      let entered ← IO.Promise.new
      let release ← IO.Promise.new
      enteredRef.set (some entered)
      releaseRef.set (some release)
      let holder ← IO.asTask (pool.send ⟨.get, ["latch"], [], [], .empty, none⟩)
      let _ ← IO.wait entered.result?
      match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
      | .error .timedOut => pure ()
      | other => throw (IO.userError s!"expected acquire timedOut, got {repr other}")
      release.resolve ()
      match ← IO.wait holder with
      | .ok (.ok r) => assertEq "slot holder status" r.status.toCode 200
      | other => throw (IO.userError s!"slot holder failed: {repr other}")
      match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
      | .ok r => assertEq "post-timeout slot reusable" r.status.toCode 200
      | .error e => throw (IO.userError s!"post-timeout slot leaked: {e}")
    HttpPool.withPool { client := clientCfg, maxInFlight := some 1,
                        acquireTimeoutMs := some 0 } fun pool0 ↦ do
      let entered ← IO.Promise.new
      let release ← IO.Promise.new
      enteredRef.set (some entered)
      releaseRef.set (some release)
      let holder ← IO.asTask (pool0.send ⟨.get, ["latch"], [], [], .empty, none⟩)
      let _ ← IO.wait entered.result?
      match ← pool0.send ⟨.get, [], [], [], .empty, none⟩ with
      | .error .timedOut => pure ()
      | other => throw (IO.userError s!"expected acquireTimeoutMs=0 timedOut, got {repr other}")
      release.resolve ()
      match ← IO.wait holder with
      | .ok (.ok r) => assertEq "holder0 status" r.status.toCode 200
      | other => throw (IO.userError s!"holder0 failed: {repr other}")
    -- 3. HttpPool.close wakes blocked waiters promptly with closed error.
    let closePool ← HttpPool.new { client := clientCfg, maxInFlight := some 1,
                                   acquireTimeoutMs := some 5000 }
    let entered ← IO.Promise.new
    let release ← IO.Promise.new
    enteredRef.set (some entered)
    releaseRef.set (some release)
    let holder ← IO.asTask (closePool.send ⟨.get, ["latch"], [], [], .empty, none⟩)
    let _ ← IO.wait entered.result?
    let waiter ← IO.asTask (closePool.send ⟨.get, [], [], [], .empty, none⟩)
    IO.sleep 30
    let t0 ← IO.monoMsNow
    closePool.close
    match ← IO.wait waiter with
    | .ok (.error (.ioError _)) => pure ()
    | other => throw (IO.userError s!"expected closed wakeup error, got {repr other}")
    let elapsed := (← IO.monoMsNow) - t0
    if elapsed ≥ 1000 then
      throw (IO.userError s!"close wakeup took too long ({elapsed}ms)")
    release.resolve ()
    match ← IO.wait holder with
    | .ok (.ok r) => assertEq "close holder finished cleanly" r.status.toCode 200
    | other => throw (IO.userError s!"close holder failed: {repr other}")
    let (curFinal, _) ← stats.atomically get
    assertEq "all handlers exited after concurrency tests" curFinal 0

private def runCodecAndTimeoutRegressionTests : IO Unit := do
  let smallSrvCfg := ServerConfig.loopbackEphemeral (maxBodyBytes := 1024)
  assertEq "effectiveHttpConfig maxBodySize bounded"
    smallSrvCfg.effectiveHttpConfig.maxBodySize (1024 + 4096)
  assertEq "effectiveHttpConfig maxChunkSize bounded"
    smallSrvCfg.effectiveHttpConfig.maxChunkSize 4096
  for _ in [0:50] do
    match ← Std.Async.Async.block (withTimeout (some 100) (pure (.ok (42 : Nat)))) with
    | .ok n => assertEq "withTimeout stress value" n 42
    | .error e => throw (IO.userError s!"spurious withTimeout error: {e}")
  let connectHead : Std.Http.Request.Head :=
    { method := .connect, version := .v11
      uri := .originForm { segments := #[], absolute := true } none, headers := .empty }
  assertEq "validateRequestTarget rejects CONNECT" (validateRequestTarget connectHead).isOk false
  let authHead : Std.Http.Request.Head :=
    { method := .get, version := .v11
      uri := .authorityForm
        { host := .ipv4 (Std.Net.IPv4Addr.ofParts 127 0 0 1), port := .value 443 }
      headers := .empty }
  assertEq "validateRequestTarget rejects authorityForm"
    (validateRequestTarget authHead).isOk false
  assertEq "toStdRequestHead rejects [\"\"] path"
    (toStdRequestHead "127.0.0.1:80" ⟨.get, [""], [], [], .empty, none⟩).isOk false
  match ← Std.Async.Async.block (toStdResponse? ⟨.ok, [("bad\r\nhdr", "x")], .empty⟩) with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "expected toStdResponse? error on invalid header")

private def runPoolAndAppRegressionTests : IO Unit := do
  let (mockCli, mockSrv) ← Std.Http.Internal.Mock.new
  let srvMockTask ← IO.asTask do
    Std.Async.Async.block do
      let _ ← mockSrv.recv?
      let respStr :=
        "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 4\r\n\r\nmock"
      mockSrv.send respStr.toUTF8
      Std.Http.Transport.close mockSrv
  TransportPool.withPool { client := ClientConfig.loopback 0, maxIdle := 1 }
      (fun _ ↦ pure (.ok mockCli)) fun mpool ↦ do
    match ← mpool.send ⟨.get, ["m"], [], [], .empty, none⟩ with
    | .ok r => assertEq "Mock TransportPool status" r.status.toCode 200
    | .error e => throw (IO.userError s!"Mock TransportPool error: {e}")
  let _ ← IO.wait srvMockTask
  match ← Std.Async.Async.block (resolveTarget (ClientConfig.forHost "localhost" 8080)) with
  | .ok addrs =>
    if addrs.isEmpty then throw (IO.userError "expected localhost DNS addresses")
  | .error e => throw (IO.userError s!"DNS resolve localhost failed: {e}")
  -- releaseSocket evicts expired idle sockets before enforcing maxIdle.
  withRawServer [
    ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", false),
    ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", false),
    ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", true)
  ] fun evPort evAccepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback evPort, maxIdle := 1, idleTimeoutMs := 25 }
        fun pool ↦ do
      let _ ← pool.send ⟨.get, ["a"], [], [], .empty, none⟩
      IO.sleep 45
      let _ ← pool.send ⟨.get, ["b"], [], [], .empty, none⟩
      let _ ← pool.send ⟨.get, ["c"], [], [], .empty, none⟩
      assertEq "releaseSocket evicted expired socket and reused fresh" (← evAccepts.get) 2
  let app :=
    (HttpApp.ofApi testApi testHandlers)
      |>.withStaticJsonRoute ["meta", "spec"] (Lean.Json.mkObj [("ok", true)])
      |>.withSecurityHeaders {}
  let tc ← testClient app
  match ← tc.send ⟨.get, ["meta", "spec"], [], [], .empty, none⟩ with
  | .ok r =>
    assertEq "testClient static route 200" r.status.toCode 200
    assertEq "testClient security header"
      (lookupHeader r.headers "x-content-type-options") (some "nosniff")
  | .error e => throw (IO.userError s!"testClient static route error: {e}")
  match ← ExceptT.run (tc.apiClient testApi).left with
  | .ok (.ok body) => assertEq "testClient typed apiClient" body.text "alive"
  | other => throw (IO.userError s!"testClient typed error: {repr other}")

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
      if req.path == ["close-me"] then
        return ⟨.ok, [("connection", "close")], .raw "text/plain; charset=utf-8" "bye".toUTF8⟩
      if req.path == ["slow"] then
        IO.sleep 250
        return ⟨.ok, [], .raw "text/plain; charset=utf-8" "late".toUTF8⟩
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
    -- 10b. Verify HttpPool keep-alive reuse, Connection: close handling, and typed pool client.
    HttpPool.withPool { client := clientCfg, maxIdle := 4 } fun pool ↦ do
      let poolCli := pool.apiClient testApi
      for _ in [0:5] do
        match ← ExceptT.run poolCli.left with
        | .ok (.ok body) => assertEq "pool keep-alive body" body.text "alive"
        | other => throw (IO.userError s!"expected alive from pool, got {repr other}")
      match ← pool.send ⟨.get, ["close-me"], [], [], .empty, none⟩ with
      | .ok r => assertEq "pool Connection: close status" r.status.toCode 200
      | .error e => throw (IO.userError s!"pool close-me error: {e}")
      match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
      | .ok r => assertEq "pool post-close status" r.status.toCode 200
      | .error e => throw (IO.userError s!"pool post-close error: {e}")
    -- 10c. Verify readTimeoutMs and requestTimeoutMs both trigger TransportError.timedOut.
    let readTimeoutCfg := { clientCfg with readTimeoutMs := some 50, requestTimeoutMs := some 500 }
    match ← sendHttpRequest readTimeoutCfg ⟨.get, ["slow"], [], [], .empty, none⟩ with
    | .error .timedOut => pure ()
    | other => throw (IO.userError s!"expected read timedOut, got {repr other}")
    let reqTimeoutCfg := { clientCfg with readTimeoutMs := none, requestTimeoutMs := some 50 }
    match ← sendHttpRequest reqTimeoutCfg ⟨.get, ["slow"], [], [], .empty, none⟩ with
    | .error .timedOut => pure ()
    | other => throw (IO.userError s!"expected request timedOut, got {repr other}")
  -- 10d. Run dedicated HttpPool keep-alive, stale-retry, HTTP/1.0, and timeout tests.
  runPoolTests
  -- 10e. Run HttpPool maxInFlight concurrency cap, acquireTimeoutMs, and close-wakeup tests.
  runPoolConcurrencyTests
  -- 10f. Run middleware and observability tests.
  runMiddlewareTests
  -- 10g. Run streaming body and SSE tests.
  runStreamTests
  -- 10h. Run transport/codec/pool/timeout/DNS/HttpApp regression tests.
  runCodecAndTimeoutRegressionTests
  runPoolAndAppRegressionTests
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
