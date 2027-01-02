import LSpec
import PolyFunServer.Api
import PolyFunServer.Http
import PolyFunServer.Http.OpenApi
import PolyFunServer.HttpTest.Middleware
import PolyFunServer.HttpTest.Stream
import PolyFunServer.HttpTest.Property

/-!
# Live loopback TCP and pool integration tests for `PolyFunServer.Http`

Starts real HTTP/1.1 servers on `127.0.0.1:0` and zero-socket `Std.Http.Internal.Mock` transports
to exercise typed clients, codecs, `HttpPool`/`TransportPool` keep-alive, stale-connection retry,
clock-injected idle eviction, `maxInFlight` concurrency barriers, and close wakeups without sleeps.
-/

namespace PolyFunServer.HttpTest

open LSpec PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api PolyFunServer.Http
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

/-- Sample JSON item exchanged over TCP. -/
structure Note where
  /-- Note id. -/
  id : Nat
  /-- Note text. -/
  text : String
  deriving DecidableEq, Repr

instance : WireCodec Note :=
  WireCodec.ofRetraction (α := Nat × String) (fun (n : Note) ↦ (n.id, n.text))
    (fun (id, text) ↦ ⟨id, text⟩)

/-- Typed domain error for loopback tests. -/
inductive NoteErr where
  /-- Note does not exist. -/
  | notFound
  deriving DecidableEq, Repr

instance : WireCodec NoteErr :=
  WireCodec.ofPrism (α := String)
    (fun | .notFound => "not_found")
    (fun | "not_found" => .ok .notFound | s => .error (.parse "NoteErr" s))

instance : ErrorStatus NoteErr where
  toStatus | .notFound => .notFound

/-- `GET /` root health endpoint. -/
abbrev rootEp : Endpoint PUnit PUnit := Get PlainText

/-- `GET /notes/:id?tag=<String>&full` with optional header and typed error response. -/
abbrev getNoteEp : Endpoint PUnit PUnit :=
  "notes" :> Capture "id" Nat :> Query "tag" (Option String) :> Query "full" Bool :>
    Header "x-req" (Option String) :> Get (WithHeader "x-echo" String (Except NoteErr Note))

/-- `POST /notes` accepting JSON and returning `201 Created`. -/
abbrev createNoteEp : Endpoint PUnit PUnit := "notes" :> Body Note :> Post (Created Note)

/-- `POST /raw` accepting raw octet-stream bytes. -/
abbrev rawEchoEp : Endpoint PUnit PUnit :=
  "raw" :> RawBody "application/octet-stream" :> Post PlainText

/-- `GET /echo/:seg` echoing a percent-decoded path capture as `PlainText` (including empty). -/
abbrev pathEchoEp : Endpoint PUnit PUnit := "echo" :> Capture "seg" String :> Get PlainText

/-- `DELETE /notes/:id` returning `204 No Content`. -/
abbrev deleteNoteEp : Endpoint PUnit PUnit := "notes" :> Capture "id" Nat :> Delete NoContent

/-- Combined loopback test API. -/
abbrev testApi : ApiSpec PUnit PUnit :=
  rootEp :<|> getNoteEp :<|> createNoteEp :<|> rawEchoEp :<|> pathEchoEp :<|> deleteNoteEp

/-- Pure `IO` handlers for `testApi`. -/
def testHandlers : testApi.Server IO :=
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

private def ioCase (label : String) (act : IO Unit) : Spec :=
  it label do
    match ← liftM (m := IO) act.toBaseIO with
    | .ok () => pure ()
    | .error err => fail (toString err)

private def serveRawStep (srvSock : Std.Async.TCP.Socket.Server)
    (conn? : Option Std.Async.TCP.Socket.Client) (acceptCount : IO.Ref Nat)
    (respStr : String) (closeAfter : Bool) :
    Std.Async.Async (Option Std.Async.TCP.Socket.Client) := do
  let c ← match conn? with
    | some existing =>
      match ← existing.recv? 4096 with
      | some _ => pure existing
      | none =>
        try (existing.close : IO Unit) catch _ => pure ()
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
    pure none
  else
    pure (some c)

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
          conn? ← serveRawStep srvSock conn? acceptCount respStr closeAfter
      finally
        if let some c := conn? then try (c.close : IO Unit) catch _ => pure ()
        try (srvSock.close : IO Unit) catch _ => pure ()
  try f addr.port acceptCount
  finally
    try (srvSock.close : IO Unit) catch _ => pure ()
    let _ ← IO.wait task

private def verifyPoolKeepAlive : IO Unit := do
  let responses :=
    [ ("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nok", false)
    , ("HTTP/1.1 204 No Content\r\n\r\n", false)
    , ("HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n", false)
    , ("HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n", false)
    , ("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nhi", false)
    , ("HTTP/1.1 200 OK\r\nConnection: keep-alive\r\n" ++
        "Connection: close\r\nContent-Length: 3\r\n\r\nbye", true)
    , ("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nok", true) ]
  withRawServer responses fun kaPort kaAccepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback kaPort, maxIdle := 4 } fun pool ↦ do
      let checks :=
        [ ("ka 200", Std.Http.Method.get, "a", 200)
        , ("ka 204", .delete, "b", 204)
        , ("ka HEAD", .head, "c", 200)
        , ("ka CL:0", .get, "d", 200)
        , ("ka 5th reuse", .get, "e", 200) ]
      for (label, m, seg, code) in checks do
        match ← pool.send ⟨m, [seg], [], [], .empty, none⟩ with
        | .ok r => checkEq label r.status.toCode code
        | .error e => throw (IO.userError s!"{label} error: {e}")
      checkEq "ka reused 1 TCP connection" (← kaAccepts.get) 1
      match ← pool.send ⟨.get, ["f"], [], [], .empty, none⟩ with
      | .ok r => checkEq "ka multi-connection close" r.status.toCode 200
      | .error e => throw (IO.userError s!"ka multi-conn error: {e}")
      match ← pool.send ⟨.get, ["g"], [], [], .empty, none⟩ with
      | .ok r => checkEq "ka after close" r.status.toCode 200
      | .error e => throw (IO.userError s!"ka after close error: {e}")
      checkEq "ka opened 2nd TCP connection after close" (← kaAccepts.get) 2

private def spawnMockPair (tasks : IO.Ref (List (Task (Except IO.Error Unit))))
    (dialCount : IO.Ref Nat) (steps : List (String × Bool))
    (closedProm? : Option (IO.Promise Unit) := none) : IO Std.Http.Internal.Mock.Client := do
  let (mockCli, mockSrv) ← Std.Http.Internal.Mock.new
  dialCount.modify (· + 1)
  let t ← IO.asTask do
    Std.Async.Async.block do
      try
        for (respStr, closeAfter) in steps do
          let _ ← mockSrv.recv?
          mockSrv.send respStr.toUTF8
          if closeAfter then
            Std.Http.Transport.close mockSrv
            if let some p := closedProm? then p.resolve ()
      finally
        try Std.Http.Transport.close mockSrv catch _ => pure ()
        if let some p := closedProm? then p.resolve ()
  tasks.modify (t :: ·)
  pure mockCli

private def joinMockTasks (tasks : IO.Ref (List (Task (Except IO.Error Unit))))
    (propagate : Bool) : IO Unit := do
  for t in (← tasks.get) do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error err => if propagate then throw err

private def verifyMockStaleRetry
    (tasks : IO.Ref (List (Task (Except IO.Error Unit)))) : IO Unit := do
  let kaResp := "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nok"
  let getDials ← IO.mkRef 0
  let closed1 ← IO.Promise.new (α := Unit)
  let rFirst := "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 5\r\n\r\nfirst"
  let rRecov := "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 9\r\n\r\nrecovered"
  let getDial _ := do
    if (← getDials.get) == 0 then
      pure (.ok (← spawnMockPair tasks getDials [(rFirst, true)] (some closed1)))
    else pure (.ok (← spawnMockPair tasks getDials [(rRecov, true)]))
  TransportPool.withPool { client := ClientConfig.loopback 0, maxIdle := 1 } getDial fun pool ↦ do
    match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
    | .ok r => checkEq "mock stale GET 1" r.body (.raw "text/plain" "first".toUTF8)
    | .error e => throw (IO.userError s!"mock stale GET 1 error: {e}")
    let _ ← IO.wait closed1.result?
    match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
    | .ok r => checkEq "mock stale GET 2" r.body (.raw "text/plain" "recovered".toUTF8)
    | .error e => throw (IO.userError s!"mock stale GET 2 error: {e}")
    checkEq "mock stale GET dialed 2nd pair" (← getDials.get) 2
  let postDials ← IO.mkRef 0
  let closedPost ← IO.Promise.new (α := Unit)
  let postDial _ := do
    pure (.ok (← spawnMockPair tasks postDials [(kaResp, true)] (some closedPost)))
  TransportPool.withPool { client := ClientConfig.loopback 0, maxIdle := 1 } postDial fun pool ↦ do
    match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
    | .ok r => checkEq "mock stale POST setup" r.status.toCode 200
    | .error e => throw (IO.userError s!"mock stale POST setup error: {e}")
    let _ ← IO.wait closedPost.result?
    match ← pool.send ⟨.post, [], [], [], .empty, none⟩ with
    | .error _ => pure ()
    | .ok r =>
      throw (IO.userError s!"expected POST failure without retry, got {r.status.toCode}")
    checkEq "mock stale POST did not dial 2nd pair" (← postDials.get) 1

private def allocClosedLoopbackPort : IO UInt16 :=
  withServer ServerConfig.loopbackEphemeral ⟨fun _ ↦ pure ⟨.ok, [], .empty⟩⟩ fun srv ↦
    match srv.localAddr with
    | some addr => pure addr.port
    | none => throw (IO.userError "expected bound localAddr on server")

private def verifyMockPoolKeepAliveAndStale : IO Unit := do
  let tasks ← IO.mkRef ([] : List (Task (Except IO.Error Unit)))
  try
    let kaDials ← IO.mkRef 0
    let kaResp := "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nok"
    TransportPool.withPool { client := ClientConfig.loopback 0, maxIdle := 2 }
        (fun _ ↦ do pure (.ok (← spawnMockPair tasks kaDials [(kaResp, false), (kaResp, true)])))
        fun pool ↦ do
      for seg in ["1", "2"] do
        match ← pool.send ⟨.get, [seg], [], [], .empty, none⟩ with
        | .ok r => checkEq s!"mock ka {seg}" r.status.toCode 200
        | .error e => throw (IO.userError s!"mock ka {seg} error: {e}")
      checkEq "mock ka reused 1 pair" (← kaDials.get) 1
    verifyMockStaleRetry tasks
  catch err =>
    joinMockTasks tasks false
    throw err
  joinMockTasks tasks true

private def verifyPoolMiscAndClockEviction : IO Unit := do
  withRawServer
      [ ("HTTP/1.0 200 OK\r\nContent-Length: 2\r\n\r\nv1", true)
      , ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nokEXTRA", true)
      , ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", true) ] fun miscPort miscAccepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback miscPort } fun pool ↦ do
      for seg in ["h10", "trail", "after"] do
        match ← pool.send ⟨.get, [seg], [], [], .empty, none⟩ with
        | .ok r => checkEq s!"misc {seg}" r.status.toCode 200
        | .error e => throw (IO.userError s!"misc {seg} error: {e}")
      checkEq "HTTP/1.0 and trailing bytes not reused" (← miscAccepts.get) 3
  let okResp := ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", false)
  let okClose := ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", true)
  withRawServer [okResp, okClose] fun max0Port max0Accepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback max0Port, maxIdle := 0 } fun pool ↦ do
      let _ ← pool.send ⟨.get, [], [], [], .empty, none⟩
      let _ ← pool.send ⟨.get, [], [], [], .empty, none⟩
      checkEq "maxIdle=0 opens new connection each time" (← max0Accepts.get) 2
  let closedPort ← allocClosedLoopbackPort
  let zeroConnCfg := { ClientConfig.loopback closedPort with connectTimeoutMs := some 0 }
  match ← sendHttpRequest zeroConnCfg ⟨.get, [], [], [], .empty, none⟩ with
  | .error .timedOut => pure ()
  | other => throw (IO.userError s!"expected connectTimeoutMs=0 timedOut, got {repr other}")
  let nowRef ← IO.mkRef 1000
  withRawServer [okResp, okClose] fun idlePort idleAccepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback idlePort, idleTimeoutMs := 20,
                        clockMs := nowRef.get } fun pool ↦ do
      let _ ← pool.send ⟨.get, [], [], [], .empty, none⟩
      nowRef.set 1050
      let _ ← pool.send ⟨.get, [], [], [], .empty, none⟩
      checkEq "idleTimeoutMs evicted old socket" (← idleAccepts.get) 2
  let evNowRef ← IO.mkRef 1000
  withRawServer [okResp, okResp, okClose] fun evPort evAccepts ↦ do
    HttpPool.withPool { client := ClientConfig.loopback evPort, maxIdle := 1, idleTimeoutMs := 25,
                        clockMs := evNowRef.get } fun pool ↦ do
      let _ ← pool.send ⟨.get, ["a"], [], [], .empty, none⟩
      evNowRef.set 1050
      let _ ← pool.send ⟨.get, ["b"], [], [], .empty, none⟩
      let _ ← pool.send ⟨.get, ["c"], [], [], .empty, none⟩
      checkEq "releaseSocket evicted expired socket and reused fresh" (← evAccepts.get) 2

private def verifyReusedTimeoutNoRetry : IO Unit := do
  let slowSock ← (Std.Async.TCP.Socket.Server.mk : IO Std.Async.TCP.Socket.Server)
  slowSock.bind (mkSocketAddress (.v4 (.ofParts 127 0 0 1)) 0)
  slowSock.listen 4
  let slowAddr ← slowSock.getSockName
  let slowAccepts ← IO.mkRef 0
  let slowGate ← IO.Promise.new (α := Unit)
  let slowTask ← IO.asTask do
    Std.Async.Async.block do
      slowAccepts.modify (· + 1)
      let c ← slowSock.accept
      try
        let _ ← c.recv? 1024
        c.send "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok".toUTF8
        let _ ← c.recv? 1024
        let _ ← Std.Async.Async.ofPurePromise (pure slowGate)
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
      checkEq "reused timeout did not retry (no extra accept)" (← slowAccepts.get) 1
      if elapsed ≥ 180 then
        throw (IO.userError s!"reused timeout took too long ({elapsed}ms), likely retried")
  finally
    slowGate.resolve ()
    try (slowSock.close : IO Unit) catch _ => pure ()
    let _ ← IO.wait slowTask

private def mkBarrierHandler (stats : Std.Mutex (Nat × Nat))
    (enteredRef releaseRef : IO.Ref (Option (IO.Promise Unit)))
    (barrierTargetRef : IO.Ref (Option (Nat × IO.Promise Unit × IO.Promise Unit))) :
    Handler IO (HttpWire HttpBody) :=
  ⟨fun req ↦ do
    let cur ← stats.atomically do
      let (c, peak) ← get
      let c' := c + 1
      set (c', max peak c')
      pure c'
    try
      if req.path == ["latch"] then
        if let some p ← enteredRef.get then p.resolve ()
        if let some rel ← releaseRef.get then let _ ← IO.wait rel.result?
      else if let some (target, bothEntered, rel) ← barrierTargetRef.get then
        if cur == target then bothEntered.resolve ()
        let _ ← IO.wait rel.result?
      pure ⟨.ok, [], .raw "text/plain; charset=utf-8" "ok".toUTF8⟩
    finally
      stats.atomically do
        let (c, peak) ← get
        set (c - 1, peak)⟩

private def verifyAcquireTimeouts (clientCfg : ClientConfig)
    (enteredRef releaseRef : IO.Ref (Option (IO.Promise Unit))) : IO Unit := do
  for timeoutMs in [50, 0] do
    HttpPool.withPool { client := clientCfg, maxInFlight := some 1,
                        acquireTimeoutMs := some timeoutMs } fun pool ↦ do
      let entered ← IO.Promise.new
      let release ← IO.Promise.new
      enteredRef.set (some entered)
      releaseRef.set (some release)
      let holder ← IO.asTask (pool.send ⟨.get, ["latch"], [], [], .empty, none⟩)
      try
        let _ ← IO.wait entered.result?
        match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
        | .error .timedOut => pure ()
        | other => throw (IO.userError s!"expected acquireTimeout={timeoutMs}, got {repr other}")
      catch err =>
        release.resolve ()
        let _ ← IO.wait holder
        throw err
      release.resolve ()
      match ← IO.wait holder with
      | .ok (.ok r) => checkEq "slot holder status" r.status.toCode 200
      | other => throw (IO.userError s!"slot holder failed: {repr other}")
      match ← pool.send ⟨.get, [], [], [], .empty, none⟩ with
      | .ok r => checkEq "post-timeout slot reusable" r.status.toCode 200
      | .error e => throw (IO.userError s!"post-timeout slot leaked: {e}")

private def verifyCloseWakeup (clientCfg : ClientConfig) (stats : Std.Mutex (Nat × Nat))
    (enteredRef releaseRef : IO.Ref (Option (IO.Promise Unit))) : IO Unit := do
  let closePool ← HttpPool.new { client := clientCfg, maxInFlight := some 1,
                                 acquireTimeoutMs := some 5000 }
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  enteredRef.set (some entered)
  releaseRef.set (some release)
  let holder ← IO.asTask (closePool.send ⟨.get, ["latch"], [], [], .empty, none⟩)
  let waiterRef ← IO.mkRef (none : Option (Task (Except IO.Error
    (Except TransportError (HttpResponse HttpBody)))))
  try
    let _ ← IO.wait entered.result?
    let waiter ← IO.asTask (prio := .dedicated)
      (closePool.send ⟨.get, [], [], [], .empty, none⟩)
    waiterRef.set (some waiter)
    waitUntil "waiter registered in pool" do pure ((← closePool.waiterCount) ≥ 1)
    let t0 ← IO.monoMsNow
    closePool.close
    match ← IO.wait waiter with
    | .ok (.error (.ioError _)) => pure ()
    | other => throw (IO.userError s!"expected closed wakeup error, got {repr other}")
    let elapsed := (← IO.monoMsNow) - t0
    if elapsed ≥ 1000 then throw (IO.userError s!"close wakeup took too long ({elapsed}ms)")
  catch err =>
    closePool.close
    release.resolve ()
    if let some w ← waiterRef.get then let _ ← IO.wait w
    let _ ← IO.wait holder
    throw err
  closePool.close
  release.resolve ()
  match ← IO.wait holder with
  | .ok (.ok r) => checkEq "close holder finished cleanly" r.status.toCode 200
  | other => throw (IO.userError s!"close holder failed: {repr other}")
  let (curFinal, _) ← stats.atomically get
  checkEq "all handlers exited after concurrency tests" curFinal 0

private def verifyPoolConcurrency : IO Unit := do
  let closedPort ← allocClosedLoopbackPort
  HttpPool.withPool { client := ClientConfig.loopback closedPort, maxInFlight := some 0 }
      fun zeroPool ↦ do
    match ← zeroPool.send ⟨.get, [], [], [], .empty, none⟩ with
    | .error (.ioError _) => pure ()
    | other => throw (IO.userError s!"expected maxInFlight=0 error, got {repr other}")
  let stats ← Std.Mutex.new ((0 : Nat), (0 : Nat))
  let enteredRef ← IO.mkRef (none : Option (IO.Promise Unit))
  let releaseRef ← IO.mkRef (none : Option (IO.Promise Unit))
  let barrierRef ← IO.mkRef (none : Option (Nat × IO.Promise Unit × IO.Promise Unit))
  let handler := mkBarrierHandler stats enteredRef releaseRef barrierRef
  withServer ServerConfig.loopbackEphemeral handler fun srv ↦ do
    let some localAddr := srv.localAddr
      | throw (IO.userError "expected bound localAddr on concurrency server")
    let clientCfg := ClientConfig.loopback localAddr.port
    let bothEntered ← IO.Promise.new (α := Unit)
    let barrierRel ← IO.Promise.new (α := Unit)
    barrierRef.set (some (2, bothEntered, barrierRel))
    HttpPool.withPool { client := clientCfg, maxIdle := 4, maxInFlight := some 2,
                        acquireTimeoutMs := some 3000 } fun pool ↦ do
      let tasks ← (List.range 6).mapM fun _ ↦
        IO.asTask (pool.send ⟨.get, [], [], [], .empty, none⟩)
      try
        let _ ← IO.wait bothEntered.result?
        let (cur, peak) ← stats.atomically get
        checkEq "maxInFlight=2 holds 2 active" cur 2
        checkEq "maxInFlight=2 peak capped at 2" peak 2
      catch err =>
        barrierRel.resolve ()
        for t in tasks do let _ ← IO.wait t
        throw err
      barrierRel.resolve ()
      for t in tasks do
        match ← IO.wait t with
        | .ok (.ok r) => checkEq "maxInFlight req status" r.status.toCode 200
        | .ok (.error e) => throw (IO.userError s!"maxInFlight transport error: {e}")
        | .error e => throw e
    barrierRef.set none
    let (curAfter, peakAfter) ← stats.atomically get
    checkEq "all handlers exited after barrier" curAfter 0
    checkEq "peak stayed capped at 2" peakAfter 2
    verifyAcquireTimeouts clientCfg enteredRef releaseRef
    verifyCloseWakeup clientCfg stats enteredRef releaseRef

private def verifyCodecAndTimeoutRegressions : IO Unit := do
  let smallSrvCfg := ServerConfig.loopbackEphemeral (maxBodyBytes := 1024)
  checkEq "effectiveHttpConfig maxBodySize bounded"
    smallSrvCfg.effectiveHttpConfig.maxBodySize (1024 + 4096)
  checkEq "effectiveHttpConfig maxChunkSize bounded"
    smallSrvCfg.effectiveHttpConfig.maxChunkSize 4096
  for _ in [0:50] do
    match ← Std.Async.Async.block (raceAsyncTimeout (some 100) (pure (.ok (42 : Nat)))) with
    | .ok n => checkEq "raceAsyncTimeout stress value" n 42
    | .error e => throw (IO.userError s!"spurious raceAsyncTimeout error: {e}")
  let connectHead : Std.Http.Request.Head :=
    { method := .connect, version := .v11
      uri := .originForm { segments := #[], absolute := true } none, headers := .empty }
  checkEq "validateRequestTarget rejects CONNECT" (validateRequestTarget connectHead).isOk false
  let authHead : Std.Http.Request.Head :=
    { method := .get, version := .v11
      uri := .authorityForm
        { host := .ipv4 (Std.Net.IPv4Addr.ofParts 127 0 0 1), port := .value 443 }
      headers := .empty }
  checkEq "validateRequestTarget rejects authorityForm" (validateRequestTarget authHead).isOk false
  checkEq "toStdRequestHead rejects [\"\"] path"
    (toStdRequestHead "127.0.0.1:80" ⟨.get, [""], [], [], .empty, none⟩).isOk false
  match ← Std.Async.Async.block (tryToStdResponse ⟨.ok, [("bad\r\nhdr", "x")], .empty⟩) with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "expected tryToStdResponse error on invalid header")
  match ← Std.Async.Async.block (resolveTarget (ClientConfig.forHost "localhost" 8080)) with
  | .ok addrs => if addrs.isEmpty then throw (IO.userError "expected localhost DNS addresses")
  | .error e => throw (IO.userError s!"DNS resolve localhost failed: {e}")

private def verifyHostRetryAndApp : IO Unit := do
  let app :=
    (HttpApp.ofApi testApi testHandlers)
      |>.withStaticJsonRoute ["meta", "spec"] (Lean.Json.mkObj [("ok", true)])
      |>.withSecurityHeaders {}
  let tc ← HttpClient.ofApp app
  match ← tc.send ⟨.get, ["meta", "spec"], [], [], .empty, none⟩ with
  | .ok r =>
    checkEq "HttpClient.ofApp static route 200" r.status.toCode 200
    checkEq "HttpClient.ofApp security header"
      (lookupHeader r.headers "x-content-type-options") (some "nosniff")
  | .error e => throw (IO.userError s!"HttpClient.ofApp static route error: {e}")
  match ← (tc.forApi testApi).left with
  | .ok body => checkEq "HttpClient.ofApp typed forApi" body.text "alive"
  | .error e => throw (IO.userError s!"HttpClient.ofApp typed error: {repr e}")
  checkEq "parseHostAddr localhost" (ClientConfig.parseHostAddr "localhost").isOk true
  checkEq "parseHostAddr IPv4" (ClientConfig.parseHostAddr "127.0.0.1").isOk true
  checkEq "parseHostAddr IPv6" (ClientConfig.parseHostAddr "::1").isOk true
  checkEq "parseHostAddr bracketed IPv6" (ClientConfig.parseHostAddr "[::1]").isOk true
  checkEq "parseHostAddr rejects bracketed IPv4"
    (ClientConfig.parseHostAddr "[127.0.0.1]").isOk false
  checkEq "parseHostAddr bad" (ClientConfig.parseHostAddr "not-an-ip").isOk false
  checkEq "parseRetryAfterSeconds? valid" (parseRetryAfterSeconds? " 12 ") (some 12)
  checkEq "parseRetryAfterSeconds? non-digit" (parseRetryAfterSeconds? "12s") none
  checkEq "parseRetryAfterSeconds? empty" (parseRetryAfterSeconds? "") none
  checkEq "parseRetryAfterSeconds? underscore" (parseRetryAfterSeconds? "1_0") none
  checkEq "parseRetryAfterSeconds? http-date"
    (parseRetryAfterSeconds? "Wed, 21 Oct 2015 07:28:00 GMT") none

private def verifyStub429AndOpenApi : IO Unit := do
  let stub429 (hdrs : List (String × String)) : HttpClient :=
    HttpClient.ofHandler ⟨fun _ ↦ pure ⟨.tooManyRequests, hdrs, .empty⟩⟩
  let h429Date := (stub429 [("retry-after", "Wed, 21 Oct 2015 07:28:00 GMT")]).toTypedWireHandler
    (AuthErr := PEmpty)
  let req0 : HttpRequest HttpBody := ⟨.get, [], [], [], .empty, none⟩
  match ← (h429Date req0).run with
  | .error (.rateLimited (some v)) =>
    checkEq "toTypedWireHandler keeps HTTP-date" v "Wed, 21 Oct 2015 07:28:00 GMT"
  | other => throw (IO.userError s!"expected rateLimited HTTP-date, got {repr other}")
  let h429None := (stub429 []).toTypedWireHandler (AuthErr := PEmpty)
  match ← (h429None req0).run with
  | .error (.rateLimited none) => pure ()
  | other => throw (IO.userError s!"expected rateLimited none, got {repr other}")
  let hErr := ({ send := fun _ ↦ pure (.error (.ioError "down")) } : HttpClient).toTypedWireHandler
    (AuthErr := PEmpty)
  match ← (hErr req0).run with
  | .error (.transport (.ioError msg)) => checkEq "toTypedWireHandler transport" msg "down"
  | other => throw (IO.userError s!"expected transport error, got {repr other}")
  let pingApi : ApiSpec PUnit PUnit := .ep ("ping" :> Get PlainText)
  let pingVerified : VerifiedApi PUnit PUnit := { api := pingApi }
  let pingApp := (HttpApp.ofApi pingApi (return ⟨"pong"⟩)).withMaxBodySize 16
  match ← (← pingVerified.testClient pingApp) with
  | .ok body => checkEq "VerifiedApi.testClient pong" body.text "pong"
  | .error e => throw (IO.userError s!"VerifiedApi.testClient error: {repr e}")
  let openApiSvc : VerifiedServiceSpec PUnit := { init := PUnit.unit, publicApi := pingApi }
  let openApiApp := (HttpApp.ofApi testApi testHandlers)
    |>.withOpenApi "test" "1.0" pingApi ["openapi.json"]
    |>.withOpenApi "svc" "1.0" openApiSvc ["svc-openapi.json"]
  let otc ← HttpClient.ofApp openApiApp
  for (path, keys) in [(["openapi.json"], ["openapi", "paths"]),
      (["svc-openapi.json"], ["openapi", "info", "paths"])] do
    match ← otc.send ⟨.get, path, [], [], .empty, none⟩ with
    | .ok r =>
      checkEq s!"OpenAPI {path} 200" r.status.toCode 200
      match r.body with
      | .json j =>
        checkEq s!"OpenAPI {path} version" (j.getObjValAs? String "openapi") (.ok "3.1.0")
        for k in keys do checkEq s!"OpenAPI {path} has {k}" (j.getObjVal? k).isOk true
      | other => throw (IO.userError s!"expected JSON for {path}, got {repr other}")
    | .error e => throw (IO.userError s!"OpenAPI {path} error: {e}")

private def verifyCodecTimeoutAndAppRegressions : IO Unit := do
  verifyCodecAndTimeoutRegressions
  verifyHostRetryAndApp
  verifyStub429AndOpenApi

private def verifyTypedClientRoutes (clientCfg : ClientConfig) : IO Unit := do
  let client := (HttpClient.ofConfig clientCfg).forApi testApi
  match ← client.left with
  | .ok body => checkEq "GET /" body.text "alive"
  | .error e => throw (IO.userError s!"[GET /] unexpected error: {repr e}")
  match ← client.right.left 1 (some "hello world") true (some "trace-7") with
  | .ok ⟨hdrVal, body⟩ =>
    checkEq "GET /notes/1 header" hdrVal "trace-7"
    checkEq "GET /notes/1 body" body (.ok ⟨1, "note-hello world:full"⟩)
  | .error e => throw (IO.userError s!"[GET /notes/1] unexpected error: {repr e}")
  match ← client.right.left 99 none false none with
  | .ok ⟨hdrVal, body⟩ =>
    checkEq "GET /notes/99 header" hdrVal "missing"
    checkEq "GET /notes/99 body" body (.error .notFound)
  | .error e => throw (IO.userError s!"[GET /notes/99] unexpected error: {repr e}")
  match ← client.right.right.left ⟨5, "created!"⟩ with
  | .ok n => checkEq "POST /notes" n ⟨105, "created!"⟩
  | .error e => throw (IO.userError s!"[POST /notes] unexpected error: {repr e}")
  match ← client.right.right.right.left (ByteArray.mk #[1, 2, 3, 4, 5]) with
  | .ok t => checkEq "POST /raw" t.text "bytes:5"
  | .error e => throw (IO.userError s!"[POST /raw] unexpected error: {repr e}")
  match ← client.right.right.right.left ByteArray.empty with
  | .ok t => checkEq "POST /raw empty" t.text "bytes:0"
  | .error e => throw (IO.userError s!"[POST /raw empty] unexpected error: {repr e}")
  match ← client.right.right.right.right.left "hello world/v1" with
  | .ok t => checkEq "GET /echo percent-encoded" t.text "hello world/v1"
  | .error e => throw (IO.userError s!"[GET /echo] unexpected error: {repr e}")
  match ← client.right.right.right.right.left "empty" with
  | .ok t => checkEq "GET /echo empty PlainText" t.text ""
  | .error e => throw (IO.userError s!"[GET /echo empty] unexpected error: {repr e}")
  match ← client.right.right.right.right.right 1 with
  | .ok () => pure ()
  | .error e => throw (IO.userError s!"[DELETE /notes/1] unexpected error: {repr e}")

private def verifyRawWireCases (clientCfg : ClientConfig)
    (handlerErrors : IO.Ref Nat) : IO Unit := do
  match ← sendHttpRequest clientCfg ⟨.get, ["nope"], [], [], .empty, none⟩ with
  | .ok r => checkEq "404 status" r.status.toCode 404
  | .error e => throw (IO.userError s!"404 transport error: {e}")
  match ← sendHttpRequest clientCfg ⟨.delete, ["notes"], [], [], .empty, none⟩ with
  | .ok r =>
    checkEq "405 status" r.status.toCode 405
    checkEq "405 Allow header" (lookupHeader r.headers "allow") (some "POST")
  | .error e => throw (IO.userError s!"405 transport error: {e}")
  match ← sendHttpRequest clientCfg
      ⟨.post, ["notes"], [], [], .raw "application/json" "{not valid json".toUTF8, none⟩ with
  | .ok r => checkEq "400 malformed JSON" r.status.toCode 400
  | .error e => throw (IO.userError s!"400 transport error: {e}")
  match ← sendHttpRequest clientCfg
      ⟨.post, ["notes"], [], [("content-type", "application/json; charset=utf-8"),
        ("content-length", "999999")],
       .raw "application/json; charset=utf-8"
         (WireCodec.encodeJson (Note.mk 7 "ok")).compress.toUTF8, none⟩ with
  | .ok r => checkEq "JSON charset + stripped Content-Length" r.status.toCode 201
  | .error e => throw (IO.userError s!"charset request error: {e}")
  let exact256 := ByteArray.mk (Array.replicate 256 0x41)
  match ← sendHttpRequest clientCfg
      ⟨.post, ["raw"], [], [], .raw "application/octet-stream" exact256, none⟩ with
  | .ok r => checkEq "256-byte exact limit accepted" r.status.toCode 200
  | .error e => throw (IO.userError s!"256-byte error: {e}")
  let over257 := ByteArray.mk (Array.replicate 257 0x41)
  match ← sendHttpRequest clientCfg
      ⟨.post, ["raw"], [], [], .raw "application/octet-stream" over257, none⟩ with
  | .ok r =>
    checkEq "413 oversized body status" r.status.toCode 413
    match r.body with
    | .json _ => pure ()
    | other => throw (IO.userError s!"expected JSON 413 body, got {repr other}")
  | .error e => throw (IO.userError s!"413 transport error: {e}")
  match ← sendHttpRequest clientCfg ⟨.get, ["boom"], [], [], .empty, none⟩ with
  | .ok r =>
    checkEq "500 handler crash status" r.status.toCode 500
    match r.body with
    | .json _ => pure ()
    | other => throw (IO.userError s!"expected JSON 500 body, got {repr other}")
  | .error e => throw (IO.userError s!"500 transport error: {e}")
  checkEq "onHandlerError called once" (← handlerErrors.get) 1

private def verifyTransportLimitsAndPool (localPort : UInt16) (clientCfg : ClientConfig)
    (remoteSeen : IO.Ref (Option String)) (slowGate1 slowGate2 : IO.Promise Unit) : IO Unit := do
  let tinyClientCfg := ClientConfig.loopback localPort (maxResponseBytes := 2)
  match ← sendHttpRequest tinyClientCfg ⟨.get, [], [], [], .empty, none⟩ with
  | .error (.responseTooLarge 2) => pure ()
  | other => throw (IO.userError s!"expected responseTooLarge 2, got {repr other}")
  match ← sendHttpRequest clientCfg
      ⟨.get, [], [], [("host", "a"), ("host", "b")], .empty, none⟩ with
  | .error (.invalidRequest _) => pure ()
  | other => throw (IO.userError s!"expected invalidRequest for duplicate Host, got {repr other}")
  if (← remoteSeen.get).isNone then
    throw (IO.userError "expected RemoteAddr to be populated by Std.Http.Server")
  HttpClient.withLoopbackPool localPort fun poolHttp ↦ do
    let poolCli := poolHttp.forApi testApi
    for _ in [0:5] do
      match ← poolCli.left with
      | .ok body => checkEq "pool keep-alive body" body.text "alive"
      | .error e => throw (IO.userError s!"expected alive from pool, got {repr e}")
    match ← poolHttp.send ⟨.get, ["close-me"], [], [], .empty, none⟩ with
    | .ok r => checkEq "pool Connection: close status" r.status.toCode 200
    | .error e => throw (IO.userError s!"pool close-me error: {e}")
    match ← poolHttp.send ⟨.get, [], [], [], .empty, none⟩ with
    | .ok r => checkEq "pool post-close status" r.status.toCode 200
    | .error e => throw (IO.userError s!"pool post-close error: {e}")
  for (label, path, gate, cfg) in
      [ ("readTimeoutMs", "slow1", slowGate1,
          { clientCfg with readTimeoutMs := some 50, requestTimeoutMs := some 500 })
      , ("requestTimeoutMs", "slow2", slowGate2,
          { clientCfg with readTimeoutMs := none, requestTimeoutMs := some 50 }) ]
      do
    try
      match ← sendHttpRequest cfg ⟨.get, [path], [], [], .empty, none⟩ with
      | .error .timedOut => pure ()
      | other => throw (IO.userError s!"expected {label} timedOut, got {repr other}")
    finally gate.resolve ()

private def mkLoopbackHandler (baseHandler : Handler IO (HttpWire HttpBody))
    (remoteSeen : IO.Ref (Option String)) (slowGate1 slowGate2 : IO.Promise Unit) :
    Handler IO (HttpWire HttpBody) :=
  ⟨fun req ↦ do
    if req.remoteAddr.isSome then remoteSeen.set req.remoteAddr
    match req.path with
    | ["boom"] => throw (IO.userError "simulated handler crash")
    | ["close-me"] =>
      return ⟨.ok, [("connection", "close")], .raw "text/plain; charset=utf-8" "bye".toUTF8⟩
    | ["slow1"] =>
      let _ ← IO.wait slowGate1.result?
      return ⟨.ok, [], .raw "text/plain; charset=utf-8" "late".toUTF8⟩
    | ["slow2"] =>
      let _ ← IO.wait slowGate2.result?
      return ⟨.ok, [], .raw "text/plain; charset=utf-8" "late".toUTF8⟩
    | _ => baseHandler req⟩

private def verifyLoopbackIntegration : IO Unit := do
  let secs ← systemSecondsClock
  let millis ← systemMillisClock
  let mono1 ← monotonicMillisClock
  let mono2 ← monotonicMillisClock
  if secs == 0 || millis == 0 then
    throw (IO.userError s!"expected positive wall clock, got secs={secs}, millis={millis}")
  if mono2 < mono1 then throw (IO.userError s!"non-monotonic clock: {mono1} then {mono2}")
  let remoteSeen ← IO.mkRef (none : Option String)
  let handlerErrors ← IO.mkRef (0 : Nat)
  let slowGate1 ← IO.Promise.new (α := Unit)
  let slowGate2 ← IO.Promise.new (α := Unit)
  let baseHandler := (routerMiddleware testApi).wrap testHandlers.toPFunctorHandler
  let instrumented := mkLoopbackHandler baseHandler remoteSeen slowGate1 slowGate2
  let cfg : ServerConfig :=
    { ServerConfig.loopbackEphemeral (maxBodyBytes := 256) with
      onHandlerError := fun _ ↦ do
        handlerErrors.modify (· + 1)
        throw (IO.userError "callback failure should be swallowed") }
  try
    withServer cfg instrumented fun srv ↦ do
      let some localAddr := srv.localAddr
        | throw (IO.userError "expected bound localAddr on server")
      let clientCfg := ClientConfig.loopback localAddr.port
      verifyTypedClientRoutes clientCfg
      verifyRawWireCases clientCfg handlerErrors
      verifyTransportLimitsAndPool localAddr.port clientCfg remoteSeen slowGate1 slowGate2
  finally
    slowGate1.resolve ()
    slowGate2.resolve ()
  let propagated ←
    try
      withServer ServerConfig.loopbackEphemeral baseHandler fun _ ↦
        throw (IO.userError "expected-action-error")
      pure false
    catch _ => pure true
  checkEq "withServer propagates exception" propagated true
  let closedPort ← allocClosedLoopbackPort
  match ← sendHttpRequest (ClientConfig.loopback closedPort) ⟨.get, [], [], [], .empty, none⟩ with
  | .error (.connectFailed _) => pure ()
  | other => throw (IO.userError s!"expected connectFailed, got {repr other}")

structure Todo where
  id : Nat
  title : NonEmptyString
  deriving DecidableEq, Repr, Wire

inductive TodoErr where
  | notFound
  deriving DecidableEq, Repr, Wire, ErrorStatus

routes TodoApi where
  health : GET "health" => PlainText | noRateLimit
  list   : GET "todos" => Array Todo
  create : POST "todos" [Body NonEmptyString] => Created Todo | rateCost 3
  get    : GET "todos" / :id : Nat => Except TodoErr Todo | refine fun id t ↦ t.id = id
  delete : DELETE "todos" / :id : Nat => Except TodoErr NoContent

private def mkTodoApp (items : IO.Ref (Array Todo)) : HttpApp :=
  HttpApp.ofRoutes TodoApi
    { health := pure "ok"
      list := items.get
      create := fun title ↦ do
        let rows ← items.get
        let t : Todo := ⟨rows.size + 1, title⟩
        items.set (rows.push t); pure t
      get := fun id ↦ do
        match (← items.get).find? (·.id == id) with
        | some t =>
          if h : t.id = id then pure (.ok ⟨t, h⟩) else throw (IO.userError "bad id")
        | none => pure (.error .notFound)
      delete := fun id ↦ do
        let rows ← items.get
        let next := rows.filter (·.id != id)
        if next.size == rows.size then pure (.error .notFound)
        else items.set next; pure (.ok ()) }
    |>.withMaxBodySize 128
    |>.withOpenApi "Todo" "1.0" TodoApi.api ["openapi.json"]
    |>.withSecurityHeaders

private def verifyTodoArchetype : IO Unit := do
  let matcher := TodoApi.api.metaRateMatcher [] (.units 1)
  let mkReq (m : Std.Http.Method) (p : List String) : HttpRequest HttpBody :=
    ⟨m, p, [], [], .empty, none⟩
  checkEq "TodoApi health rateCost" (matcher.lookup (mkReq .get ["health"])) (some .exempt)
  checkEq "TodoApi create rateCost" (matcher.lookup (mkReq .post ["todos"])) (some (.units 3))
  checkEq "TodoApi delete rateCost"
    (matcher.lookup (mkReq .delete ["todos", "1"])) (some (.units 1))
  let items ← IO.mkRef (#[] : Array Todo)
  let app := mkTodoApp items
  let tc ← HttpClient.ofApp app
  match ← tc.send (mkReq .get ["openapi.json"]) with
  | .ok r =>
    checkEq "Todo OpenAPI 200" r.status.toCode 200
    match r.body with
    | .json j => checkEq "Todo OpenAPI 3.1.0" (j.getObjValAs? String "openapi") (.ok "3.1.0")
    | other => throw (IO.userError s!"expected JSON OpenAPI doc, got {repr other}")
  | .error e => throw (IO.userError s!"Todo OpenAPI error: {e}")
  let over := ByteArray.mk (Array.replicate 200 0x61)
  match ← tc.send ⟨.post, ["todos"], [], [], .raw "application/json" over, none⟩ with
  | .ok r => checkEq "Todo maxBodySize 413" r.status.toCode 413
  | .error e => throw (IO.userError s!"Todo 413 error: {e}")
  let cli ← TodoApi.testClient app
  match ← cli.health with
  | .ok h => checkEq "Todo health" h.text "ok" | .error e => throw (IO.userError (reprStr e))
  let some title := NonEmptyString.ofString? "buy milk"
    | throw (IO.userError "non-empty literal failed")
  match ← cli.create title with
  | .ok t => checkEq "Todo create" t.title.val "buy milk"
  | .error e => throw (IO.userError (reprStr e))
  match ← cli.list with
  | .ok ts => checkEq "Todo list size" ts.size 1 | .error e => throw (IO.userError (reprStr e))
  match ← cli.get 1 with
  | .ok (.ok ⟨t, _⟩) => checkEq "Todo get refined" t.title.val "buy milk"
  | .ok (.error e) => throw (IO.userError s!"Todo get domain error: {repr e}")
  | .error e => throw (IO.userError s!"Todo get client error: {repr e}")
  match ← cli.delete 1 with
  | .ok (.ok ()) => checkEq "Todo deleted" (← items.get) #[]
  | other => throw (IO.userError s!"Todo delete error: {repr other}")

private def loopbackSpec : Spec :=
  describe "Loopback HTTP/1.1 and Pool" do
    ioCase "exercises typed routes, raw wire errors, timeouts, and shutdown"
      verifyLoopbackIntegration
    ioCase "reuses TCP keep-alive connections across 204/HEAD/CL:0/close" verifyPoolKeepAlive
    ioCase "handles Mock keep-alive reuse and stale GET/POST retry" verifyMockPoolKeepAliveAndStale
    ioCase "handles HTTP/1.0, trailing bytes, maxIdle=0, and clock-injected eviction"
      verifyPoolMiscAndClockEviction
    ioCase "does not retry timed-out reused socket" verifyReusedTimeoutNoRetry
    ioCase "enforces maxInFlight barrier, acquire timeouts, and close wakeups"
      verifyPoolConcurrency
    ioCase "covers codec validation, DNS resolution, raceAsyncTimeout, and HttpClient.ofApp"
      verifyCodecTimeoutAndAppRegressions
    ioCase "runs stateless TodoRoutes archetype with refine, rate meta, OpenAPI, and client"
      verifyTodoArchetype

end PolyFunServer.HttpTest

/-- Test executable entrypoint. -/
def main (args : List String) : IO UInt32 :=
  LSpec.lspecMain (do
    LSpec.describe "PolyFunServer.Http" do
      PolyFunServer.HttpTest.loopbackSpec
      PolyFunServer.HttpTest.middlewareSpec
      PolyFunServer.HttpTest.Stream.spec
      PolyFunServer.HttpTest.Property.spec) args
