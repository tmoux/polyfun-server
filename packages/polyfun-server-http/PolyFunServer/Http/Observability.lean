module

public import Std.Sync.Mutex
public import PolyFunServer.Http.Middleware

/-!
# Runtime observability, concurrency limiting, and request timeouts

`IO` handler combinators over `PFunctor.Handler IO (HttpWire HttpBody)`:

* `RequestLogEvent` / `jsonLogSink` / `withRequestLogging`: structured request logging with
  request-ID propagation (`X-Request-Id`), monotonic latency measurement, exception logging,
  and header validation.
* `MetricsSnapshot` / `ServerMetrics` / `withMetrics`: `Std.Mutex`-protected request,
  in-flight, status-class, and latency counters.
* `withServerConcurrencyCap`: bounded admission control returning `503 Service Unavailable`
  with `Retry-After` immediately when saturated (`maxConcurrent = 0` rejects all traffic).
* `withBoundedRequestTimeout`: combines admission limiting and wall-clock request deadlines
  using `IO.Promise` + a dedicated sleep thread (zero `Async.block` worker-pool deadlock) and
  holds the concurrency slot until the handler task actually terminates so timed-out threads
  cannot bypass `maxConcurrent`.
* `withRequestTimeout`: convenience timeout wrapper built directly on `IO.Promise` + `IO.sleep`
  (checking `timeoutMs = 0` before spawning any task).
-/

public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Api Lean

/-! ## Structured request logging and request-ID propagation -/

/-- Validate an incoming `X-Request-Id` header value: non-empty, ≤ 128 UTF-8 bytes, and
containing only printable non-whitespace ASCII characters. -/
def isValidRequestId (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ 128 && s.toList.all fun c ↦
    let n := c.toNat
    0x21 ≤ n && n ≤ 0x7E

/-- Structured event emitted after a request completes (or throws). -/
structure RequestLogEvent where
  /-- Propagated or generated request identifier. -/
  requestId : String
  /-- HTTP method. -/
  method : Std.Http.Method
  /-- Decoded path segments joined with `"/"`. -/
  path : String
  /-- HTTP response status code (`500` when the handler throws an exception). -/
  status : UInt16
  /-- Elapsed handler duration in milliseconds. -/
  durationMs : Nat
  /-- Best-effort peer/client IP string. -/
  clientIp : Option String
  deriving Repr

/-- Serialize a `RequestLogEvent` as a compact single-line JSON log record. -/
def RequestLogEvent.toJson (ev : RequestLogEvent) : Json :=
  Json.mkObj
    [ ("requestId", Json.str ev.requestId)
    , ("method", Json.str (toString ev.method))
    , ("path", Json.str ev.path)
    , ("status", Json.num ev.status.toNat)
    , ("durationMs", Json.num ev.durationMs)
    , ("clientIp", match ev.clientIp with | some ip => Json.str ip | none => Json.null) ]

/-- Default structured JSON log sink writing one JSON line per event to stdout. -/
def jsonLogSink (ev : RequestLogEvent) : IO Unit :=
  IO.println ev.toJson.compress

/-- Wrap an `IO` HTTP handler with request-ID propagation (`X-Request-Id`), monotonic latency
measurement, and structured logging via `sink` (including when the handler throws, logging
status `500` before rethrowing). Replaces any handler-supplied `X-Request-Id` so the logged ID
matches the response header. Sink failures are swallowed so observability never breaks serving. -/
def withRequestLogging (handler : Handler IO (HttpWire HttpBody))
    (sink : RequestLogEvent → IO Unit := jsonLogSink) :
    IO (Handler IO (HttpWire HttpBody)) := do
  let nextIdRef ← IO.mkRef (0 : Nat)
  pure ⟨fun req ↦ do
    let reqId ←
      match lookupHeaderAll req.headers "x-request-id" with
      | [incoming] =>
        if isValidRequestId incoming then pure incoming
        else do
          let n ← nextIdRef.modifyGet fun c ↦ (c + 1, c + 1)
          pure s!"req-{n}"
      | _ =>
        let n ← nextIdRef.modifyGet fun c ↦ (c + 1, c + 1)
        pure s!"req-{n}"
    let t0 ← IO.monoMsNow
    try
      let resp ← handler req
      let t1 ← IO.monoMsNow
      let ev : RequestLogEvent :=
        { requestId := reqId
          method := req.method
          path := "/" ++ String.intercalate "/" req.path
          status := resp.status.toCode
          durationMs := t1 - t0
          clientIp := req.remoteAddr.bind stripAddressPort }
      try sink ev catch _ => pure ()
      let hdrs := ("x-request-id", reqId) :: stripHeader resp.headers "x-request-id"
      pure { resp with headers := hdrs }
    catch err =>
      let t1 ← IO.monoMsNow
      let ev : RequestLogEvent :=
        { requestId := reqId
          method := req.method
          path := "/" ++ String.intercalate "/" req.path
          status := 500
          durationMs := t1 - t0
          clientIp := req.remoteAddr.bind stripAddressPort }
      try sink ev catch _ => pure ()
      throw err⟩

/-! ## Request metrics -/

/-- Immutable snapshot of server metrics counters. -/
structure MetricsSnapshot where
  /-- Total completed requests. -/
  totalRequests : Nat := 0
  /-- Currently executing requests. -/
  inFlight : Nat := 0
  /-- Responses with status `200..299`. -/
  status2xx : Nat := 0
  /-- Responses with status `300..399`. -/
  status3xx : Nat := 0
  /-- Responses with status `400..499`. -/
  status4xx : Nat := 0
  /-- Responses with status `500..599`. -/
  status5xx : Nat := 0
  /-- Sum of completed request latencies in milliseconds. -/
  totalLatencyMs : Nat := 0
  /-- Maximum observed request latency in milliseconds. -/
  maxLatencyMs : Nat := 0
  deriving DecidableEq, Repr

/-- Thread-safe server metrics collector backed by `Std.Mutex`. -/
structure ServerMetrics where
  /-- Internal mutex-guarded counter state. -/
  state : Std.Mutex MetricsSnapshot

namespace ServerMetrics

/-- Allocate a fresh zero-initialized `ServerMetrics` instance. -/
def new : IO ServerMetrics := do
  pure ⟨← Std.Mutex.new {}⟩

/-- Read a consistent point-in-time snapshot of all metrics counters. -/
def snapshot (m : ServerMetrics) : IO MetricsSnapshot :=
  m.state.atomically get

/-- Record the start of a request (`inFlight + 1`). -/
def onStart (m : ServerMetrics) : IO Unit :=
  m.state.atomically (modify fun s ↦ { s with inFlight := s.inFlight + 1 })

/-- Record completion of a request (`inFlight - 1`, status bucket, and latency). -/
def onFinish (m : ServerMetrics) (status : UInt16) (latencyMs : Nat) : IO Unit :=
  m.state.atomically <| modify fun s ↦
    let code := status.toNat
    { totalRequests := s.totalRequests + 1
      inFlight := s.inFlight - 1
      status2xx := s.status2xx + (if 200 ≤ code && code < 300 then 1 else 0)
      status3xx := s.status3xx + (if 300 ≤ code && code < 400 then 1 else 0)
      status4xx := s.status4xx + (if 400 ≤ code && code < 500 then 1 else 0)
      status5xx := s.status5xx + (if 500 ≤ code && code < 600 then 1 else 0)
      totalLatencyMs := s.totalLatencyMs + latencyMs
      maxLatencyMs := max s.maxLatencyMs latencyMs }

/-- Record an aborted/throwing request (`inFlight - 1`, `status5xx + 1`). -/
def onError (m : ServerMetrics) (latencyMs : Nat) : IO Unit :=
  m.onFinish 500 latencyMs

end ServerMetrics

/-- Instrument an `IO` HTTP handler to update `metrics` on every request, including exceptions. -/
@[expose, simps]
def withMetrics (metrics : ServerMetrics) (handler : Handler IO (HttpWire HttpBody)) :
    Handler IO (HttpWire HttpBody) :=
  ⟨fun req ↦ do
    let t0 ← IO.monoMsNow
    metrics.onStart
    try
      let resp ← handler req
      let t1 ← IO.monoMsNow
      metrics.onFinish resp.status.toCode (t1 - t0)
      pure resp
    catch err =>
      let t1 ← IO.monoMsNow
      metrics.onError (t1 - t0)
      throw err⟩

/-! ## Server-side concurrency cap and request timeout -/

/-- Build a `503 Service Unavailable` response with `Retry-After`. -/
def serviceUnavailableResponse (retryAfterSecs : Nat := 1) : HttpResponse HttpBody :=
  let base : HttpError :=
    { status := .serviceUnavailable
      code := "service_unavailable"
      message := "server at maximum concurrency" }
  { base.toHttpResponse with
    headers := ("retry-after", toString retryAfterSecs) :: base.toHttpResponse.headers }

/-- Build a `504 Gateway Timeout` response. -/
def gatewayTimeoutResponse (timeoutMs : Nat) : HttpResponse HttpBody :=
  let err : HttpError :=
    { status := .gatewayTimeout
      code := "gateway_timeout"
      message := s!"request exceeded timeout of {timeoutMs}ms" }
  err.toHttpResponse

/-- Enforce a hard cap on concurrently executing requests using a `Std.Mutex` counter.
Requests arriving when `inFlight ≥ maxConcurrent` (including all requests when
`maxConcurrent = 0`) are rejected immediately with `503 Service Unavailable` and `Retry-After`. -/
def withServerConcurrencyCap (maxConcurrent : Nat) (retryAfterSecs : Nat := 1)
    (handler : Handler IO (HttpWire HttpBody)) :
    IO (Handler IO (HttpWire HttpBody)) := do
  let inFlightRef ← Std.Mutex.new (0 : Nat)
  pure ⟨fun req ↦ do
    let acquired ← inFlightRef.atomically do
      let cur ← get
      if cur ≥ maxConcurrent then
        pure false
      else
        set (cur + 1)
        pure true
    if !acquired then
      pure (serviceUnavailableResponse retryAfterSecs)
    else
      try
        handler req
      finally
        inFlightRef.atomically (modify fun c ↦ c - 1)⟩

/-- Run an `IO` HTTP handler with both a hard concurrency cap and a wall-clock deadline
(`timeoutMs`). Checks `timeoutMs = 0` before acquiring or spawning any task, avoids `Async.block`
deadlocks on the default worker pool by racing via `IO.Promise` + a dedicated sleep thread, and
holds the concurrency slot inside the handler task's `finally` block so timed-out threads never
bypass `maxConcurrent`. -/
def withBoundedRequestTimeout (maxConcurrent : Nat) (timeoutMs : Nat)
    (retryAfterSecs : Nat := 1) (handler : Handler IO (HttpWire HttpBody)) :
    IO (Handler IO (HttpWire HttpBody)) := do
  let inFlightRef ← Std.Mutex.new (0 : Nat)
  pure ⟨fun req ↦ do
    if timeoutMs == 0 then
      return gatewayTimeoutResponse 0
    let acquired ← inFlightRef.atomically do
      let cur ← get
      if cur ≥ maxConcurrent then
        pure false
      else
        set (cur + 1)
        pure true
    if !acquired then
      return serviceUnavailableResponse retryAfterSecs
    let done ← IO.Promise.new (α := Option (Except IO.Error (HttpResponse HttpBody)))
    let cancelledRef ← IO.mkRef false
    let _ ← IO.asTask (prio := .dedicated) do
      try
        let outcome ←
          try
            pure (Except.ok (← handler req))
          catch err =>
            pure (Except.error err)
        done.resolve (some outcome)
      finally
        inFlightRef.atomically (modify fun c ↦ c - 1)
    let _ ← IO.asTask (prio := .dedicated) do
      IO.sleep timeoutMs.toUInt32
      if !(← cancelledRef.get) then
        done.resolve none
    let res ← IO.wait done.result?
    cancelledRef.set true
    match res with
    | some (some (.ok resp)) => pure resp
    | some (some (.error ioErr)) => throw ioErr
    | _ => pure (gatewayTimeoutResponse timeoutMs)⟩

/-- Run an `IO` HTTP handler with a wall-clock deadline (`timeoutMs`). Returns
`504 Gateway Timeout` immediately when `timeoutMs = 0` (without spawning the handler). Avoids
`Async.block` deadlocks by racing via `IO.Promise` + a dedicated sleep thread. For hard bounds
on orphaned timed-out handler threads, prefer `withBoundedRequestTimeout`. -/
@[expose, simps]
def withRequestTimeout (timeoutMs : Nat) (handler : Handler IO (HttpWire HttpBody)) :
    Handler IO (HttpWire HttpBody) :=
  ⟨fun req ↦ do
    if timeoutMs == 0 then
      return gatewayTimeoutResponse 0
    let done ← IO.Promise.new (α := Option (Except IO.Error (HttpResponse HttpBody)))
    let _ ← IO.asTask (prio := .dedicated) do
      let outcome ←
        try
          pure (Except.ok (← handler req))
        catch err =>
          pure (Except.error err)
      done.resolve (some outcome)
    let _ ← IO.asTask (prio := .dedicated) do
      IO.sleep timeoutMs.toUInt32
      done.resolve none
    match ← IO.wait done.result? with
    | some (some (.ok resp)) => pure resp
    | some (some (.error ioErr)) => throw ioErr
    | _ => pure (gatewayTimeoutResponse timeoutMs)⟩

end PolyFunServer.Http
