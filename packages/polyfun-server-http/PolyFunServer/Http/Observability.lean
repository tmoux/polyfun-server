module

public import PolyFun.PFunctor.Handler.Instrumentation.Free
public import Std.Async.Timer
public import Std.Sync.Mutex
public import PolyFunServer.Http.Middleware

/-!
# Runtime observability, concurrency limiting, and request timeouts

Provides both pure polynomial-functor observability middleware (with formal non-interference
theorems and `withTraceAppend` tracing) and concrete `IO` runtime wrappers backed by
cancellable libuv timers (`Std.Internal.UV.Timer`):

* Pure effect interfaces: `IdGenE`, `MonoClockE`, `LogE`, `MetricsE`, `AdmissionE`, with
  `requestLoggingMiddleware`, `metricsMiddleware`, `concurrencyCapMiddleware`,
  `withRequestLogTrace`, and `observability_noninterference`.
* Concrete `IO` wrappers: `withRequestLogging`, `withMetrics`, `withServerConcurrencyCap`,
  `withBoundedRequestTimeout`, and `withRequestTimeout` (full `UInt64` millisecond range, zero
  dedicated sleep threads, leak-free `inFlightRef` ownership).
-/

@[expose] public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Core PolyFunServer.Api Lean

/-! ## Structured request logging and metrics data -/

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

/-- Record completion of one request in a `MetricsSnapshot`. -/
def MetricsSnapshot.recordFinish (s : MetricsSnapshot) (status : UInt16) (latencyMs : Nat) :
    MetricsSnapshot :=
  let code := status.toNat
  { totalRequests := s.totalRequests + 1
    inFlight := s.inFlight - 1
    status2xx := s.status2xx + (if 200 ≤ code && code < 300 then 1 else 0)
    status3xx := s.status3xx + (if 300 ≤ code && code < 400 then 1 else 0)
    status4xx := s.status4xx + (if 400 ≤ code && code < 500 then 1 else 0)
    status5xx := s.status5xx + (if 500 ≤ code && code < 600 then 1 else 0)
    totalLatencyMs := s.totalLatencyMs + latencyMs
    maxLatencyMs := max s.maxLatencyMs latencyMs }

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

/-! ## Pure polynomial observability effects and middleware -/

/-- Effect interface generating unique request identifiers. -/
abbrev IdGenE : PFunctor.{0, 0} := ⟨PUnit, fun _ ↦ String⟩

/-- Effect interface reading monotonic millisecond timestamps. -/
abbrev MonoClockE : PFunctor.{0, 0} := ⟨PUnit, fun _ ↦ Nat⟩

/-- Effect interface emitting structured `RequestLogEvent` values. -/
abbrev LogE : PFunctor.{0, 0} := ⟨RequestLogEvent, fun _ ↦ PUnit⟩

/-- Operations on the metrics effect interface. -/
inductive MetricsOp : Type where
  /-- Increment in-flight count at request start. -/
  | onStart
  /-- Record completion status code and elapsed duration in milliseconds. -/
  | onFinish (status : UInt16) (latencyMs : Nat)

/-- Effect interface updating request metrics counters. -/
abbrev MetricsE : PFunctor.{0, 0} := ⟨MetricsOp, fun _ ↦ PUnit⟩

/-- Operations on the admission-control effect interface. -/
inductive AdmissionOp : Type where
  /-- Attempt to acquire an in-flight execution slot. -/
  | acquire
  /-- Release a previously acquired slot. -/
  | release

/-- Effect interface enforcing bounded request concurrency. -/
abbrev AdmissionE : PFunctor.{0, 0} :=
  ⟨AdmissionOp, fun | .acquire => Bool | .release => PUnit⟩

/-- Resolve a request ID from `req`'s `X-Request-Id` header or fall back to `genId`. -/
def resolveRequestId {m : Type → Type} [Monad m] (req : HttpRequest HttpBody)
    (genId : m String) : m String :=
  match lookupHeaderAll req.headers "x-request-id" with
  | [incoming] => if isValidRequestId incoming then pure incoming else genId
  | _ => genId

/-- Construct a `RequestLogEvent` from a request, response status, and timestamps. -/
def mkRequestLogEvent (reqId : String) (req : HttpRequest HttpBody) (status : UInt16)
    (t0 t1 : Nat) : RequestLogEvent :=
  { requestId := reqId
    method := req.method
    path := "/" ++ String.intercalate "/" req.path
    status := status
    durationMs := t1 - t0
    clientIp := req.remoteAddr.bind stripAddressPort }

/-- Effect bundle used by `requestLoggingMiddleware`. -/
abbrev LogEff : PFunctor.{0, 0} :=
  (IdGenE + MonoClockE) + (LogE + HttpWire HttpBody)

/-- Effect bundle used by `metricsMiddleware`. -/
abbrev MetricsEff : PFunctor.{0, 0} :=
  MonoClockE + (MetricsE + HttpWire HttpBody)

/-- Effect bundle used by `concurrencyCapMiddleware`. -/
abbrev AdmissionEff : PFunctor.{0, 0} :=
  AdmissionE + HttpWire HttpBody

/-- Pure polynomial request-logging middleware over `LogEff`. -/
@[simps]
def requestLoggingMiddleware : Middleware (HttpWire HttpBody) LogEff where
  toFun req := do
    let reqId : String ←
      resolveRequestId req (FreeM.lift (P := LogEff) (Sum.inl (Sum.inl PUnit.unit)))
    let t0 : Nat ← FreeM.lift (P := LogEff) (Sum.inl (Sum.inr PUnit.unit))
    let resp : HttpResponse HttpBody ← FreeM.lift (P := LogEff) (Sum.inr (Sum.inr req))
    let t1 : Nat ← FreeM.lift (P := LogEff) (Sum.inl (Sum.inr PUnit.unit))
    let _ : PUnit ←
      FreeM.lift (P := LogEff)
        (Sum.inr (Sum.inl (mkRequestLogEvent reqId req resp.status.toCode t0 t1)))
    let hdrs := ("x-request-id", reqId) :: stripHeader resp.headers "x-request-id"
    pure { resp with headers := hdrs }

/-- Pure polynomial metrics middleware over `MetricsEff`. -/
@[simps]
def metricsMiddleware : Middleware (HttpWire HttpBody) MetricsEff where
  toFun req := do
    let t0 : Nat ← FreeM.lift (P := MetricsEff) (Sum.inl PUnit.unit)
    let _ : PUnit ← FreeM.lift (P := MetricsEff) (Sum.inr (Sum.inl .onStart))
    let resp : HttpResponse HttpBody ← FreeM.lift (P := MetricsEff) (Sum.inr (Sum.inr req))
    let t1 : Nat ← FreeM.lift (P := MetricsEff) (Sum.inl PUnit.unit)
    let _ : PUnit ←
      FreeM.lift (P := MetricsEff) (Sum.inr (Sum.inl (.onFinish resp.status.toCode (t1 - t0))))
    pure resp

/-- Pure polynomial concurrency-cap middleware over `AdmissionEff`. -/
@[simps]
def concurrencyCapMiddleware (retryAfterSecs : Nat := 1) :
    Middleware (HttpWire HttpBody) AdmissionEff where
  toFun req := do
    let acquired : Bool ← FreeM.lift (P := AdmissionEff) (Sum.inl .acquire)
    if !acquired then pure (serviceUnavailableResponse retryAfterSecs)
    else
      let resp : HttpResponse HttpBody ← FreeM.lift (P := AdmissionEff) (Sum.inr req)
      let _ : PUnit ← FreeM.lift (P := AdmissionEff) (Sum.inl .release)
      pure resp

/-- Record a `List RequestLogEvent` trace on any monadic HTTP handler via
`PFunctor.Handler.withTraceAppend`. -/
def withRequestLogTrace {m : Type → Type} [Monad m] (handler : Handler m (HttpWire HttpBody))
    (reqId : HttpRequest HttpBody → String := fun _ ↦ "req-0") :
    Handler (WriterT (List RequestLogEvent) m) (HttpWire HttpBody) :=
  handler.withTraceAppend fun req resp ↦
    [mkRequestLogEvent (reqId req) req resp.status.toCode 0 0]

/-- `withRequestLogTrace` never alters the underlying handler's response value. -/
theorem withRequestLogTrace_noninterference {m : Type → Type} [Monad m] [LawfulMonad m]
    (handler : Handler m (HttpWire HttpBody)) (reqId : HttpRequest HttpBody → String)
    (req : HttpRequest HttpBody) :
    Prod.fst <$> (withRequestLogTrace handler reqId req).run = handler req := by
  simp [withRequestLogTrace, Handler.withTraceAppend_apply, WriterT.run_bind, WriterT.run_tell,
    WriterT.run_pure]

/-- Erasing the request-log trace from any `FreeM` HTTP program recovers the uninstrumented run. -/
theorem withRequestLogTrace_freeM_noninterference {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (handler : Handler m (HttpWire HttpBody)) (reqId : HttpRequest HttpBody → String)
    (program : FreeM (HttpWire HttpBody) α) :
    Prod.fst <$> (FreeM.liftM (withRequestLogTrace handler reqId) program).run =
      FreeM.liftM handler program :=
  Handler.fst_map_run_liftM_withTraceAppend handler _ program

/-- `metricsMiddleware` preserves the exact response of any inner handler over `Id`. -/
theorem metricsMiddleware_noninterference
    (clock : Handler Id MonoClockE) (metrics : Handler Id MetricsE)
    (srv : Handler Id (HttpWire HttpBody)) (req : HttpRequest HttpBody) :
    metricsMiddleware.apply (Handler.sum clock (Handler.sum metrics srv)) req = srv req := by
  rfl

/-- `requestLoggingMiddleware` preserves response status and body identically over `Id`. -/
theorem requestLoggingMiddleware_noninterference
    (idGen : Handler Id IdGenE) (clock : Handler Id MonoClockE) (log : Handler Id LogE)
    (srv : Handler Id (HttpWire HttpBody)) (req : HttpRequest HttpBody) :
    let resp :=
      requestLoggingMiddleware.apply (Handler.sum (Handler.sum idGen clock) (Handler.sum log srv))
        req
    resp.status = (srv req).status ∧ resp.body = (srv req).body := by
  dsimp only [Handler.comp_apply, Middleware.apply, requestLoggingMiddleware, resolveRequestId]
  cases lookupHeaderAll req.headers "x-request-id" with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest => cases rest with
    | nil =>
      by_cases hv : isValidRequestId a = true <;>
        simp only [hv, ↓reduceIte, Bool.false_eq_true] <;> exact ⟨rfl, rfl⟩
    | cons _ _ => exact ⟨rfl, rfl⟩

/-- Combined logging and metrics observability preserves response status and body identically. -/
theorem observability_noninterference
    (idGen : Handler Id IdGenE) (clock : Handler Id MonoClockE) (log : Handler Id LogE)
    (metrics : Handler Id MetricsE) (srv : Handler Id (HttpWire HttpBody))
    (req : HttpRequest HttpBody) :
    let instrumented := metricsMiddleware.apply (Handler.sum clock (Handler.sum metrics srv))
    let resp :=
      requestLoggingMiddleware.apply
        (Handler.sum (Handler.sum idGen clock) (Handler.sum log instrumented)) req
    resp.status = (srv req).status ∧ resp.body = (srv req).body := by
  intro instrumented resp
  have hLog := requestLoggingMiddleware_noninterference idGen clock log instrumented req
  have hMet := metricsMiddleware_noninterference clock metrics srv req
  exact ⟨hLog.1.trans (congrArg (·.status) hMet), hLog.2.trans (congrArg (·.body) hMet)⟩

end PolyFunServer.Http

end

public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Api

/-! ## Concrete `IO` observability wrappers and cancellable libuv timers -/

/-- Default structured JSON log sink writing one JSON line per event to stdout. -/
def jsonLogSink (ev : RequestLogEvent) : IO Unit :=
  IO.println ev.toJson.compress

private def emitLog (sink : RequestLogEvent → IO Unit) (reqId : String)
    (req : HttpRequest HttpBody) (status : UInt16) (t0 : Nat) : IO Unit := do
  let ev := mkRequestLogEvent reqId req status t0 (← IO.monoMsNow)
  try sink ev catch _ => pure ()

/-- Wrap an `IO` HTTP handler with request-ID propagation, monotonic latency measurement, and
structured logging via `sink` (including exceptions logged with status `500`). -/
def withRequestLogging (handler : Handler IO (HttpWire HttpBody))
    (sink : RequestLogEvent → IO Unit := jsonLogSink) :
    IO (Handler IO (HttpWire HttpBody)) := do
  let nextIdRef ← IO.mkRef (0 : Nat)
  let genId : IO String := (s!"req-{·}") <$> nextIdRef.modifyGet fun c ↦ (c + 1, c + 1)
  pure ⟨fun req ↦ do
    let reqId ← resolveRequestId req genId
    let t0 ← IO.monoMsNow
    try
      let resp ← handler req
      emitLog sink reqId req resp.status.toCode t0
      pure { resp with
        headers := ("x-request-id", reqId) :: stripHeader resp.headers "x-request-id" }
    catch err =>
      emitLog sink reqId req 500 t0
      throw err⟩

/-- Thread-safe server metrics collector backed by `Std.Mutex`. -/
structure ServerMetrics where
  /-- Internal mutex-guarded counter state. -/
  state : Std.Mutex MetricsSnapshot

namespace ServerMetrics

/-- Allocate a fresh zero-initialized `ServerMetrics` instance. -/
def new : IO ServerMetrics := do pure ⟨← Std.Mutex.new {}⟩

/-- Read a consistent point-in-time snapshot of all metrics counters. -/
def snapshot (m : ServerMetrics) : IO MetricsSnapshot := m.state.atomically get

/-- Record the start of a request (`inFlight + 1`). -/
def onStart (m : ServerMetrics) : IO Unit :=
  m.state.atomically (modify fun s ↦ { s with inFlight := s.inFlight + 1 })

/-- Record completion of a request (`inFlight - 1`, status bucket, and latency). -/
def onFinish (m : ServerMetrics) (status : UInt16) (latencyMs : Nat) : IO Unit :=
  m.state.atomically (modify fun s ↦ s.recordFinish status latencyMs)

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
      metrics.onFinish resp.status.toCode ((← IO.monoMsNow) - t0)
      pure resp
    catch err =>
      metrics.onError ((← IO.monoMsNow) - t0)
      throw err⟩

private def tryAcquireSlot (ref : Std.Mutex Nat) (maxConcurrent : Nat) : IO Bool :=
  ref.atomically do
    let cur ← get
    if cur ≥ maxConcurrent then pure false
    else set (cur + 1); pure true

/-- Enforce a hard cap on concurrently executing requests using a `Std.Mutex` counter. -/
def withServerConcurrencyCap (maxConcurrent : Nat) (retryAfterSecs : Nat := 1)
    (handler : Handler IO (HttpWire HttpBody)) :
    IO (Handler IO (HttpWire HttpBody)) := do
  let inFlightRef ← Std.Mutex.new (0 : Nat)
  pure ⟨fun req ↦ do
    if !(← tryAcquireSlot inFlightRef maxConcurrent) then
      pure (serviceUnavailableResponse retryAfterSecs)
    else
      try handler req
      finally inFlightRef.atomically (modify fun c ↦ c - 1)⟩

/-- Short alias for `withServerConcurrencyCap`. -/
abbrev withConcurrencyCap (maxConcurrent : Nat) (retryAfterSecs : Nat := 1)
    (handler : Handler IO (HttpWire HttpBody)) :
    IO (Handler IO (HttpWire HttpBody)) :=
  withServerConcurrencyCap maxConcurrent retryAfterSecs handler

/-- Start a cancellable one-shot libuv timer covering the full `UInt64` millisecond range without
spawning a dedicated OS sleep thread. Returns an idempotent cancel action. -/
private def startCancellableTimer (timeoutMs : Nat) (onFire : IO Unit) : IO (IO Unit) := do
  let ms : UInt64 :=
    if timeoutMs < UInt64.size then timeoutMs.toUInt64 else (UInt64.size - 1).toUInt64
  let timer ← Std.Internal.UV.Timer.mk ms false
  try
    let prom ← timer.next
    IO.chainTask prom.result? fun
      | some () => onFire
      | none => pure ()
    return (try timer.stop catch _ => pure ())
  catch err =>
    try timer.stop catch _ => pure ()
    throw err

/-- Race `action` against a cancellable libuv timer returning `504 Gateway Timeout` on expiry.
Returns `504` immediately (after `onWorkerExit`) when `timeoutMs = 0`. Always stops the timer on
exit. If `onWorkerExit` is supplied, it runs inside the worker's `finally` block (or in the
caller's `catch` if timer or worker setup throws before handoff). -/
def raceWithTimer (timeoutMs : Nat) (action : IO (HttpResponse HttpBody))
    (onWorkerExit : IO Unit := pure ()) : IO (HttpResponse HttpBody) := do
  if timeoutMs == 0 then
    onWorkerExit
    return gatewayTimeoutResponse 0
  let done ← IO.Promise.new (α := Option (Except IO.Error (HttpResponse HttpBody)))
  let claimed ← IO.mkRef false
  let mut cancel : IO Unit := pure ()
  let mut taskSpawned := false
  try
    cancel ← startCancellableTimer timeoutMs do
      if !(← claimed.swap true) then done.resolve none
    let _ ← IO.asTask (prio := .dedicated) do
      try
        let outcome ← try pure (Except.ok (← action)) catch err => pure (Except.error err)
        if !(← claimed.swap true) then done.resolve (some outcome)
      finally onWorkerExit
    taskSpawned := true
    match ← IO.wait done.result? with
    | some (some (.ok resp)) => pure resp
    | some (some (.error ioErr)) => throw ioErr
    | _ => pure (gatewayTimeoutResponse timeoutMs)
  catch err =>
    if !taskSpawned then onWorkerExit
    throw err
  finally
    let _ ← claimed.swap true
    cancel

/-- Run an `IO` HTTP handler with both a hard concurrency cap and a cancellable libuv deadline
(`timeoutMs`, full `UInt64` range, zero dedicated sleep threads). Holds the concurrency slot
until the handler finishes and releases it safely even if task setup throws. -/
def withBoundedRequestTimeout (maxConcurrent : Nat) (timeoutMs : Nat)
    (retryAfterSecs : Nat := 1) (handler : Handler IO (HttpWire HttpBody)) :
    IO (Handler IO (HttpWire HttpBody)) := do
  let inFlightRef ← Std.Mutex.new (0 : Nat)
  pure ⟨fun req ↦ do
    if timeoutMs == 0 then return gatewayTimeoutResponse 0
    if !(← tryAcquireSlot inFlightRef maxConcurrent) then
      return serviceUnavailableResponse retryAfterSecs
    raceWithTimer timeoutMs (handler req) (inFlightRef.atomically (modify fun c ↦ c - 1))⟩

/-- Run an `IO` HTTP handler with a cancellable libuv wall-clock deadline (`timeoutMs`, full
`UInt64` range, zero dedicated sleep threads). Returns `504` immediately when `timeoutMs = 0`. -/
@[expose, simps]
def withRequestTimeout (timeoutMs : Nat) (handler : Handler IO (HttpWire HttpBody)) :
    Handler IO (HttpWire HttpBody) :=
  ⟨fun req ↦ do
    if timeoutMs == 0 then return gatewayTimeoutResponse 0
    raceWithTimer timeoutMs (handler req)⟩

end PolyFunServer.Http
