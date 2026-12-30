module
public import PolyFun.PFunctor.Handler.Instrumentation.Free
public import Std.Async.Timer
public import Std.Sync.Mutex
public import PolyFunServer.Http.Middleware
/-! # Runtime observability, concurrency limiting, and request timeouts
Pure polynomial observability middleware (non-interference + `withTraceAppend`) and `IO`
interpreters backed by cancellable libuv timers. -/
@[expose] public section
namespace PolyFunServer.Http
open PFunctor PolyFunServer.Core PolyFunServer.Api Lean
/-- Validate an incoming `X-Request-Id` header value (1..128 printable non-space ASCII bytes). -/
def isValidRequestId (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ 128 && s.toList.all fun c ↦ 0x21 ≤ c.toNat && c.toNat ≤ 0x7E
/-- Structured event emitted after a request completes (or throws, with status `500`). -/
structure RequestLogEvent where
  /-- Request correlation ID. -/ requestId : String
  /-- HTTP verb. -/ method : Std.Http.Method
  /-- Slash-joined request path. -/ path : String
  /-- Final HTTP status code (`500` on throw). -/ status : UInt16
  /-- Elapsed duration in ms. -/ durationMs : Nat
  /-- Stripped client IP if present. -/ clientIp : Option String
  deriving Repr
/-- Serialize a `RequestLogEvent` as a compact JSON object. -/
def RequestLogEvent.toJson (ev : RequestLogEvent) : Json :=
  Json.mkObj [("requestId", .str ev.requestId), ("method", .str (toString ev.method)),
    ("path", .str ev.path), ("status", .num ev.status.toNat), ("durationMs", .num ev.durationMs),
    ("clientIp", match ev.clientIp with | some ip => .str ip | none => .null)]
/-- Immutable snapshot of server metrics counters. -/
structure MetricsSnapshot where
  /-- Total completed requests. -/ totalRequests : Nat := 0
  /-- Currently active requests. -/ inFlight : Nat := 0
  /-- Completed `2xx` responses. -/ status2xx : Nat := 0
  /-- Completed `3xx` responses. -/ status3xx : Nat := 0
  /-- Completed `4xx` responses. -/ status4xx : Nat := 0
  /-- Completed `5xx` responses. -/ status5xx : Nat := 0
  /-- Cumulative latency in ms. -/ totalLatencyMs : Nat := 0
  /-- Max observed latency in ms. -/ maxLatencyMs : Nat := 0
  deriving DecidableEq, Repr
/-- Record completion of one request in a `MetricsSnapshot`. -/
def MetricsSnapshot.recordFinish (s : MetricsSnapshot) (status : UInt16) (latencyMs : Nat) :
    MetricsSnapshot :=
  let c := status.toNat
  { totalRequests := s.totalRequests + 1, inFlight := s.inFlight - 1
    status2xx := s.status2xx + (if 200 ≤ c && c < 300 then 1 else 0)
    status3xx := s.status3xx + (if 300 ≤ c && c < 400 then 1 else 0)
    status4xx := s.status4xx + (if 400 ≤ c && c < 500 then 1 else 0)
    status5xx := s.status5xx + (if 500 ≤ c && c < 600 then 1 else 0)
    totalLatencyMs := s.totalLatencyMs + latencyMs, maxLatencyMs := max s.maxLatencyMs latencyMs }
/-- Build a `503 Service Unavailable` response with `Retry-After`. -/
def serviceUnavailableResponse (retryAfterSecs : Nat := 1) : HttpResponse HttpBody :=
  let b := HttpError.toHttpResponse ⟨.serviceUnavailable, "service_unavailable",
    "server at maximum concurrency", []⟩
  { b with headers := ("retry-after", toString retryAfterSecs) :: b.headers }
/-- Build a `504 Gateway Timeout` response. -/
def gatewayTimeoutResponse (timeoutMs : Nat) : HttpResponse HttpBody :=
  HttpError.toHttpResponse ⟨.gatewayTimeout, "gateway_timeout",
    s!"request exceeded timeout of {timeoutMs}ms", []⟩
/-- Request-ID generator effect. -/ abbrev IdGenE : PFunctor.{0, 0} := ⟨PUnit, fun _ ↦ String⟩
/-- Monotonic ms clock effect. -/ abbrev MonoClockE : PFunctor.{0, 0} := ⟨PUnit, fun _ ↦ Nat⟩
/-- Request-log sink effect. -/ abbrev LogE : PFunctor.{0, 0} := ⟨RequestLogEvent, fun _ ↦ PUnit⟩
/-- Metrics update operations. -/
inductive MetricsOp : Type where
  /-- Increment in-flight count. -/ | onStart
  /-- Record finished status and latency. -/ | onFinish (status : UInt16) (latencyMs : Nat)
/-- Metrics update effect. -/ abbrev MetricsE : PFunctor.{0, 0} := ⟨MetricsOp, fun _ ↦ PUnit⟩
/-- Admission-control operations. -/
inductive AdmissionOp : Type where
  /-- Attempt to acquire one concurrency slot. -/ | acquire
  /-- Release one concurrency slot. -/ | release
/-- Bounded concurrency admission effect. -/
abbrev AdmissionE : PFunctor.{0, 0} := ⟨AdmissionOp, fun | .acquire => Bool | .release => PUnit⟩
/-- Effect bundle for `requestLoggingMiddleware`. -/
abbrev LogEff : PFunctor.{0, 0} := (IdGenE + MonoClockE) + (LogE + HttpWire HttpBody)
/-- Effect bundle for `metricsMiddleware`. -/
abbrev MetricsEff : PFunctor.{0, 0} := MonoClockE + (MetricsE + HttpWire HttpBody)
/-- Effect bundle for `concurrencyCapMiddleware`. -/
abbrev AdmissionEff : PFunctor.{0, 0} := AdmissionE + HttpWire HttpBody
/-- Resolve a request ID from `req`'s `X-Request-Id` header or fall back to `genId`. -/
def resolveRequestId {m : Type → Type} [Monad m] (req : HttpRequest HttpBody)
    (genId : m String) : m String :=
  match lookupHeaderAll req.headers "x-request-id" with
  | [incoming] => if isValidRequestId incoming then pure incoming else genId | _ => genId
/-- Construct a `RequestLogEvent` from a request, response status, and timestamps. -/
def mkRequestLogEvent (reqId : String) (req : HttpRequest HttpBody) (status : UInt16)
    (t0 t1 : Nat) : RequestLogEvent :=
  ⟨reqId, req.method, "/" ++ String.intercalate "/" req.path, status, t1 - t0,
    req.remoteAddr.bind stripAddressPort⟩
/-- Pure polynomial request-logging middleware over `LogEff`. -/
@[simps] def requestLoggingMiddleware : Middleware (HttpWire HttpBody) LogEff where
  toFun req := do
    let reqId ← resolveRequestId req (FreeM.lift (P := LogEff) (.inl (.inl PUnit.unit)))
    let t0 ← FreeM.lift (P := LogEff) (.inl (.inr PUnit.unit))
    let resp ← FreeM.lift (P := LogEff) (.inr (.inr req))
    let t1 ← FreeM.lift (P := LogEff) (.inl (.inr PUnit.unit))
    let _ ← FreeM.lift (P := LogEff)
      (.inr (.inl (mkRequestLogEvent reqId req resp.status.toCode t0 t1)))
    pure { resp with headers := ("x-request-id", reqId) :: stripHeader resp.headers "x-request-id" }
/-- Pure polynomial metrics middleware over `MetricsEff`. -/
@[simps] def metricsMiddleware : Middleware (HttpWire HttpBody) MetricsEff where
  toFun req := do
    let t0 : Nat ← FreeM.lift (P := MetricsEff) (.inl PUnit.unit)
    let _ ← FreeM.lift (P := MetricsEff) (.inr (.inl .onStart))
    let resp ← FreeM.lift (P := MetricsEff) (.inr (.inr req))
    let t1 : Nat ← FreeM.lift (P := MetricsEff) (.inl PUnit.unit)
    let _ ← FreeM.lift (P := MetricsEff) (.inr (.inl (.onFinish resp.status.toCode (t1 - t0))))
    pure resp
/-- Pure polynomial concurrency-cap middleware over `AdmissionEff`. -/
@[simps] def concurrencyCapMiddleware (retryAfterSecs : Nat := 1) :
    Middleware (HttpWire HttpBody) AdmissionEff where
  toFun req := do
    if !(← FreeM.lift (P := AdmissionEff) (.inl .acquire)) then
      pure (serviceUnavailableResponse retryAfterSecs)
    else
      let resp ← FreeM.lift (P := AdmissionEff) (.inr req)
      let _ ← FreeM.lift (P := AdmissionEff) (.inl .release)
      pure resp
/-- Record a `List RequestLogEvent` trace via `PFunctor.Handler.withTraceAppend`. -/
def withRequestLogTrace {m : Type → Type} [Monad m] (handler : Handler m (HttpWire HttpBody))
    (reqId : HttpRequest HttpBody → String := fun _ ↦ "req-0") :
    Handler (WriterT (List RequestLogEvent) m) (HttpWire HttpBody) :=
  handler.withTraceAppend fun req resp ↦ [mkRequestLogEvent (reqId req) req resp.status.toCode 0 0]
theorem withRequestLogTrace_noninterference {m : Type → Type} [Monad m] [LawfulMonad m]
    (handler : Handler m (HttpWire HttpBody)) (reqId : HttpRequest HttpBody → String)
    (req : HttpRequest HttpBody) :
    Prod.fst <$> (withRequestLogTrace handler reqId req).run = handler req := by
  simp [withRequestLogTrace, Handler.withTraceAppend_apply, WriterT.run_bind, WriterT.run_tell,
    WriterT.run_pure]
theorem withRequestLogTrace_freeM_noninterference {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (handler : Handler m (HttpWire HttpBody)) (reqId : HttpRequest HttpBody → String)
    (program : FreeM (HttpWire HttpBody) α) :
    Prod.fst <$> (FreeM.liftM (withRequestLogTrace handler reqId) program).run =
      FreeM.liftM handler program := Handler.fst_map_run_liftM_withTraceAppend handler _ program
theorem metricsMiddleware_noninterference (clock : Handler Id MonoClockE)
    (metrics : Handler Id MetricsE) (srv : Handler Id (HttpWire HttpBody))
    (req : HttpRequest HttpBody) :
    metricsMiddleware.apply (Handler.sum clock (Handler.sum metrics srv)) req = srv req := rfl
theorem requestLoggingMiddleware_noninterference (idGen : Handler Id IdGenE)
    (clock : Handler Id MonoClockE) (log : Handler Id LogE)
    (srv : Handler Id (HttpWire HttpBody)) (req : HttpRequest HttpBody) :
    let resp := requestLoggingMiddleware.apply
      (Handler.sum (Handler.sum idGen clock) (Handler.sum log srv)) req
    resp.status = (srv req).status ∧ resp.body = (srv req).body := by
  dsimp only [Handler.comp_apply, Middleware.apply, requestLoggingMiddleware, resolveRequestId]
  cases lookupHeaderAll req.headers "x-request-id" with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest => cases rest with
    | nil => by_cases hv : isValidRequestId a = true <;>
        simp only [hv, ↓reduceIte, Bool.false_eq_true] <;> exact ⟨rfl, rfl⟩
    | cons _ _ => exact ⟨rfl, rfl⟩
theorem observability_noninterference (idGen : Handler Id IdGenE) (clock : Handler Id MonoClockE)
    (log : Handler Id LogE) (metrics : Handler Id MetricsE)
    (srv : Handler Id (HttpWire HttpBody)) (req : HttpRequest HttpBody) :
    let inst := metricsMiddleware.apply (Handler.sum clock (Handler.sum metrics srv))
    let resp := requestLoggingMiddleware.apply
      (Handler.sum (Handler.sum idGen clock) (Handler.sum log inst)) req
    resp.status = (srv req).status ∧ resp.body = (srv req).body := by
  have hL := requestLoggingMiddleware_noninterference idGen clock log
    (metricsMiddleware.apply (Handler.sum clock (Handler.sum metrics srv))) req
  have hM := metricsMiddleware_noninterference clock metrics srv req
  exact ⟨hL.1.trans (congrArg (·.status) hM), hL.2.trans (congrArg (·.body) hM)⟩

end PolyFunServer.Http
end
public section
namespace PolyFunServer.Http
open PFunctor PolyFunServer.Core PolyFunServer.Api
/-- Default structured JSON log sink writing one JSON line per event to stdout. -/
def jsonLogSink (ev : RequestLogEvent) : IO Unit := IO.println ev.toJson.compress
@[nolint handlerApply] private def observingExceptions (inner : Handler IO (HttpWire HttpBody))
    (wrap : Handler IO (HttpWire HttpBody) → Handler IO (HttpWire HttpBody)) :
    Handler IO (HttpWire HttpBody) := ⟨fun req ↦ do
  let caught ← IO.mkRef (none : Option IO.Error)
  let safe : Handler IO (HttpWire HttpBody) := ⟨fun r ↦
    try inner r catch e => caught.set (some e); pure ⟨.internalServerError, [], .empty⟩⟩
  let resp ← wrap safe req
  match ← caught.get with | some e => throw e | none => pure resp⟩
/-- Wrap an `IO` HTTP handler by interpreting `requestLoggingMiddleware` over `IO` effects. -/
def withRequestLogging (handler : Handler IO (HttpWire HttpBody))
    (sink : RequestLogEvent → IO Unit := jsonLogSink) : IO (Handler IO (HttpWire HttpBody)) := do
  let nextIdRef ← IO.mkRef (0 : Nat)
  let idGen : Handler IO IdGenE :=
    ⟨fun _ ↦ (s!"req-{·}") <$> nextIdRef.modifyGet fun c ↦ (c + 1, c + 1)⟩
  let clock : Handler IO MonoClockE := ⟨fun _ ↦ IO.monoMsNow⟩
  let log : Handler IO LogE := ⟨fun ev ↦ try sink ev catch _ => pure ()⟩
  pure <| observingExceptions handler fun safe ↦
    requestLoggingMiddleware.apply (Handler.sum (Handler.sum idGen clock) (Handler.sum log safe))
/-- Thread-safe server metrics collector backed by `Std.Mutex`. -/
structure ServerMetrics where
  /-- Mutex-guarded snapshot state. -/ state : Std.Mutex MetricsSnapshot
namespace ServerMetrics
/-- Allocate an empty `ServerMetrics` collector. -/
def new : IO ServerMetrics := do pure ⟨← Std.Mutex.new {}⟩
/-- Read a consistent snapshot of all counters. -/
def snapshot (m : ServerMetrics) : IO MetricsSnapshot := m.state.atomically get
/-- Increment the in-flight request counter. -/
def onStart (m : ServerMetrics) : IO Unit :=
  m.state.atomically (modify fun s ↦ { s with inFlight := s.inFlight + 1 })
/-- Record request completion with HTTP `status` and `latencyMs`. -/
def onFinish (m : ServerMetrics) (status : UInt16) (latencyMs : Nat) : IO Unit :=
  m.state.atomically (modify fun s ↦ s.recordFinish status latencyMs)
end ServerMetrics
/-- Instrument an `IO` HTTP handler by interpreting `metricsMiddleware` over `IO` effects. -/
def withMetrics (metrics : ServerMetrics) (handler : Handler IO (HttpWire HttpBody)) :
    Handler IO (HttpWire HttpBody) :=
  let clock : Handler IO MonoClockE := ⟨fun _ ↦ IO.monoMsNow⟩
  let met : Handler IO MetricsE := ⟨fun
    | .onStart => metrics.onStart | .onFinish st dt => metrics.onFinish st dt⟩
  observingExceptions handler fun safe ↦
    metricsMiddleware.apply (Handler.sum clock (Handler.sum met safe))
private def tryAcquireSlot (ref : Std.Mutex Nat) (maxConcurrent : Nat) : IO Bool :=
  ref.atomically do
    let cur ← get; if cur ≥ maxConcurrent then pure false else set (cur + 1); pure true
/-- Enforce a hard concurrency cap by interpreting `concurrencyCapMiddleware` over `IO`. -/
def withServerConcurrencyCap (maxConcurrent : Nat) (retryAfterSecs : Nat := 1)
    (handler : Handler IO (HttpWire HttpBody)) : IO (Handler IO (HttpWire HttpBody)) := do
  let ref ← Std.Mutex.new (0 : Nat)
  let adm : Handler IO AdmissionE := ⟨fun
    | .acquire => tryAcquireSlot ref maxConcurrent | .release => ref.atomically (modify (· - 1))⟩
  pure <| observingExceptions handler fun safe ↦
    (concurrencyCapMiddleware retryAfterSecs).apply (Handler.sum adm safe)
/-- Short alias for `withServerConcurrencyCap`. -/
abbrev withConcurrencyCap (maxConcurrent : Nat) (retryAfterSecs : Nat := 1)
    (handler : Handler IO (HttpWire HttpBody)) : IO (Handler IO (HttpWire HttpBody)) :=
  withServerConcurrencyCap maxConcurrent retryAfterSecs handler
private def startCancellableTimer (timeoutMs : Nat) (onFire : IO Unit) : IO (IO Unit) := do
  let ms := if timeoutMs < UInt64.size then timeoutMs.toUInt64 else (UInt64.size - 1).toUInt64
  let timer ← Std.Internal.UV.Timer.mk ms false
  try let prom ← timer.next; IO.chainTask prom.result? fun | some () => onFire | none => pure ()
      pure (show IO Unit from try timer.stop catch _ => pure ())
  catch err => (try timer.stop catch _ => pure ()); throw err
/-- Race `action` against a cancellable libuv timer returning `504` on expiry. -/
def raceWithTimer (timeoutMs : Nat) (action : IO (HttpResponse HttpBody))
    (onWorkerExit : IO Unit := pure ()) : IO (HttpResponse HttpBody) := do
  if timeoutMs == 0 then onWorkerExit; return gatewayTimeoutResponse 0
  let done ← IO.Promise.new (α := Option (Except IO.Error (HttpResponse HttpBody)))
  let claimed ← IO.mkRef false; let mut cancel : IO Unit := pure (); let mut spawned := false
  try
    cancel ← startCancellableTimer timeoutMs do
      if !(← claimed.swap true) then done.resolve none
    let _ ← IO.asTask (prio := .dedicated) do
      try let outcome ← try pure (.ok (← action)) catch err => pure (.error err)
          if !(← claimed.swap true) then done.resolve (some outcome)
      finally onWorkerExit
    spawned := true
    match ← IO.wait done.result? with
    | some (some (.ok resp)) => pure resp | some (some (.error ioErr)) => throw ioErr
    | _ => pure (gatewayTimeoutResponse timeoutMs)
  catch err => (if !spawned then onWorkerExit else pure ()); throw err
  finally let _ ← claimed.swap true; cancel
/-- Enforce both a concurrency cap and a cancellable libuv deadline on an `IO` HTTP handler. -/
def withBoundedRequestTimeout (maxConcurrent timeoutMs : Nat) (retryAfterSecs : Nat := 1)
    (handler : Handler IO (HttpWire HttpBody)) : IO (Handler IO (HttpWire HttpBody)) := do
  let ref ← Std.Mutex.new (0 : Nat)
  pure ⟨fun req ↦ do
    if timeoutMs == 0 then return gatewayTimeoutResponse 0
    if !(← tryAcquireSlot ref maxConcurrent) then return serviceUnavailableResponse retryAfterSecs
    raceWithTimer timeoutMs (handler req) (ref.atomically (modify (· - 1)))⟩
/-- Enforce a cancellable libuv wall-clock deadline on an `IO` HTTP handler. -/
@[nolint handlerApply] def withRequestTimeout (timeoutMs : Nat)
    (handler : Handler IO (HttpWire HttpBody)) : Handler IO (HttpWire HttpBody) :=
  ⟨fun req ↦ if timeoutMs == 0 then pure (gatewayTimeoutResponse 0)
    else raceWithTimer timeoutMs (handler req)⟩
end PolyFunServer.Http
