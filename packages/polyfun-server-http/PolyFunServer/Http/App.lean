module

public import PolyFunServer.Api.Group
public import PolyFunServer.Http.Server
public import PolyFunServer.Http.Observability
public import PolyFunServer.Http.Pool

/-!
# Ergonomic `HttpApp` builder and unified `HttpClient`

Provides a fluent server builder (`HttpApp`) wrapping a `PFunctor.Handler IO (HttpWire HttpBody)`
with composable pure middleware, observability, static JSON routes, live TCP serving, and a
zero-socket `testClient`, alongside a unified `HttpClient` facade over TCP, `HttpPool`, or
in-memory handlers.
-/

public section

namespace PolyFunServer.Http

open PFunctor PolyFunServer.Core PolyFunServer.Api

/-- Declarative bundle of runtime observability guards applied by `HttpApp.withObservability`. -/
structure ObservabilityConfig where
  /-- Optional structured request log sink (`none` disables request logging). -/
  logSink? : Option (RequestLogEvent → IO Unit) := none
  /-- Optional metrics collector (`none` disables metrics recording). -/
  metrics? : Option ServerMetrics := none
  /-- Optional maximum concurrent executing requests. -/
  maxConcurrent? : Option Nat := none
  /-- Optional wall-clock request timeout in milliseconds. -/
  timeoutMs? : Option Nat := none
  /-- `Retry-After` seconds emitted on `503 Service Unavailable`. -/
  retryAfterSecs : Nat := 1

/-- Composable HTTP application builder producing a `PFunctor.Handler IO (HttpWire HttpBody)`. -/
structure HttpApp where
  /-- Deferred initializer constructing the middleware-wrapped wire handler. -/
  build : IO (Handler IO (HttpWire HttpBody))

namespace HttpApp

/-- Build an `HttpApp` directly from a wire-level `IO` handler. -/
def ofHandler (handler : Handler IO (HttpWire HttpBody)) : HttpApp where
  build := pure handler

/-- Build an `HttpApp` from a stateless `ApiSpec` and its `ServerT IO` handlers. -/
def ofApi (api : ApiSpec PUnit PUnit) (srv : api.ServerT IO) : HttpApp :=
  ofHandler ((httpServer api).apply srv.toPFunctorHandler)

/-- Build an `HttpApp` from a named stateless `ApiGroup` and its `ApiGroup.Server`. -/
def ofGroup {G : Type 1} [ApiGroup.{0} G PUnit PUnit] {g : G}
    (srv : ApiGroup.Server IO g) : HttpApp :=
  ofHandler ((httpServer (HasApiSpec.toApiSpec g)).apply (ApiGroup.toPFunctorHandler srv))

/-- Wrap `app` with a pure `Middleware (HttpWire HttpBody) (HttpWire HttpBody)`. -/
def use (mw : Middleware (HttpWire HttpBody) (HttpWire HttpBody)) (app : HttpApp) : HttpApp where
  build := do return mw.apply (← app.build)

/-- Wrap `app` with an `IO`-initialized handler transformer. -/
def useIO (f : Handler IO (HttpWire HttpBody) → IO (Handler IO (HttpWire HttpBody)))
    (app : HttpApp) : HttpApp where
  build := do f (← app.build)

/-- Run a startup `IO` action immediately after `app.build` constructs the handler. -/
def onStartup (app : HttpApp) (act : IO Unit) : HttpApp :=
  app.useIO fun h ↦ do act; pure h

/-- Attach defensive security headers (`securityHeadersMiddleware`). -/
def withSecurityHeaders (app : HttpApp) (cfg : SecurityHeadersConfig := {}) : HttpApp :=
  app.use (securityHeadersMiddleware cfg)

/-- Attach CORS preflight and response-header handling (`corsMiddleware`). -/
def withCors (app : HttpApp) (cfg : CorsConfig) : HttpApp :=
  app.use (corsMiddleware cfg)

/-- Rewrite `req.remoteAddr` using trusted-proxy `X-Forwarded-For` validation. -/
def withTrustedProxies (app : HttpApp) (cfg : TrustedProxyConfig) : HttpApp :=
  app.use (trustedProxyMiddleware cfg)

/-- Attach pluggable response compression (`compressionMiddleware`). -/
def withCompression (app : HttpApp) (compressor : ResponseCompressor) : HttpApp :=
  app.use (compressionMiddleware compressor)

/-- Attach request-ID propagation and structured logging (`withRequestLogging`). -/
def withRequestLogging (app : HttpApp) (sink : RequestLogEvent → IO Unit := jsonLogSink) :
    HttpApp :=
  app.useIO fun h ↦ PolyFunServer.Http.withRequestLogging h sink

/-- Attach request/status/latency metrics collection (`withMetrics`). -/
def withMetrics (app : HttpApp) (metrics : ServerMetrics) : HttpApp :=
  app.useIO fun h ↦ pure (PolyFunServer.Http.withMetrics metrics h)

/-- Enforce a hard cap on concurrent executing requests (`withServerConcurrencyCap`). -/
def withConcurrencyCap (app : HttpApp) (maxConcurrent : Nat) (retryAfterSecs : Nat := 1) :
    HttpApp :=
  app.useIO fun h ↦ withServerConcurrencyCap maxConcurrent retryAfterSecs h

/-- Enforce a cancellable wall-clock timeout on each request (`withRequestTimeout`). -/
def withTimeout (app : HttpApp) (timeoutMs : Nat) : HttpApp :=
  app.useIO fun h ↦ pure (withRequestTimeout timeoutMs h)

/-- Enforce both a concurrency cap and a cancellable request timeout. -/
def withBoundedTimeout (app : HttpApp) (maxConcurrent timeoutMs : Nat)
    (retryAfterSecs : Nat := 1) : HttpApp :=
  app.useIO fun h ↦ withBoundedRequestTimeout maxConcurrent timeoutMs retryAfterSecs h

/-- Apply all configured observability guards (concurrency/timeout, metrics, then logging). -/
def withObservability (app : HttpApp) (cfg : ObservabilityConfig) : HttpApp :=
  let app := match cfg.maxConcurrent?, cfg.timeoutMs? with
    | some cap, some ms => app.withBoundedTimeout cap ms cfg.retryAfterSecs
    | some cap, none => app.withConcurrencyCap cap cfg.retryAfterSecs
    | none, some ms => app.withTimeout ms
    | none, none => app
  let app := match cfg.metrics? with
    | some m => app.withMetrics m
    | none => app
  match cfg.logSink? with
  | some sink => app.withRequestLogging sink
  | none => app

/-- Mount a static `GET` route returning a precomputed `Lean.Json` document (e.g. OpenAPI). -/
def withStaticJsonRoute (app : HttpApp) (path : List String) (doc : Lean.Json) : HttpApp where
  build := do
    let inner ← app.build
    return ⟨fun req ↦
      if req.method == .get && req.path == path then
        pure { status := .ok, headers := [], body := .json doc }
      else
        inner req⟩

/-- Build the handler and serve blocking over TCP until shutdown. -/
def serve (app : HttpApp) (config : ServerConfig := {}) : IO Unit := do
  serveBlocking config (← app.build)

/-- Build the handler, start a TCP server, run `action`, and shut down cleanly. -/
def withServer {α : Type} (app : HttpApp) (config : ServerConfig := ServerConfig.loopbackEphemeral)
    (action : Std.Http.Server → IO α) : IO α := do
  PolyFunServer.Http.withServer config (← app.build) action

end HttpApp

/-- Unified HTTP client facade over one-shot TCP, pooled keep-alive, or in-memory handlers. -/
structure HttpClient where
  /-- Send a single wire-level HTTP request. -/
  send : HttpRequest HttpBody → IO (Except TransportError (HttpResponse HttpBody))

namespace HttpClient

/-- Construct an `HttpClient` sending each request over a fresh TCP connection. -/
def ofConfig (config : ClientConfig) : HttpClient where
  send := sendHttpRequest config

/-- Construct an `HttpClient` backed by an existing keep-alive `HttpPool`. -/
def ofPool (pool : HttpPool) : HttpClient where
  send := pool.send

/-- Construct a zero-socket in-memory `HttpClient` dispatching directly to `handler`. -/
def ofHandler (handler : Handler IO (HttpWire HttpBody)) : HttpClient where
  send req := do
    try pure (.ok (← handler req))
    catch err => pure (.error (.ioError (toString err)))

/-- Build an `HttpApp` and return a zero-socket in-memory `HttpClient` exercising its full
middleware stack without binding any TCP port. -/
def ofApp (app : HttpApp) : IO HttpClient := do
  pure (ofHandler (← app.build))

/-- Expose `c` as a wire-level `PFunctor.Handler` in `ExceptT TransportError IO`. -/
@[expose, simps]
def wireHandler (c : HttpClient) :
    Handler (ExceptT TransportError IO) (HttpWire HttpBody) where
  toFun req := ExceptT.mk (c.send req)

/-- Derive a curried typed client for any stateless `ApiSpec PUnit PUnit`. -/
def apiClient (c : HttpClient) (api : ApiSpec PUnit PUnit)
    (hff : api.isFocusFree = true := by rfl) :
    api.ClientT (ExceptT TransportError IO) ClientError :=
  api.toClient ((httpClient api).apply c.wireHandler) hff

/-- Derive a named record client for any stateless `ApiGroup`. -/
def groupClient {G : Type 1} [ApiGroup.{0} G PUnit PUnit] (c : HttpClient) (g : G)
    (hff : (HasApiSpec.toApiSpec g).isFocusFree = true := by rfl) :
    ApiGroup.Client (ExceptT TransportError IO) ClientError g :=
  ApiGroup.toClient g ((httpClient (HasApiSpec.toApiSpec g)).apply c.wireHandler) hff

end HttpClient

/-- Construct a zero-socket in-memory `HttpClient` directly from an `HttpApp`. -/
def testClient (app : HttpApp) : IO HttpClient :=
  HttpClient.ofApp app

end PolyFunServer.Http
