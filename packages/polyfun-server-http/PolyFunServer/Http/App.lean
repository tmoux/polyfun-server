module

public meta import Lean
public import PolyFunServer.Api.Group
public import PolyFunServer.Api.Verify
public import PolyFunServer.Http.Server
public import PolyFunServer.Http.Observability
public import PolyFunServer.Http.Pool

/-!
# Ergonomic `HttpApp` builder, `HttpCallError`, and unified clients

Provides a composable server builder (`HttpApp`) wrapping a
`PFunctor.Handler IO (HttpWire HttpBody)` with pure middleware, observability, static JSON routes,
alongside a unified `HttpCallError` / `HttpClientError`, `HttpClient` (TCP, `HttpPool`, or
in-memory via `HttpClient.ofApp`), and flat single-`Except` public clients (`PublicClient`,
`HttpClient.forApi`, `HttpClient.forRoutes`, `VerifiedApi.{client,loopbackClient,testClient}`,
`VerifiedRouteGroup.{client,loopbackClient,testClient}`).
-/

public section

namespace PolyFunServer.Http

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api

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
  /-- Optional route-metadata rate-limit matcher builder captured at construction time. -/
  rateMatcher? : Option (List (String × RateCost) → RateCost → PolicyMatcher RateCost) :=
    none

/-- Evidence that `x` is a kernel-verified stateless route-group type (`TodoApi`) or instance
(`TodoApi.routes`). -/
class IntoStatelessRoutes.{u} {α : Type u} (x : α) where
  /-- Underlying `RouteGroup` type. -/
  Group : Type 1
  /-- `RouteGroup` instance for `Group`. -/
  routeGroup : RouteGroup.{0} Group PUnit PUnit
  /-- Canonical route-group instance. -/
  routes : Group
  /-- Kernel-verified route proofs for `Group`. -/
  verified : HasVerifiedRoutes Group PUnit PUnit

@[reducible] instance instIntoStatelessRoutesType {G : Type 1}
    [inst : RouteGroup.{0} G PUnit PUnit] [vr : HasVerifiedRoutes G PUnit PUnit] :
    IntoStatelessRoutes.{2} G where
  Group := G
  routeGroup := inst
  routes := vr.routes
  verified := vr

@[reducible] instance instIntoStatelessRoutesVal {G : Type 1}
    [inst : RouteGroup.{0} G PUnit PUnit] (g : G) [vr : HasVerifiedRoutes G PUnit PUnit] :
    IntoStatelessRoutes.{1} g where
  Group := G
  routeGroup := inst
  routes := g
  verified := vr

namespace HttpApp

/-- Build an `HttpApp` directly from a wire-level `IO` handler. -/
def ofHandler (handler : Handler IO (HttpWire HttpBody)) : HttpApp where
  build := pure handler

/-- Build an `HttpApp` from a stateless `ApiSpec` and its `Server IO` handlers. -/
def ofApi (api : ApiSpec PUnit PUnit) (srv : api.Server IO) : HttpApp where
  build := pure ((routerMiddleware api).wrap srv.toPFunctorHandler)
  rateMatcher? := some (fun tags dflt ↦ api.metaRateMatcher tags dflt)

/-- Build an `HttpApp` from a named stateless `RouteGroup` and its `RouteGroup.Server`. -/
def ofGroup {G : Type 1} [RouteGroup.{0} G PUnit PUnit] {g : G}
    (srv : RouteGroup.Server IO g) : HttpApp where
  build :=
    pure ((routerMiddleware (HasApiSpec.toApiSpec g)).wrap (RouteGroup.toPFunctorHandler srv))
  rateMatcher? := some (fun tags dflt ↦ (HasApiSpec.toApiSpec g).metaRateMatcher tags dflt)

/-- Underlying builder for `HttpApp.ofRoutes`. -/
def ofRoutesAux.{u} {α : Type u} (r : α) [hr : IntoStatelessRoutes r]
    (srv : @RouteGroup.Server hr.Group PUnit PUnit hr.routeGroup IO hr.routes) : HttpApp :=
  @ofGroup hr.Group hr.routeGroup hr.routes srv

/-- Build an `HttpApp` from a kernel-verified stateless route-group type (`TodoApi`) or instance
(`TodoApi.routes`) and its `RouteGroup.Server`. -/
def ofRoutes.{u} {α : Type u} (r : α) [hr : IntoStatelessRoutes r]
    (srv : @RouteGroup.Server hr.Group PUnit PUnit hr.routeGroup IO hr.routes) : HttpApp :=
  @ofRoutesAux α r hr srv

/-- Wrap `app` with a pure `Middleware (HttpWire HttpBody) (HttpWire HttpBody)`. -/
def use (app : HttpApp) (mw : Middleware (HttpWire HttpBody) (HttpWire HttpBody)) : HttpApp :=
  { app with build := do return mw.wrap (← app.build) }

/-- Wrap `app` with an `IO`-initialized handler transformer. -/
def useIO (app : HttpApp)
    (f : Handler IO (HttpWire HttpBody) → IO (Handler IO (HttpWire HttpBody))) : HttpApp :=
  { app with build := do f (← app.build) }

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

/-- Reject buffered requests whose encoded body exceeds `maxBytes` with `413`. -/
def withMaxBodySize (app : HttpApp) (maxBytes : Nat) : HttpApp :=
  app.use (maxBodySizeMiddleware maxBytes)

/-- Attach pluggable response compression (`compressionMiddleware`). -/
def withCompression (app : HttpApp) (compressor : ResponseCompressor) : HttpApp :=
  app.use (compressionMiddleware compressor)

/-- Attach request-ID propagation and structured logging (`withRequestLogging`). -/
def withRequestLogging (app : HttpApp) (sink : RequestLogEvent → IO Unit := jsonLogSink) :
    HttpApp :=
  app.useIO fun h ↦ PolyFunServer.Http.withRequestLogging h sink

/-- Attach request/status/latency metrics collection (`withMetrics`). -/
def withMetrics (app : HttpApp) (metrics : ServerMetrics) : HttpApp :=
  app.useIO fun h ↦ pure (PolyFunServer.Http.withMetrics h metrics)

/-- Enforce a hard cap on concurrent executing requests (`withConcurrencyCap`). -/
def withConcurrencyCap (app : HttpApp) (maxConcurrent : Nat) (retryAfterSecs : Nat := 1) :
    HttpApp :=
  app.useIO fun h ↦ PolyFunServer.Http.withConcurrencyCap h maxConcurrent retryAfterSecs

/-- Enforce a cancellable wall-clock timeout on each request (`withRequestTimeout`). -/
def withTimeout (app : HttpApp) (timeoutMs : Nat) : HttpApp :=
  app.useIO fun h ↦ pure (withRequestTimeout h timeoutMs)

/-- Enforce both a concurrency cap and a cancellable request timeout. -/
def withBoundedTimeout (app : HttpApp) (maxConcurrent timeoutMs : Nat)
    (retryAfterSecs : Nat := 1) : HttpApp :=
  app.useIO fun h ↦ withBoundedRequestTimeout h maxConcurrent timeoutMs retryAfterSecs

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
def withStaticJsonRoute (app : HttpApp) (path : List String) (doc : Lean.Json) : HttpApp :=
  { app with build := do
      let inner ← app.build
      return ⟨fun req ↦
        if req.method == .get && req.path == path then
          pure { status := .ok, headers := [], body := .json doc }
        else
          inner req⟩ }

/-- Build the handler and serve blocking over TCP until shutdown. -/
def serve (app : HttpApp) (config : ServerConfig := {}) : IO Unit := do
  serveBlocking config (← app.build)

/-- Build the handler, start a TCP server, run `action`, and shut down cleanly. -/
def withServer {α : Type} (app : HttpApp) (config : ServerConfig := ServerConfig.loopbackEphemeral)
    (action : Std.Http.Server → IO α) : IO α := do
  PolyFunServer.Http.withServer config (← app.build) action

end HttpApp

/-- Unified typed HTTP call error parameterized by an authentication error type. -/
inductive HttpCallError (AuthErr : Type) : Type where
  /-- Low-level TCP or HTTP/1.1 transport failure. -/
  | transport (err : TransportError)
  /-- Protocol-level authentication or routing rejection. -/
  | auth (err : AuthErr)
  /-- Server returned `429 Too Many Requests` with optional raw `Retry-After` header value. -/
  | rateLimited (retryAfter : Option String)
  /-- Response payload failed typed decoding (or unexpected HTTP status). -/
  | decode (status : Std.Http.Status) (err : DecodeError)
  deriving Repr

/-- Error type returned by flat unauthenticated HTTP client calls. -/
abbrev HttpClientError : Type := HttpCallError PEmpty

instance : Repr HttpClientError where
  reprPrec
    | .transport err, p => Repr.addAppParen f!"HttpCallError.transport {reprArg err}" p
    | .auth e, _ => e.elim
    | .rateLimited s, p => Repr.addAppParen f!"HttpCallError.rateLimited {reprArg s}" p
    | .decode st err, p =>
      Repr.addAppParen f!"HttpCallError.decode {reprArg st} {reprArg err}" p

/-- Parse an integer RFC 9110 `Retry-After` delay-seconds value when strictly numeric. -/
def parseRetryAfterSeconds? (raw : String) : Option Nat :=
  (parseStrictNat raw.trimAscii.toString).toOption

/-- Derive a flat public client for a stateless endpoint. -/
private def toFlatPublicEndpoint {err : Type} {m : Type → Type v}
    [Monad m] (ep : Endpoint PUnit PUnit) (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody)) (pfx : List String := []) :
    ep.Handler (fun β ↦ m (Except err β)) :=
  let call (s : PUnit) := Endpoint.mkParam (m := fun β ↦ m (Except err β)) fun p ↦ ExceptT.run do
    let resp ← wire (ep.encodeRequestWithPrefix pfx p)
    ExceptT.mk (pure ((ep.decodeResponse s p resp).mapError (onDecode resp.status)))
  match hsa : ep.stateArg with
  | .elide heq => by
    simpa [Endpoint.Handler, Endpoint.Handler.aux, hsa] using call (heq ▸ PUnit.unit)
  | .pass => by
    simpa [Endpoint.Handler, Endpoint.Handler.aux, hsa] using call

/-- Derive a flat public client tree over a focus-free `ApiSpec PUnit PUnit`. -/
private def toFlatPublicClientAux {err : Type} {m : Type → Type v}
    [Monad m] (onDecode : Std.Http.Status → DecodeError → err)
    (wire : Handler (ExceptT err m) (HttpWire HttpBody)) :
    (api : ApiSpec PUnit PUnit) → (pfx : List String) →
    (hff : api.isFocusFree = true := by rfl) → api.Server (fun β ↦ m (Except err β))
  | .empty, _, _ => PUnit.unit
  | .ep e, pfx, _ => toFlatPublicEndpoint e onDecode wire pfx
  | .alt l r, pfx, hff => by
    simp only [ApiSpec.isFocusFree, Bool.and_eq_true] at hff
    exact ⟨toFlatPublicClientAux onDecode wire l pfx hff.1,
           toFlatPublicClientAux onDecode wire r pfx hff.2⟩
  | .prefixPath segs inner, pfx, hff =>
    toFlatPublicClientAux onDecode wire inner (pfx ++ segs) hff
  | .focus _ _ _ _, _, hff | .focusTransition _ _ _, _, hff => by
    simp [ApiSpec.isFocusFree] at hff

/-- Flat single-`Except` named record client for a stateless `RouteGroup`. -/
abbrev PublicClient {G : Type 1} [inst : RouteGroup.{0} G PUnit PUnit] (g : G) : Type :=
  inst.Record g fun _ ep ↦ ep.Handler (fun β ↦ IO (Except HttpClientError β))

/-- Unified HTTP client facade over one-shot TCP, pooled keep-alive, or in-memory handlers. -/
structure HttpClient where
  /-- Send a single wire-level HTTP request. -/
  send : HttpRequest HttpBody → IO (Except TransportError (HttpResponse HttpBody))

namespace HttpClient

/-- Construct an `HttpClient` sending each request over a fresh TCP connection. -/
def ofConfig (config : ClientConfig) : HttpClient where
  send := sendHttpRequest config

/-- Construct an `HttpClient` targeting `127.0.0.1:port`. -/
def loopback (port : UInt16) (maxResponseBytes : Nat := 8 * 1024 * 1024) : HttpClient :=
  ofConfig (ClientConfig.loopback port maxResponseBytes)

/-- Construct an `HttpClient` backed by an existing keep-alive `HttpPool`. -/
def ofPool (pool : HttpPool) : HttpClient where
  send := pool.send

/-- Bracket an `IO` action with a pooled loopback `HttpClient`. -/
def withLoopbackPool {α : Type} (port : UInt16) (f : HttpClient → IO α)
    (maxIdle : Nat := 8) : IO α :=
  HttpPool.withPool { client := ClientConfig.loopback port, maxIdle } (f ∘ ofPool)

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

/-- Lift `c` to a wire handler surfacing transport failures and `429 Retry-After` header values. -/
@[expose, simps]
def toTypedWireHandler {AuthErr : Type} (c : HttpClient) :
    Handler (ExceptT (HttpCallError AuthErr) IO) (HttpWire HttpBody) where
  toFun req := ExceptT.mk do
    match ← c.send req with
    | .error err => pure (.error (.transport err))
    | .ok resp =>
      if resp.status.toCode == 429 then
        pure (.error (.rateLimited (lookupHeader resp.headers "retry-after")))
      else pure (.ok resp)

/-- Derive a flat single-`Except` typed client for a stateless `ApiSpec PUnit PUnit`. -/
def forApi (c : HttpClient) (api : ApiSpec PUnit PUnit)
    (hff : api.isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) :
    api.Server (fun β ↦ IO (Except HttpClientError β)) :=
  toFlatPublicClientAux HttpCallError.decode c.toTypedWireHandler api [] hff

/-- Derive a flat single-`Except` named record client for a stateless `RouteGroup`. -/
def forRoutes {G : Type 1} [inst : RouteGroup.{0} G PUnit PUnit] (c : HttpClient) (g : G)
    (hff : (HasApiSpec.toApiSpec g).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) : PublicClient g :=
  inst.ofAlt (toFlatPublicClientAux HttpCallError.decode c.toTypedWireHandler
    (HasApiSpec.toApiSpec g) [] hff)

end HttpClient

/-- Derive a flat stateless client over `http` for a `VerifiedApi PUnit PUnit`. -/
def _root_.PolyFunServer.Api.VerifiedApi.client (v : VerifiedApi PUnit PUnit)
    (http : HttpClient)
    (hff : v.api.isFocusFree = true := by
      first | rfl | (try dsimp only [VerifiedApi.api, api_spec_simp]; decide)) :
    v.api.Server (fun β ↦ IO (Except HttpClientError β)) :=
  http.forApi v.api hff

/-- Derive a flat stateless loopback client targeting `127.0.0.1:port`. -/
def _root_.PolyFunServer.Api.VerifiedApi.loopbackClient (v : VerifiedApi PUnit PUnit)
    (port : UInt16)
    (hff : v.api.isFocusFree = true := by
      first | rfl | (try dsimp only [VerifiedApi.api, api_spec_simp]; decide)) :
    v.api.Server (fun β ↦ IO (Except HttpClientError β)) :=
  v.client (HttpClient.loopback port) hff

/-- Build `app` and return a zero-socket in-memory flat client for `v`. -/
def _root_.PolyFunServer.Api.VerifiedApi.testClient (v : VerifiedApi PUnit PUnit)
    (app : HttpApp)
    (hff : v.api.isFocusFree = true := by
      first | rfl | (try dsimp only [VerifiedApi.api, api_spec_simp]; decide)) :
    IO (v.api.Server (fun β ↦ IO (Except HttpClientError β))) := do
  pure (v.client (← HttpClient.ofApp app) hff)

/-- Derive a flat stateless named-record client over `http` for a `VerifiedRouteGroup`. -/
def _root_.PolyFunServer.Api.VerifiedRouteGroup.client {G : Type 1}
    [RouteGroup.{0} G PUnit PUnit] (v : VerifiedRouteGroup G PUnit PUnit) (http : HttpClient)
    (hff : (HasApiSpec.toApiSpec v.routes).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) : PublicClient v.routes :=
  http.forRoutes v.routes hff

/-- Derive a flat stateless loopback named-record client targeting `127.0.0.1:port`. -/
def _root_.PolyFunServer.Api.VerifiedRouteGroup.loopbackClient {G : Type 1}
    [RouteGroup.{0} G PUnit PUnit] (v : VerifiedRouteGroup G PUnit PUnit) (port : UInt16)
    (hff : (HasApiSpec.toApiSpec v.routes).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) : PublicClient v.routes :=
  v.client (HttpClient.loopback port) hff

/-- Build `app` and return a zero-socket in-memory named-record client for `v`. -/
def _root_.PolyFunServer.Api.VerifiedRouteGroup.testClient {G : Type 1}
    [RouteGroup.{0} G PUnit PUnit] (v : VerifiedRouteGroup G PUnit PUnit) (app : HttpApp)
    (hff : (HasApiSpec.toApiSpec v.routes).isFocusFree = true := by
      first | rfl | (try dsimp only [api_spec_simp]; decide)) : IO (PublicClient v.routes) :=
  v.client (hff := hff) <$> HttpClient.ofApp app

end PolyFunServer.Http

end

public section

namespace PolyFunServer.Http

/-- Build an `HttpApp` from a kernel-verified stateless route-group type (`TodoApi`) or instance
(`TodoApi.routes`) and its `RouteGroup.Server`, synthesizing `IntoStatelessRoutes` before
`{ ... }`. -/
syntax (name := httpAppOfRoutesTerm) "HttpApp.ofRoutes" term:max term:max : term

end PolyFunServer.Http

end

public meta section

namespace PolyFunServer.Http

open Lean Meta Elab Term

/-- Elaborate `HttpApp.ofRoutes r srv` by synthesizing `IntoStatelessRoutes r` first so `{ ... }`
record literals for `srv` see the concrete `RouteGroup.Record` expected type. -/
@[term_elab PolyFunServer.Http.httpAppOfRoutesTerm]
def elabHttpAppOfRoutes : TermElab := fun stx expectedType? => do
  match stx with
  | `(HttpApp.ofRoutes $r:term $srv:term) =>
    let lamStx ← `(fun s ↦ PolyFunServer.Http.HttpApp.ofRoutesAux $r s)
    let fExpr ← instantiateMVars (← withSynthesize <| elabTerm lamStx none)
    let domTy ← match fExpr with
      | .lam _ d _ _ => pure d
      | _ =>
        match ← whnf (← inferType fExpr) with
        | .forallE _ d _ _ => pure d
        | t => throwErrorAt stx "HttpApp.ofRoutes: expected function type, got {t}"
    let domTy ← Meta.transform domTy fun e ↦ do
      if e.isAppOf ``IntoStatelessRoutes.Group || e.isAppOf ``IntoStatelessRoutes.routeGroup ||
         e.isAppOf ``IntoStatelessRoutes.routes then
        return .visit (← whnf e)
      return .continue
    let srvExpr ← elabTermEnsuringType srv (some domTy)
    let res := match fExpr with
      | .lam _ _ body _ => body.instantiate1 srvExpr
      | _ => mkApp fExpr srvExpr
    ensureHasType expectedType? res
  | _ => throwUnsupportedSyntax

end PolyFunServer.Http

end
