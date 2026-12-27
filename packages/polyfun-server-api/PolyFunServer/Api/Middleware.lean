module

public import PolyFunServer.Api.Route
public import PolyFunServer.Api.Group

/-!
# Stateless HTTP router and client middleware

Provides polynomial-functor middleware bridging `HttpWire HttpBody` and any
stateless `ApiSpec PUnit PUnit`:

* `httpServer`: `Middleware (HttpWire HttpBody) api.toPFunctor`.
* `httpServerExcept`: `Middleware (HttpWire HttpBody) (api.toPFunctor.withExcept HttpError)`,
  composing directly with `PFunctor.Handler.exceptAnswers` (`Server.ofExceptT`) for
  ad-hoc `ExceptT HttpError m` handlers.
* `httpClient`: `Middleware (api.toPFunctor.withExcept ClientError) (HttpWire HttpBody)`.
* `httpAdapter`: `Adapter` pairing `httpServer` and `httpClient`.
* `ApiGroup.toHttpServer`, `ApiGroup.ServerExcept`, `ApiGroup.toHttpServerExcept`: direct
  record-backed stateless server compilation (including `ExceptT HttpError m` short-circuiting).
-/

@[expose] public section

namespace PolyFunServer.Api

universe v

open PFunctor PolyFunServer.Core

/-- Server routing middleware for a stateless `ApiSpec PUnit PUnit`.
Matches incoming HTTP requests, calls the typed API handler once on match, and
encodes either the typed response or a `RouteError` (`400` / `404` / `405`). -/
@[simps]
def httpServer (api : ApiSpec PUnit PUnit) :
    Middleware (HttpWire HttpBody) api.toPFunctor where
  toFun req :=
    match (api.matchRequestAt PUnit.unit req).toExcept with
    | .error err => FreeM.pure err.toHttpResponse
    | .ok typedReq =>
      FreeM.liftBind (P := api.toPFunctor) typedReq fun resp ↦
        FreeM.pure (api.encodeResponseAt PUnit.unit typedReq resp)

/-- Server routing middleware for handlers that may short-circuit with `HttpError`
(via `Handler.exceptAnswers` / `Server.ofExceptT`). -/
@[simps]
def httpServerExcept (api : ApiSpec PUnit PUnit) :
    Middleware (HttpWire HttpBody) (api.toPFunctor.withExcept HttpError) where
  toFun req :=
    match (api.matchRequestAt PUnit.unit req).toExcept with
    | .error err => FreeM.pure err.toHttpResponse
    | .ok typedReq =>
      FreeM.liftBind (P := api.toPFunctor.withExcept HttpError) typedReq fun
        | .error httpErr => FreeM.pure httpErr.toHttpResponse
        | .ok resp => FreeM.pure (api.encodeResponseAt PUnit.unit typedReq resp)

/-- Client middleware encoding typed requests of a stateless `ApiSpec PUnit PUnit`
onto `HttpWire HttpBody` and decoding wire responses back into typed responses. -/
@[simps]
def httpClient (api : ApiSpec PUnit PUnit) :
    Middleware (api.toPFunctor.withExcept ClientError) (HttpWire HttpBody) where
  toFun typedReq :=
    FreeM.liftBind (P := HttpWire HttpBody) (api.encodeRequestAt PUnit.unit typedReq) fun resp ↦
      match api.decodeResponseAt PUnit.unit typedReq resp with
      | .ok val => FreeM.pure (.ok val)
      | .error err => FreeM.pure (.error (.decodeError (reprStr err)))

/-- Stateless HTTP adapter pairing `httpServer` and `httpClient`. -/
def httpAdapter (api : ApiSpec PUnit PUnit) :
    Adapter (api.toPFunctor.withExcept ClientError) (HttpWire HttpBody) api.toPFunctor PUnit where
  server := httpServer api
  client := Handler.Stateful.lift (httpClient api)

/-- Compile a stateless `ApiGroup.Server` into a full HTTP wire handler via `httpServer`. -/
def ApiGroup.toHttpServer {G : Type 1} [ApiGroup.{v} G PUnit PUnit]
    {m : Type → Type v} [Monad m] {g : G} (srv : ApiGroup.Server m g) :
    Handler m (HttpWire HttpBody) :=
  (httpServer (HasApiSpec.toApiSpec g)).apply (ApiGroup.toPFunctorHandler srv)

/-- Named stateless handler record whose endpoints run in `ExceptT HttpError m`. -/
abbrev ApiGroup.ServerExcept {G : Type 1} [ApiGroup.{v} G PUnit PUnit]
    (m : Type → Type v) (g : G) : Type v :=
  ApiGroup.Server (ExceptT HttpError m) g

/-- Compile a stateless `ApiGroup.ServerExcept` into a full HTTP wire handler via
`httpServerExcept` and `Handler.exceptAnswers`, allowing any endpoint to short-circuit with an
`HttpError`. -/
def ApiGroup.toHttpServerExcept {G : Type 1} [ApiGroup.{v} G PUnit PUnit]
    {m : Type → Type v} [Monad m] {g : G} (srv : ApiGroup.ServerExcept m g) :
    Handler m (HttpWire HttpBody) :=
  (httpServerExcept (HasApiSpec.toApiSpec g)).apply
    (Handler.exceptAnswers (ApiGroup.toPFunctorHandler srv))

end PolyFunServer.Api
