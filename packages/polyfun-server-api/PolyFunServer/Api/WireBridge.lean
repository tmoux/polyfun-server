module

public import PolyFunServer.Api.TrieRouter
public import PolyFunServer.Api.Group

/-!
# Stateless HTTP router and client middleware (trie-backed)

Provides polynomial-functor middleware bridging `HttpWire HttpBody` and any stateless
`ApiSpec PUnit PUnit`, compiling a `RouteTrie` once per API:

* `routerMiddleware`: `Middleware (HttpWire HttpBody) api.toPFunctor`.
* `fallibleRouterMiddleware`:
  `Middleware (HttpWire HttpBody) (api.toPFunctor.withExcept HttpError)`.
* `clientCodecMiddleware`:
  `Middleware (api.toPFunctor.withExcept ResponseDecodeError) (HttpWire HttpBody)`.
* `wireBridge`: `Bridge` pairing `routerMiddleware` and `clientCodecMiddleware`.
* `RouteGroup.toWireHandler`, `RouteGroup.FallibleServer`, `RouteGroup.toFallibleWireHandler`.
-/

@[expose] public section

namespace PolyFunServer.Api

universe v

open PFunctor PolyFunServer.Core

/-- Trie-backed server routing middleware for a stateless `ApiSpec PUnit PUnit`.
Compiles `RouteTrie.compile api` once, dispatches incoming HTTP requests via a static
path-prefix trie, and encodes either the typed response or a `RouteError`
(`400` / `404` / `405`). -/
@[simps]
def routerMiddleware (api : ApiSpec PUnit PUnit) :
    Middleware (HttpWire HttpBody) api.toPFunctor :=
  let trie := RouteTrie.compile api
  { toFun := fun req ↦
      match (trie.matchRequestAt PUnit.unit req).toExcept with
      | .error err => FreeM.pure err.toHttpResponse
      | .ok typedReq =>
        FreeM.liftBind (P := api.toPFunctor) typedReq fun resp ↦
          FreeM.pure (api.encodeResponseAt PUnit.unit typedReq resp) }

/-- Trie-backed server routing middleware for handlers that may short-circuit with `HttpError`. -/
@[simps]
def fallibleRouterMiddleware (api : ApiSpec PUnit PUnit) :
    Middleware (HttpWire HttpBody) (api.toPFunctor.withExcept HttpError) :=
  let trie := RouteTrie.compile api
  { toFun := fun req ↦
      match (trie.matchRequestAt PUnit.unit req).toExcept with
      | .error err => FreeM.pure err.toHttpResponse
      | .ok typedReq =>
        FreeM.liftBind (P := api.toPFunctor.withExcept HttpError) typedReq fun
          | .error httpErr => FreeM.pure httpErr.toHttpResponse
          | .ok resp => FreeM.pure (api.encodeResponseAt PUnit.unit typedReq resp) }

/-- Client middleware encoding typed requests onto `HttpWire HttpBody` and decoding responses. -/
@[simps]
def clientCodecMiddleware (api : ApiSpec PUnit PUnit) :
    Middleware (api.toPFunctor.withExcept ResponseDecodeError) (HttpWire HttpBody) where
  toFun typedReq :=
    FreeM.liftBind (P := HttpWire HttpBody) (api.encodeRequestAt PUnit.unit typedReq) fun resp ↦
      match api.decodeResponseAt PUnit.unit typedReq resp with
      | .ok val => FreeM.pure (.ok val)
      | .error err => FreeM.pure (.error (.decodeError (reprStr err)))

/-- Stateless HTTP bridge pairing `routerMiddleware` and `clientCodecMiddleware`. -/
def wireBridge (api : ApiSpec PUnit PUnit) :
    Bridge (api.toPFunctor.withExcept ResponseDecodeError) (HttpWire HttpBody)
      api.toPFunctor PUnit where
  server := routerMiddleware api
  client := Handler.Stateful.lift (clientCodecMiddleware api)

/-- Compile a stateless `RouteGroup.Server` into a full HTTP wire handler via
`routerMiddleware`. -/
def RouteGroup.toWireHandler {G : Type 1} [RouteGroup.{v} G PUnit PUnit]
    {m : Type → Type v} [Monad m] {g : G} (srv : RouteGroup.Server m g) :
    Handler m (HttpWire HttpBody) :=
  Middleware.wrap (routerMiddleware (HasApiSpec.toApiSpec g)) (RouteGroup.toPFunctorHandler srv)

/-- Named stateless handler record whose endpoints run in `ExceptT HttpError m`. -/
abbrev RouteGroup.FallibleServer {G : Type 1} [RouteGroup.{v} G PUnit PUnit]
    (m : Type → Type v) (g : G) : Type v :=
  RouteGroup.Server (ExceptT HttpError m) g

/-- Compile a stateless `RouteGroup.FallibleServer` into a full HTTP wire handler via
`fallibleRouterMiddleware` and `Handler.exceptAnswers`. -/
def RouteGroup.toFallibleWireHandler {G : Type 1} [RouteGroup.{v} G PUnit PUnit]
    {m : Type → Type v} [Monad m] {g : G} (srv : RouteGroup.FallibleServer m g) :
    Handler m (HttpWire HttpBody) :=
  Middleware.wrap (fallibleRouterMiddleware (HasApiSpec.toApiSpec g))
    (Handler.exceptAnswers (RouteGroup.toPFunctorHandler srv))

end PolyFunServer.Api
