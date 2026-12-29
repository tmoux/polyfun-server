module

public import PolyFunServer.Http.App
public import PolyFunServer.Api.Introspect
public import PolyFunServer.Api.Verify

/-!
# Opt-in JSON service manifest mounting for `HttpApp` (`PolyFunServer.Http.OpenApi`)

Kept outside `PolyFunServer.Http` so callers that do not need introspection pay no extra
elaboration cost.
-/

public section

namespace PolyFunServer.Http.HttpApp

open Lean PolyFunServer.Schema PolyFunServer.Api

/-- Mount a static `GET` JSON service manifest for an `ApiSpec`. Mount before outer guards
(`withThrottle`, `withCors`, `withSecurityHeaders`) so they wrap this route. -/
def withOpenApi {S_in S_out : Type} (app : HttpApp) (title version : String)
    (api : ApiSpec S_in S_out) (path : List String := ["openapi.json"])
    (opts : JsonEncodingOptions := {}) : HttpApp :=
  app.withStaticJsonRoute path (api.toJsonManifest title version opts)

/-- Mount a static `GET` JSON service manifest separating a `VerifiedService`'s `publicRoutes`
and `sessionRoutes` to preserve auth boundaries. Mount before outer guards (`withThrottle`,
`withCors`, `withSecurityHeaders`) so they wrap this route. -/
def withServiceOpenApi {S : Type} (app : HttpApp) (title version : String)
    (svc : VerifiedService S) (path : List String := ["openapi.json"])
    (opts : JsonEncodingOptions := {}) : HttpApp :=
  let toArr {A B : Type} (eps : List (MountedEndpoint A B)) :=
    Json.arr (eps.map (MountedEndpoint.toJsonManifest · opts)).toArray
  let doc := Json.mkObj
    [ ("schemaDialect", Json.str "https://json-schema.org/draft/2020-12/schema")
    , ("title", Json.str title), ("version", Json.str version)
    , ("publicRoutes", toArr svc.publicApi.endpoints)
    , ("sessionRoutes", toArr svc.sessionApi.endpoints) ]
  app.withStaticJsonRoute path doc

end PolyFunServer.Http.HttpApp
