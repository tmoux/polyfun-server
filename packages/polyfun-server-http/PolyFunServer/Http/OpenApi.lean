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

/-- Mount a static `GET` OpenAPI 3.1.0 document for an `ApiSpec`. Mount before outer guards
(`withThrottle`, `withCors`, `withSecurityHeaders`) so they wrap this route. -/
def withOpenApi {S_in S_out : Type} (app : HttpApp) (title version : String)
    (api : ApiSpec S_in S_out) (path : List String := ["openapi.json"])
    (opts : JsonEncodingOptions := {}) : HttpApp :=
  app.withStaticJsonRoute path (api.toOpenApi title version opts)

/-- Mount a static `GET` OpenAPI 3.1.0 document for a `VerifiedService`, marking session routes
with the configured `OpenApiSecurity` scheme (default `bearerAuth`). Mount before outer guards
(`withThrottle`, `withCors`, `withSecurityHeaders`) so they wrap this route. -/
def withServiceOpenApi {S : Type} (app : HttpApp) (title version : String)
    (svc : VerifiedService S) (path : List String := ["openapi.json"])
    (opts : JsonEncodingOptions := {}) (security : OpenApiSecurity := .bearer) : HttpApp :=
  app.withStaticJsonRoute path (svc.toOpenApi title version opts security)

end PolyFunServer.Http.HttpApp
