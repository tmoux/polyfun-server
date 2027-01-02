module

public import PolyFunServer.Http.App
public import PolyFunServer.Api.Introspect
public import PolyFunServer.Api.Verify

/-!
# Opt-in OpenAPI 3.1.0 mounting for `HttpApp` (`PolyFunServer.Http.OpenApi`)

Kept outside `PolyFunServer.Http` so callers that do not need introspection pay no extra
elaboration cost. Provides `HasOpenApi` and a unified `HttpApp.withOpenApi`.
-/

public section

namespace PolyFunServer.Http

open Lean PolyFunServer.Schema PolyFunServer.Api

/-- Types that can be rendered as an OpenAPI 3.1.0 JSON document. -/
class HasOpenApi (α : Type 1) where
  /-- Default security scheme used when the caller omits `security`. -/
  defaultSecurity : OpenApiSecurity
  /-- Render `spec` as an OpenAPI 3.1.0 document. -/
  toOpenApi : α → (title version : String) → JsonOptions → OpenApiSecurity → Json

instance {S_in S_out : Type} : HasOpenApi (ApiSpec S_in S_out) where
  defaultSecurity := .none
  toOpenApi api title version opts security :=
    api.toOpenApi title version opts (security != .none)

instance {S_in S_out : Type} : HasOpenApi (VerifiedApi S_in S_out) where
  defaultSecurity := .none
  toOpenApi v title version opts security :=
    v.api.toOpenApi title version opts (security != .none)

instance {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out] :
    HasOpenApi (VerifiedRouteGroup G S_in S_out) where
  defaultSecurity := .none
  toOpenApi v title version opts security :=
    v.api.toOpenApi title version opts (security != .none)

instance {S : Type} : HasOpenApi (VerifiedServiceSpec S) where
  defaultSecurity := .bearer
  toOpenApi svc title version opts security :=
    svc.toOpenApi title version opts security

instance {S : Type} {G₁ G₂ : Type 1} [HasApiSpec G₁ PUnit PUnit] [HasApiSpec G₂ S S]
    {pubRoutes : G₁} {sessRoutes : G₂} :
    HasOpenApi (VerifiedService S pubRoutes sessRoutes) where
  defaultSecurity := .bearer
  toOpenApi svc title version opts security :=
    svc.toOpenApi title version opts security

namespace HttpApp

/-- Mount a static `GET` OpenAPI 3.1.0 document for any `HasOpenApi` specification (`ApiSpec`,
`VerifiedApi`, `VerifiedRouteGroup`, `VerifiedServiceSpec`, or `VerifiedService`). Mount before
outer guards (`withThrottle`, `withCors`, `withSecurityHeaders`) so they wrap this route. -/
def withOpenApi {α : Type 1} [ha : HasOpenApi α] (app : HttpApp) (title version : String)
    (spec : α) (path : List String := ["openapi.json"])
    (opts : JsonOptions := {}) (security : OpenApiSecurity := ha.defaultSecurity) : HttpApp :=
  app.withStaticJsonRoute path (ha.toOpenApi spec title version opts security)

end HttpApp

end PolyFunServer.Http
