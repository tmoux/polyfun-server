module

public import PolyFunServer.Api.Soundness.Parts
public import PolyFunServer.Api.Soundness.Route
public import PolyFunServer.Api.Soundness.Middleware

/-!
# Soundness and well-formedness theorems for `PolyFunServer.Api`

Umbrella module re-exporting:
* `PolyFunServer.Api.Soundness.Parts`: request-part lawfulness and `decodeParts_encodeParts`.
* `PolyFunServer.Api.Soundness.Route`: `Endpoint.Lawful`, `ApiSpec.Lawful`, `WellFormedAt`,
  `matchRequestAt_encodeRequestAt`, and `decodeResponseAt_encodeResponseAt`.
* `PolyFunServer.Api.Soundness.Middleware`: `httpClient_apply_httpServer`, charge bounds,
  and `Endpoint.focusLensEquiv`.
-/
