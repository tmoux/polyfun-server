module

public import PolyFunServer.Api.Soundness.Parts
public import PolyFunServer.Api.Soundness.Route
public import PolyFunServer.Api.Soundness.Middleware

/-!
# Soundness and well-formedness theorems for `PolyFunServer.Api`

Umbrella module re-exporting:
* `PolyFunServer.Api.Soundness.Parts`: request-part lawfulness and `decodeParts_encodeParts`.
* `PolyFunServer.Api.Soundness.Route`: `Endpoint.Lawful`, `ApiSpec.Lawful`, `wellFormedAt`,
  `matchRequestAt_encodeRequestAt`, and `decodeResponseAt_encodeResponseAt`.
* `PolyFunServer.Api.Soundness.Middleware`: `clientCodecMiddleware_wrap_routerMiddleware` and
  charge bounds.
-/
