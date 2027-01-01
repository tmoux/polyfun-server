module

public import PolyFunServer.Auth.Http.Codec
public import PolyFunServer.Auth.Http.Bearer
public import PolyFunServer.Auth.Http.Cookie
public import PolyFunServer.Auth.Http.Client
public import PolyFunServer.Auth.Http.Mount

/-!
# Opt-in HTTP transport adapter for session-token authentication

Umbrella module re-exporting:
* `PolyFunServer.Auth.Http.Codec`: trie-backed `ApiSpec.toProtocolCodec`,
  `ApiSpec.toProtocol_allBorrow`, re-exported `TokenTextCodec`, and auth-scheme header helpers.
* `PolyFunServer.Auth.Http.Bearer`: `BearerConfig`, `AuthErrorTag`, `TokenWireCodec`,
  `decodeAuthErrorHeader`, `bearerServerMiddleware`, `bearerClientMiddleware`, and round-trip laws.
* `PolyFunServer.Auth.Http.Cookie`: `CookieConfig`, `SameSite`, `CookieAttrs`, `SetCookie`,
  `extractSessionCookie`, `cookieServerMiddleware`, `cookieClientMiddleware`, and round-trip laws.
* `PolyFunServer.Auth.Http.Client`: `SessionHandle`, `Endpoint.callHandleRecover`, flat
  `RespFamily`-driven `ServiceClient`, and `VerifiedServiceGroup` bearer/cookie clients.
* `PolyFunServer.Auth.Http.Mount`: `mountMiddleware`, `mountPublicAndSession`,
  `ApiSpec.DisjointWith`, `ServiceRuntimeConfig`, `SessionAuth` (`hmac`, `hmacKeyRing`,
  `hmacCookie`, `hmacKeyRingCookie`), and `HttpApp.ofService`.
-/
