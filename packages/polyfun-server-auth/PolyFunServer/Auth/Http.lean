module

public import PolyFunServer.Auth.Http.Codec
public import PolyFunServer.Auth.Http.Bearer
public import PolyFunServer.Auth.Http.Cookie
public import PolyFunServer.Auth.Http.Client
public import PolyFunServer.Auth.Http.Mount
public import PolyFunServer.Auth.Http.Service

/-!
# Opt-in HTTP transport adapter for session-token authentication

Umbrella module re-exporting:
* `PolyFunServer.Auth.Http.Codec`: trie-backed `ApiSpec.toProtocolCodec`,
  `ApiSpec.toProtocol_allBorrow`, re-exported `TokenTextCodec`, and auth-scheme header helpers.
* `PolyFunServer.Auth.Http.Bearer`: `AuthErrorConfig`, `BearerConfig`, `AuthErrorTag`,
  `HttpTokenTransport`, `decodeAuthErrorHeader`, `bearerServerMiddleware`,
  `bearerClientMiddleware`, and round-trip laws.
* `PolyFunServer.Auth.Http.Cookie`: `CookieConfig`, `SameSite`, `CookieAttrs`, `SetCookie`,
  `extractSessionCookie`, `cookieServerMiddleware`, `cookieClientMiddleware`, and round-trip laws.
* `PolyFunServer.Auth.Http.Client`: `PureSessionClientError`, `AuthClientError`,
  `SessionHandle`, `TokenJar`, `Endpoint.callSessionDecode`, `Endpoint.callSession`,
  `Endpoint.callHandle`, `ServiceClient`, `StoredServiceClient`, and `VerifiedService` clients.
* `PolyFunServer.Auth.Http.Mount`: `mountMiddleware`, `mountPublicAndSession`, and disjointness
  soundness theorems.
* `PolyFunServer.Auth.Http.Service`: `SessionServerConfig`, `SessionAuth` (`ofSealer*`,
  `hmac*`), and `HttpApp.ofService`.
-/
