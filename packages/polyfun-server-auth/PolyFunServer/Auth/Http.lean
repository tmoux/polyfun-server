module

public import PolyFunServer.Auth.Http.Codec
public import PolyFunServer.Auth.Http.Bearer
public import PolyFunServer.Auth.Http.SessionClient
public import PolyFunServer.Auth.Http.SessionHandle
public import PolyFunServer.Auth.Http.Mount

/-!
# HTTP transport adapter for session-token authentication

Umbrella module re-exporting:
* `PolyFunServer.Auth.Http.Codec`: `ApiSpec.toProtocolCodec`, `TokenTextCodec` (`sealedToken`,
  `keyedToken`), and auth-scheme header helpers.
* `PolyFunServer.Auth.Http.Bearer`: `BearerConfig`, `bearerServerMiddleware`,
  `bearerClientMiddleware`, and `401`/`403`/`404`/`405`/`400` round-trip theorems.
* `PolyFunServer.Auth.Http.SessionClient`: `ApiSpec.toSessionClient` and `ApiGroup.SessionClient`.
* `PolyFunServer.Auth.Http.SessionHandle`: compile-time state-tracked `SessionHandle Tok s`.
* `PolyFunServer.Auth.Http.Mount`: `mountPublicAndSession`, `ApiSpec.DisjointWith`,
  `AuthInfra.concurrentRef`, and `mkServerBackend`.
-/
