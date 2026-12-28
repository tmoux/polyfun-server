module

public import PolyFunServer.Auth.Http.Codec
public import PolyFunServer.Auth.Http.Bearer
public import PolyFunServer.Auth.Http.Client
public import PolyFunServer.Auth.Http.Mount

/-!
# Opt-in HTTP transport adapter for session-token authentication

Umbrella module re-exporting:
* `PolyFunServer.Auth.Http.Codec`: trie-backed `ApiSpec.toProtocolCodec`,
  `ApiSpec.toProtocol_allBorrow`, re-exported `TokenTextCodec`, and auth-scheme header helpers.
* `PolyFunServer.Auth.Http.Bearer`: `BearerConfig`, `AuthErrorTag`, `bearerServerMiddleware`,
  `bearerClientMiddleware`, and `401`/`403`/`404`/`405`/`400` round-trip theorems.
* `PolyFunServer.Auth.Http.Client`: unified `SessionHandle`, `SessionT`, curried
  `Transition`-driven `ApiGroup.SessionClient`, flat public clients, and `ServiceClient`.
* `PolyFunServer.Auth.Http.Mount`: trie-backed `mountMiddleware`, `mountPublicAndSession`, and
  `ApiSpec.DisjointWith` soundness theorems.
-/
