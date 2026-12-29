module

public import PolyFunServer.Auth.Http
public import PasswordManager.Api

/-! # Typed HTTP client for the password manager -/

@[expose] public section

namespace PasswordManager
open PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Http

/-- Typed HTTP client handle derived directly from `VaultService`. -/
abbrev VaultClient : Type :=
  ServiceClient IO KeyedToken AuthClientError
    PublicRoutes.routes VaultRoutes.routes

/-- Construct a `VaultClient` backed by any `HttpClient` (TCP, pool, or in-memory). -/
def VaultClient.ofHttp (http : HttpClient) (bearer : BearerConfig := {}) : VaultClient :=
  VaultService.client TokenTextCodec.keyedToken http bearer

/-- Construct a loopback `VaultClient` targeting `127.0.0.1:port`. -/
def VaultClient.loopback (port : UInt16) : VaultClient :=
  VaultClient.ofHttp (HttpClient.ofConfig (ClientConfig.loopback port))

/-- Bracket an `IO` action with a pooled loopback `VaultClient`. -/
def VaultClient.withPooledLoopback {α : Type} (port : UInt16) (f : VaultClient → IO α)
    (bearer : BearerConfig := {}) : IO α :=
  HttpPool.withPool { client := ClientConfig.loopback port } fun pool ↦
    f (VaultClient.ofHttp (HttpClient.ofPool pool) bearer)

end PasswordManager
