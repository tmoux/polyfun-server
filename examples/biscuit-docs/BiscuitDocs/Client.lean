import PolyFunServer.Auth.Http
import PolyFunServer.Biscuit
import BiscuitDocs.Api

/-! # Typed HTTP client for BiscuitDocs -/

namespace BiscuitDocs

open PolyFunServer.Seal PolyFunServer.Api PolyFunServer.Auth
open PolyFunServer.Http PolyFunServer.Biscuit

/-- Parse an IPv4/IPv6 address literal (or `"localhost"`) into a `Std.Net.IPAddr`. -/
def parseHostAddr (s : String) : Except String Std.Net.IPAddr :=
  if s == "localhost" then .ok (.v4 (.ofParts 127 0 0 1))
  else match parseIpAddr s with
    | some ip => .ok ip
    | none => .error s!"expected IP address or 'localhost', got '{s}'"

/-- Typed HTTP client handle derived directly from `DocShareService`. -/
abbrev DocShareClient : Type :=
  ServiceClient IO BiscuitToken AuthClientError
    PublicRoutes.routes DocShareRoutes.routes

/-- Construct a `DocShareClient` backed by any `HttpClient` (TCP, pool, or in-memory). -/
def DocShareClient.ofHttp (http : HttpClient) (bearer : BearerConfig := {}) : DocShareClient :=
  DocShareService.client TokenTextCodec.biscuitToken http bearer

/-- Bracket an `IO` action with a pooled loopback `DocShareClient`. -/
def DocShareClient.withPooledLoopback {α : Type} (port : UInt16) (f : DocShareClient → IO α)
    (bearer : BearerConfig := {}) : IO α :=
  HttpPool.withPool { client := ClientConfig.loopback port } fun pool ↦
    f (DocShareClient.ofHttp (HttpClient.ofPool pool) bearer)

end BiscuitDocs
