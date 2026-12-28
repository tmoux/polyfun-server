import PolyFunServer.Http
import PolyFunServer.Auth.Http
import PolyFunServer.Biscuit
import BiscuitDocs.Api

/-!
# Typed HTTP client for BiscuitDocs

Wraps `HttpClient` and `ServiceClient` over `PublicRoutes` and `DocShareRoutes` using
`TokenTextCodec.biscuitToken`, delegating host parsing to `PolyFunServer.Api.parseIpAddr`.
-/

namespace BiscuitDocs

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
open PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Http PolyFunServer.Biscuit

/-- Parse an IPv4/IPv6 address literal (or `"localhost"`) into a `Std.Net.IPAddr`. -/
def parseHostAddr (s : String) : Except String Std.Net.IPAddr :=
  if s == "localhost" then
    .ok (.v4 (.ofParts 127 0 0 1))
  else
    match parseIpAddr s with
    | some ip => .ok ip
    | none => .error s!"expected IP address or 'localhost', got '{s}'"

/-- Errors returned by the typed BiscuitDocs HTTP client. -/
inductive DocClientError where
  /-- Low-level TCP or HTTP/1.1 transport failure. -/
  | transport (err : TransportError)
  /-- Protocol-level authentication/state error (`401`/`403`/`404`/`405`/`409`). -/
  | auth (err : AuthError String RouteError)
  /-- Server returned `429 Too Many Requests` with optional `retry-after`. -/
  | rateLimited (retryAfter : Option String)
  /-- Response payload failed typed decoding. -/
  | decode (status : UInt16) (detail : String)
  deriving Repr

/-- Typed HTTP client handle backed by `HttpClient` (one-shot TCP, pooled, or in-memory). -/
structure DocShareClient where
  /-- Underlying wire-level HTTP client facade. -/
  http : HttpClient
  /-- Bearer header layout (must match server). -/
  bearer : BearerConfig := {}

namespace DocShareClient

/-- Create a loopback client targeting `127.0.0.1:port` (one TCP connection per request). -/
def loopback (port : UInt16) : DocShareClient :=
  { http := HttpClient.ofConfig (ClientConfig.loopback port) }

/-- Create a client backed by an existing keep-alive `HttpPool`. -/
def ofPool (pool : HttpPool) (bearer : BearerConfig := {}) : DocShareClient :=
  { http := HttpClient.ofPool pool, bearer := bearer }

/-- Bracket an `IO` action with a pooled loopback client. -/
def withPooledLoopback {α : Type} (port : UInt16) (f : DocShareClient → IO α)
    (bearer : BearerConfig := {}) : IO α :=
  HttpPool.withPool { client := ClientConfig.loopback port } fun pool ↦
    f (DocShareClient.ofPool pool bearer)

/-- Execute a raw HTTP wire request. -/
def sendRaw (c : DocShareClient) (req : HttpRequest HttpBody) :
    IO (Except DocClientError (HttpResponse HttpBody)) := do
  pure ((← c.http.send req).mapError .transport)

/-- HTTP wire `Handler` mapping transport errors and `429 Too Many Requests`. -/
@[simps]
def wireHandler (c : DocShareClient) : Handler (ExceptT DocClientError IO) (HttpWire HttpBody) where
  toFun req := do
    let resp ← ExceptT.mk (c.sendRaw req)
    if resp.status.toCode == 429 then
      throw (.rateLimited (lookupHeader resp.headers "retry-after"))
    else
      pure resp

/-- Unified typed client over `PublicRoutes` and `DocShareRoutes`.

Note: on response decode failure for `.consume`/`.spawn` endpoints, `ExceptT` drops any rotated
successor token; callers that must recover rotated tokens should use `Endpoint.callHandleRecover`
or `Endpoint.callOpticHandleRecover`. -/
def serviceClient (c : DocShareClient) :
    ServiceClient IO BiscuitToken DocClientError PublicRoutes.routes DocShareRoutes.routes :=
  ServiceClient.ofGroups PublicRoutes.routes DocShareRoutes.routes c.bearer
    TokenTextCodec.biscuitToken DocClientError.auth
    (fun st err ↦ DocClientError.decode st.toCode (reprStr err))
    c.wireHandler

private def unpackPair {S α : Type} {s : α → S}
    (act : ExceptT DocClientError IO ((r : α) × SessionHandle BiscuitToken (s r))) :
    IO (Except DocClientError (α × Option BiscuitToken)) :=
  (·.map fun p ↦ (p.1, p.2.token)) <$> act.run

/-- Call `GET /health`. -/
def health (c : DocShareClient) : IO (Except DocClientError PlainText) :=
  c.serviceClient.pub.health.run

/-- Call `GET /auth/public-keys` and return active/retired public keys. -/
def fetchPublicKeys (c : DocShareClient) : IO (Except DocClientError PublicKeyRingResp) :=
  c.serviceClient.pub.publicKeys.run

/-- Call `POST /auth/register`. -/
def register (c : DocShareClient) (req : RegisterReq) :
    IO (Except DocClientError (Except DocError RegisterResp)) :=
  (c.serviceClient.pub.register req).run

/-- Call `POST /auth/login`. Returns `(Except DocError LoginResp, Option BiscuitToken)`. -/
def login (c : DocShareClient) (req : LoginReq) :
    IO (Except DocClientError (Except DocError LoginResp × Option BiscuitToken)) :=
  unpackPair (c.serviceClient.session.auth.login (.init BiscuitToken DocSessionState.unauth) req)

/-- Call `POST /auth/delegate` (`.spawn`) to mint an independent revocable child Biscuit. -/
def delegate (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role) :
    IO (Except DocClientError (DelegateResp × Option BiscuitToken)) :=
  unpackPair (c.serviceClient.session.auth.delegate
    (.ofToken (DocSessionState.active uid role) tok))

/-- Call `POST /auth/logout` (`.consume`) to revoke `tok`. -/
def logout (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role) :
    IO (Except DocClientError (Unit × Option BiscuitToken)) :=
  unpackPair (c.serviceClient.session.auth.logout
    (.ofToken (DocSessionState.active uid role) tok))

/-- Call `GET /docs` (`.borrow`). -/
def listDocs (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role) :
    IO (Except DocClientError (OwnedDocList uid)) :=
  (c.serviceClient.session.docs.list (.ofToken (DocSessionState.active uid role) tok)).run

/-- Call `POST /docs` (`.borrow`, `201 Created`). -/
def createDoc (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role)
    (req : CreateDocReq) : IO (Except DocClientError (Except DocError (OwnedDoc uid))) :=
  (c.serviceClient.session.docs.create (.ofToken (DocSessionState.active uid role) tok) req).run

/-- Call `GET /docs/:id` (`.borrow`). -/
def getDoc (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role)
    (docId : Nat) : IO (Except DocClientError (Except DocError (OwnedDoc uid))) :=
  (c.serviceClient.session.docs.get (.ofToken (DocSessionState.active uid role) tok) docId).run

/-- Call `PUT /docs/:id` (`.borrow`). -/
def updateDoc (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role)
    (docId : Nat) (req : UpdateDocReq) :
    IO (Except DocClientError (Except DocError (OwnedDoc uid))) :=
  (c.serviceClient.session.docs.update
    (.ofToken (DocSessionState.active uid role) tok) docId req).run

/-- Call `DELETE /docs/:id` (`.borrow`, `204 No Content`). -/
def deleteDoc (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role)
    (docId : Nat) : IO (Except DocClientError (Except DocError Unit)) :=
  (c.serviceClient.session.docs.delete (.ofToken (DocSessionState.active uid role) tok) docId).run

end DocShareClient

end BiscuitDocs
