import PolyFunServer.Http
import PolyFunServer.Auth.Http
import PolyFunServer.Biscuit
import BiscuitDocs.Proofs

/-!
# Typed HTTP client for BiscuitDocs

Derives field-named typed clients directly from `publicRoutes` and `docShareRoutes` using
`TokenTextCodec.biscuitToken` over `PolyFunServer.Http.HttpPool` (or one-shot TCP connections).
Also exposes `handleClient` (`ApiGroup.HandleClientFlat`) for compile-time state-tracked
`SessionHandle` calls with zero manual guard annotations.
-/

namespace BiscuitDocs

/-- Parse an IPv4 dotted-quad (or `"localhost"`) into a `Std.Net.IPAddr`. -/
def parseIPv4 (s : String) : Except String Std.Net.IPAddr :=
  if s == "localhost" then
    .ok (.v4 (.ofParts 127 0 0 1))
  else
    let parseOctet (p : String) : Except String UInt8 :=
      match p.toNat? with
      | some n => if n ≤ 255 then .ok (UInt8.ofNat n) else .error s!"invalid IPv4 octet: {p}"
      | none => .error s!"invalid IPv4 octet: {p}"
    match s.splitOn "." with
    | [a, b, c, d] => do
      let oa ← parseOctet a
      let ob ← parseOctet b
      let oc ← parseOctet c
      let od ← parseOctet d
      pure (.v4 (.ofParts oa ob oc od))
    | _ => .error s!"expected IPv4 address or 'localhost', got '{s}'"

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
open PolyFunServer.Seal PolyFunServer.Auth PolyFunServer.Http PolyFunServer.Biscuit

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

/-- Typed HTTP client handle for communicating with BiscuitDocs (or its verifier server). -/
structure DocShareClient where
  /-- TCP client configuration. -/
  http : ClientConfig
  /-- Bearer header layout (must match server). -/
  bearer : BearerConfig := {}
  /-- Optional keep-alive connection pool reused across requests. -/
  pool? : Option HttpPool := none

namespace DocShareClient

/-- Create a loopback client targeting `127.0.0.1:port` (one TCP connection per request). -/
def loopback (port : UInt16) : DocShareClient :=
  { http := ClientConfig.loopback port }

/-- Create a client backed by an existing keep-alive `HttpPool`. -/
def ofPool (pool : HttpPool) (bearer : BearerConfig := {}) : DocShareClient :=
  { http := pool.config.client, bearer := bearer, pool? := some pool }

/-- Bracket an `IO` action with a pooled loopback client. -/
def withPooledLoopback {α : Type} (port : UInt16) (f : DocShareClient → IO α)
    (bearer : BearerConfig := {}) : IO α :=
  HttpPool.withPool { client := ClientConfig.loopback port } fun pool ↦
    f (DocShareClient.ofPool pool bearer)

/-- Execute a raw HTTP wire request. -/
def sendRaw (c : DocShareClient) (req : HttpRequest HttpBody) :
    IO (Except DocClientError (HttpResponse HttpBody)) := do
  let res ← match c.pool? with
    | some pool => pool.send req
    | none => sendHttpRequest c.http req
  match res with
  | .error err => pure (.error (.transport err))
  | .ok resp => pure (.ok resp)

/-- HTTP wire `Handler` mapping transport errors and `429 Too Many Requests`. -/
@[simps]
def wireHandler (c : DocShareClient) : Handler (ExceptT DocClientError IO) (HttpWire HttpBody) where
  toFun req := do
    let resp ← ExceptT.mk (c.sendRaw req)
    if resp.status.toCode == 429 then
      throw (.rateLimited (lookupHeader resp.headers "retry-after"))
    else
      pure resp

/-- Derived field-named public client (`health`, `publicKeys`, `register`). -/
def publicClient (c : DocShareClient) :
    ApiGroup.Client (ExceptT DocClientError IO) ClientError publicRoutes :=
  ApiGroup.toClient publicRoutes ((httpClient publicApi).apply c.wireHandler)

/-- Derived field-named session client (`auth`, `docs`) over `BiscuitToken`. -/
def sessionClient (c : DocShareClient) :
    ApiGroup.SessionClient (ExceptT DocClientError IO) BiscuitToken DocClientError
      docShareRoutes :=
  ApiGroup.toSessionClientWith docShareRoutes c.bearer TokenTextCodec.biscuitToken
    DocClientError.auth
    (fun st err ↦ DocClientError.decode st.toCode (reprStr err))
    c.wireHandler

/-- Derived field-named compile-time state-tracked `SessionHandle` client for `docShareRoutes`. -/
def handleClient (c : DocShareClient) :
    ApiGroup.HandleClientFlat IO BiscuitToken DocClientError docShareRoutes :=
  ApiGroup.toHandleClientFlat docShareRoutes c.bearer TokenTextCodec.biscuitToken
    DocClientError.auth
    (fun st err ↦ DocClientError.decode st.toCode (reprStr err))
    c.wireHandler

/-- Unpack a public API call into `IO (Except DocClientError α)`. -/
def runPublic {α : Type} (act : ExceptT DocClientError IO (Except ClientError α)) :
    IO (Except DocClientError α) := do
  match ← ExceptT.run act with
  | .error e => pure (.error e)
  | .ok (.error err) => pure (.error (.decode 0 (reprStr err)))
  | .ok (.ok a) => pure (.ok a)

/-- Unpack a session transition call, returning `(response, newToken?)`.
Note: drops any rotated token if response decoding fails; call `c.sessionClient` directly
to retain rotated tokens across decode errors. -/
def runTransition {α : Type}
    (act : ExceptT DocClientError IO (Except DocClientError α × Option BiscuitToken)) :
    IO (Except DocClientError (α × Option BiscuitToken)) := do
  match ← ExceptT.run act with
  | .error e => pure (.error e)
  | .ok (.error e, _) => pure (.error e)
  | .ok (.ok a, tok?) => pure (.ok (a, tok?))

/-- Unpack a non-minting `.borrow` call. -/
def runBorrow {α : Type}
    (act : ExceptT DocClientError IO (Except DocClientError α × Option BiscuitToken)) :
    IO (Except DocClientError α) :=
  (·.map Prod.fst) <$> runTransition act

/-- Call `GET /health`. -/
def health (c : DocShareClient) : IO (Except DocClientError PlainText) :=
  runPublic c.publicClient.health

/-- Call `GET /auth/public-keys` and validate into a `BiscuitPublicKeyRing`. -/
def fetchPublicKeys (c : DocShareClient) : IO (Except DocClientError PublicKeyRingResp) :=
  runPublic c.publicClient.publicKeys

/-- Call `POST /auth/register`. -/
def register (c : DocShareClient) (req : RegisterReq) :
    IO (Except DocClientError (Except DocError RegisterResp)) :=
  runPublic (c.publicClient.register req)

/-- Call `POST /auth/login`. Returns `(Except DocError LoginResp, Option BiscuitToken)`. -/
def login (c : DocShareClient) (req : LoginReq) :
    IO (Except DocClientError (Except DocError LoginResp × Option BiscuitToken)) :=
  runTransition (c.sessionClient.auth.login none req)

/-- Call `POST /auth/delegate` (`.spawn`) to mint an independent revocable child Biscuit. -/
def delegate (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role) :
    IO (Except DocClientError (DelegateResp × Option BiscuitToken)) :=
  runTransition (c.sessionClient.auth.delegate (some tok) (uid, role))

/-- Call `POST /auth/logout` (`.consume`) to revoke `tok`. -/
def logout (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role) :
    IO (Except DocClientError (Unit × Option BiscuitToken)) :=
  runTransition (c.sessionClient.auth.logout (some tok) (uid, role))

/-- Call `GET /docs` (`.borrow`). -/
def listDocs (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role) :
    IO (Except DocClientError (OwnedDocList uid)) :=
  runBorrow (c.sessionClient.docs.list (some tok) (uid, role))

/-- Call `POST /docs` (`.borrow`, `201 Created`). -/
def createDoc (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role)
    (req : CreateDocReq) : IO (Except DocClientError (Except DocError (OwnedDoc uid))) :=
  runBorrow (c.sessionClient.docs.create (some tok) (uid, role) req)

/-- Call `GET /docs/:id` (`.borrow`). -/
def getDoc (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role)
    (docId : Nat) : IO (Except DocClientError (Except DocError (OwnedDoc uid))) :=
  runBorrow (c.sessionClient.docs.get (some tok) (uid, role) docId)

/-- Call `PUT /docs/:id` (`.borrow`). -/
def updateDoc (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role)
    (docId : Nat) (req : UpdateDocReq) :
    IO (Except DocClientError (Except DocError (OwnedDoc uid))) :=
  runBorrow (c.sessionClient.docs.update (some tok) (uid, role) docId req)

/-- Call `DELETE /docs/:id` (`.borrow`, `204 No Content`). -/
def deleteDoc (c : DocShareClient) (tok : BiscuitToken) (uid : String) (role : Role)
    (docId : Nat) : IO (Except DocClientError (Except DocError Unit)) :=
  runBorrow (c.sessionClient.docs.delete (some tok) (uid, role) docId)

end DocShareClient

end BiscuitDocs
