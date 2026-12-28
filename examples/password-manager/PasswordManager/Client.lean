module

public import PolyFunServer.Http
public import PolyFunServer.Auth.Http
public import PasswordManager.Api

/-!
# Typed HTTP client for the password manager

Wraps `HttpClient` and `ServiceClient` over `PublicRoutes` and `VaultRoutes` with `429 Retry-After`
mapping and typed `VaultClientError` errors.
-/

@[expose] public section

namespace PasswordManager

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Http

/-- Errors returned by the typed password-manager HTTP client. -/
inductive VaultClientError where
  /-- Low-level TCP or HTTP/1.1 transport failure. -/
  | transport (err : TransportError)
  /-- Protocol-level authentication or routing error (`401`/`403`/`404`/`405`/`409`). -/
  | auth (err : AuthError String RouteError)
  /-- Server returned `429 Too Many Requests` with optional `retry-after`. -/
  | rateLimited (retryAfter : Option String)
  /-- Response payload failed typed decoding (or unexpected HTTP status). -/
  | decode (status : UInt16) (detail : String)
  deriving Repr

/-- Typed HTTP client handle backed by `HttpClient` (one-shot TCP, pooled, or in-memory). -/
structure VaultClient where
  /-- Underlying wire-level HTTP client facade. -/
  http : HttpClient
  /-- Bearer header layout (must match server's `BearerConfig`). -/
  bearer : BearerConfig := {}

namespace VaultClient

/-- Create a client targeting `127.0.0.1:port` using one TCP connection per request. -/
def loopback (port : UInt16) : VaultClient :=
  { http := HttpClient.ofConfig (ClientConfig.loopback port) }

/-- Create a client backed by an existing keep-alive `HttpPool`. -/
def ofPool (pool : HttpPool) (bearer : BearerConfig := {}) : VaultClient :=
  { http := HttpClient.ofPool pool, bearer := bearer }

/-- Bracket an `IO` action with a loopback `VaultClient` backed by an `HttpPool`. -/
def withPooledLoopback {α : Type} (port : UInt16) (f : VaultClient → IO α)
    (bearer : BearerConfig := {}) : IO α :=
  HttpPool.withPool { client := ClientConfig.loopback port } fun pool ↦
    f (VaultClient.ofPool pool bearer)

/-- Execute a raw HTTP wire request and surface transport failures as `VaultClientError`. -/
def sendRaw (c : VaultClient) (req : HttpRequest HttpBody) :
    IO (Except VaultClientError (HttpResponse HttpBody)) := do
  pure ((← c.http.send req).mapError .transport)

/-- HTTP wire `Handler` mapping transport failures and `429 Too Many Requests`. -/
@[simps]
def wireHandler (c : VaultClient) : Handler (ExceptT VaultClientError IO) (HttpWire HttpBody) where
  toFun req := do
    let resp ← ExceptT.mk (c.sendRaw req)
    if resp.status.toCode == 429 then
      throw (.rateLimited (lookupHeader resp.headers "retry-after"))
    else
      pure resp

/-- Unified typed client over `PublicRoutes` and `VaultRoutes`.

Note: on response decode failure for `.consume`/`.spawn` endpoints, `ExceptT` drops any rotated
successor token; callers requiring recovery should use `Endpoint.callHandleRecover` or
`Endpoint.callOpticHandleRecover`. -/
def serviceClient (c : VaultClient) :
    ServiceClient IO KeyedToken VaultClientError PublicRoutes.routes VaultRoutes.routes :=
  ServiceClient.ofGroups PublicRoutes.routes VaultRoutes.routes c.bearer TokenTextCodec.keyedToken
    VaultClientError.auth
    (fun st err ↦ VaultClientError.decode st.toCode (reprStr err))
    c.wireHandler

/-- Run a state-advancing session call and unpack the response alongside the optional token. -/
def unpackPair {S α : Type} {s : α → S}
    (act : ExceptT VaultClientError IO ((r : α) × SessionHandle KeyedToken (s r))) :
    IO (Except VaultClientError (α × Option KeyedToken)) :=
  (·.map fun p ↦ (p.1, p.2.token)) <$> act.run

/-- Call `GET /health`. -/
def health (c : VaultClient) : IO (Except VaultClientError PlainText) :=
  c.serviceClient.pub.health.run

/-- Call `POST /register`. -/
def register (c : VaultClient) (reqBody : RegisterReq) :
    IO (Except VaultClientError (Except VaultError RegisterResp)) :=
  (c.serviceClient.pub.register reqBody).run

/-- Call `POST /auth/login` (in `.unauth`). -/
def login (c : VaultClient) (req : LoginReq) :
    IO (Except VaultClientError (Except VaultError LoginResp × Option KeyedToken)) :=
  unpackPair (c.serviceClient.session.auth.login (.init KeyedToken SessionState.unauth) req)

/-- Call `POST /auth/mfa` (in `.mfaPending uid _`). -/
def verifyMfa (c : VaultClient) (tok : KeyedToken) (uid : String) (req : MfaReq) :
    IO (Except VaultClientError (Except VaultError MfaResp × Option KeyedToken)) :=
  unpackPair (c.serviceClient.session.auth.mfa
    (.ofToken (SessionState.mfaPending uid maxMfaAttempts) tok) req)

/-- Call `POST /auth/logout` (in any authenticated state, `.consume`). -/
def logout (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (Option KeyedToken)) :=
  (·.map fun p ↦ p.2.token) <$>
    (c.serviceClient.session.auth.logout (.ofToken (SessionState.active uid) tok)).run

/-- Call `GET /vault/entries` (`.borrow`). -/
def listEntries (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (OwnedEntries uid)) :=
  (c.serviceClient.session.entries.list (.ofToken (SessionState.active uid) tok)).run

/-- Call `POST /vault/entries` (`.borrow`). -/
def createEntry (c : VaultClient) (tok : KeyedToken) (uid : String) (req : CreateEntryReq) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  (c.serviceClient.session.entries.create (.ofToken (SessionState.active uid) tok) req).run

/-- Call `GET /vault/entries/:id` (`.borrow`). -/
def getEntry (c : VaultClient) (tok : KeyedToken) (uid : String) (entryId : Nat) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  (c.serviceClient.session.entries.get (.ofToken (SessionState.active uid) tok) entryId).run

/-- Call `PUT /vault/entries/:id` (`.borrow`). -/
def updateEntry (c : VaultClient) (tok : KeyedToken) (uid : String)
    (entryId : Nat) (req : UpdateEntryReq) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  (c.serviceClient.session.entries.update
    (.ofToken (SessionState.active uid) tok) entryId req).run

/-- Call `DELETE /vault/entries/:id` (`.borrow`). -/
def deleteEntry (c : VaultClient) (tok : KeyedToken) (uid : String) (entryId : Nat) :
    IO (Except VaultClientError (Except VaultError Unit)) :=
  (c.serviceClient.session.entries.delete (.ofToken (SessionState.active uid) tok) entryId).run

/-- Call `POST /vault/lock` (`.consume`). -/
def lock (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (Option KeyedToken)) :=
  (·.map fun p ↦ p.2.token) <$>
    (c.serviceClient.session.lifecycle.lock (.ofToken (SessionState.active uid) tok)).run

/-- Call `POST /vault/unlock` (`.consumeOnOk?`). -/
def unlock (c : VaultClient) (tok : KeyedToken) (uid : String) (req : UnlockReq) :
    IO (Except VaultClientError (Except VaultError Unit × Option KeyedToken)) :=
  unpackPair (c.serviceClient.session.lifecycle.unlock
    (.ofToken (SessionState.locked uid) tok) req)

/-- Call `POST /vault/step-up` (`.consumeOnOk?`). -/
def stepUp (c : VaultClient) (tok : KeyedToken) (uid : String) (req : UnlockReq) :
    IO (Except VaultClientError (Except VaultError Unit × Option KeyedToken)) :=
  unpackPair (c.serviceClient.session.lifecycle.stepUp
    (.ofToken (SessionState.active uid) tok) req)

/-- Call `POST /vault/export` (`.consume`). -/
def exportVault (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (OwnedExport uid × Option KeyedToken)) :=
  unpackPair (c.serviceClient.session.lifecycle.exportVault
    (.ofToken (SessionState.stepUp uid) tok))

end VaultClient

end PasswordManager
