module

public import PolyFunServer.Http
public import PolyFunServer.Auth.Http
public import PasswordManager.Proofs

/-!
# Typed HTTP client for the password manager

Derives a single unified `ServiceClient` over `publicRoutes` and `vaultRoutes` backed by either
`PolyFunServer.Http.sendHttpRequest` or a keep-alive `PolyFunServer.Http.HttpPool`. Automatically
encodes requests, intercepts `429 Too Many Requests`, attaches `Authorization: Bearer <token>`,
tracks protocol states through `SessionHandle`, and decodes typed `Except VaultError` and
ownership-refined responses.
-/

@[expose] public section

namespace PasswordManager

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Http

/-- Errors returned by the typed password-manager HTTP client. -/
inductive VaultClientError where
  /-- Low-level TCP or HTTP/1.1 transport failure. -/
  | transport (err : TransportError)
  /-- Protocol-level authentication/state error (`401`/`403`/`404`/`405`/`409`). -/
  | auth (err : AuthError String RouteError)
  /-- Server returned `429 Too Many Requests` with `retryAfter`. -/
  | rateLimited (retryAfter : Option String)
  /-- Response payload failed typed decoding (or unexpected HTTP status). -/
  | decode (status : UInt16) (detail : String)
  deriving Repr

/-- Typed HTTP client handle for communicating with a password-manager server. -/
structure VaultClient where
  /-- TCP client configuration (`host`, `port`, timeouts). -/
  http : ClientConfig
  /-- Bearer header layout (must match server's `BearerConfig`). -/
  bearer : BearerConfig := {}
  /-- Optional keep-alive connection pool reused across requests. -/
  pool? : Option HttpPool := none

namespace VaultClient

/-- Create a client targeting `127.0.0.1:port` using one TCP connection per request. -/
def loopback (port : UInt16) : VaultClient :=
  { http := ClientConfig.loopback port }

/-- Create a client backed by an existing keep-alive `HttpPool`. -/
def ofPool (pool : HttpPool) (bearer : BearerConfig := {}) : VaultClient :=
  { http := pool.config.client, bearer := bearer, pool? := some pool }

/-- Bracket an `IO` action with a loopback `VaultClient` backed by an `HttpPool`. -/
def withPooledLoopback {α : Type} (port : UInt16) (f : VaultClient → IO α)
    (bearer : BearerConfig := {}) : IO α :=
  HttpPool.withPool { client := ClientConfig.loopback port } fun pool ↦
    f (VaultClient.ofPool pool bearer)

/-- Execute a raw HTTP wire request (via `pool?` when present) and surface transport errors as
`VaultClientError`. -/
def sendRaw (c : VaultClient) (req : HttpRequest HttpBody) :
    IO (Except VaultClientError (HttpResponse HttpBody)) := do
  let res ← match c.pool? with
    | some pool => pool.send req
    | none => sendHttpRequest c.http req
  match res with
  | .error err => pure (.error (.transport err))
  | .ok resp => pure (.ok resp)

/-- HTTP wire `Handler` in `ExceptT VaultClientError IO` that maps transport failures and
short-circuits `429 Too Many Requests` into `VaultClientError.rateLimited`. -/
@[simps]
def wireHandler (c : VaultClient) : Handler (ExceptT VaultClientError IO) (HttpWire HttpBody) where
  toFun req := do
    let resp ← ExceptT.mk (c.sendRaw req)
    if resp.status.toCode == 429 then
      throw (.rateLimited (lookupHeader resp.headers "retry-after"))
    else
      pure resp

/-- Unified typed client over `publicRoutes` and `vaultRoutes`.

Note: on response decode failure for `.consume`/`.spawn` endpoints, `ExceptT` drops any rotated
successor token; callers that must recover rotated tokens should use `Endpoint.callHandleRecover`
or `Endpoint.callOpticHandleRecover`. -/
def serviceClient (c : VaultClient) :
    ServiceClient IO KeyedToken VaultClientError publicRoutes vaultRoutes :=
  ServiceClient.ofGroups publicRoutes vaultRoutes c.bearer TokenTextCodec.keyedToken
    VaultClientError.auth
    (fun st err ↦ VaultClientError.decode st.toCode (reprStr err))
    c.wireHandler

/-- Run a state-advancing session call and unpack the response alongside the optional token. -/
def unpackPair {S α : Type} {s : α → S}
    (act : ExceptT VaultClientError IO ((r : α) × SessionHandle KeyedToken (s r))) :
    IO (Except VaultClientError (α × Option KeyedToken)) :=
  (·.map fun p ↦ (p.1, p.2.token)) <$> act.run

/-- Call `GET /health` via `publicRoutes`. -/
def health (c : VaultClient) : IO (Except VaultClientError PlainText) :=
  c.serviceClient.pub.health.run

/-- Call `POST /register` via `publicRoutes`. -/
def register (c : VaultClient) (reqBody : RegisterReq) :
    IO (Except VaultClientError (Except VaultError RegisterResp)) :=
  (c.serviceClient.pub.register reqBody).run

/-- `POST /auth/login` (in `.unauth`): returns `Except VaultError LoginResp` and the minted
`mfaPending` (or `unauth`) token. -/
def login (c : VaultClient) (req : LoginReq) :
    IO (Except VaultClientError (Except VaultError LoginResp × Option KeyedToken)) :=
  unpackPair (c.serviceClient.session.auth.login (.init KeyedToken SessionState.unauth) req)

/-- `POST /auth/mfa` (in `.mfaPending uid _`): returns `Except VaultError MfaResp` and the
rotated `active` (or decremented `mfaPending` / `closed`) token. -/
def verifyMfa (c : VaultClient) (tok : KeyedToken) (uid : String) (req : MfaReq) :
    IO (Except VaultClientError (Except VaultError MfaResp × Option KeyedToken)) :=
  unpackPair (c.serviceClient.session.auth.mfa
    (.ofToken (SessionState.mfaPending uid maxMfaAttempts) tok) req)

/-- `POST /auth/logout` (in any authenticated state, `.consume`): returns the `.closed` token. -/
def logout (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (Option KeyedToken)) :=
  (·.map fun p ↦ p.2.token) <$>
    (c.serviceClient.session.auth.logout (.ofToken (.active uid) tok)).run

/-- `GET /vault/entries` (in `.active uid`, `.borrow`). -/
def listEntries (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (OwnedEntries uid)) :=
  (c.serviceClient.session.entries.list (.ofToken (SessionState.active uid) tok)).run

/-- `POST /vault/entries` (in `.active uid`, `.borrow`). -/
def createEntry (c : VaultClient) (tok : KeyedToken) (uid : String) (req : CreateEntryReq) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  (c.serviceClient.session.entries.create (.ofToken (SessionState.active uid) tok) req).run

/-- `GET /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def getEntry (c : VaultClient) (tok : KeyedToken) (uid : String) (entryId : Nat) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  (c.serviceClient.session.entries.get (.ofToken (SessionState.active uid) tok) entryId).run

/-- `PUT /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def updateEntry (c : VaultClient) (tok : KeyedToken) (uid : String)
    (entryId : Nat) (req : UpdateEntryReq) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  (c.serviceClient.session.entries.update
    (.ofToken (SessionState.active uid) tok) entryId req).run

/-- `DELETE /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def deleteEntry (c : VaultClient) (tok : KeyedToken) (uid : String) (entryId : Nat) :
    IO (Except VaultClientError (Except VaultError Unit)) :=
  (c.serviceClient.session.entries.delete (.ofToken (SessionState.active uid) tok) entryId).run

/-- `POST /vault/lock` (in `.active uid`, `.consume`): returns the new `.locked uid` token. -/
def lock (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (Option KeyedToken)) :=
  (·.map fun p ↦ p.2.token) <$>
    (c.serviceClient.session.lifecycle.lock (.ofToken (.active uid) tok)).run

/-- `POST /vault/unlock` (in `.locked uid`, `.consume`): returns `Except VaultError Unit` and
the rotated `.active uid` (or `.locked uid`) token. -/
def unlock (c : VaultClient) (tok : KeyedToken) (uid : String) (req : UnlockReq) :
    IO (Except VaultClientError (Except VaultError Unit × Option KeyedToken)) :=
  unpackPair (c.serviceClient.session.lifecycle.unlock
    (.ofToken (SessionState.locked uid) tok) req)

/-- `POST /vault/step-up` (in `.active uid`, `.consume`): returns `Except VaultError Unit` and
the single-use `.stepUp uid` (or `.active uid`) token. -/
def stepUp (c : VaultClient) (tok : KeyedToken) (uid : String) (req : UnlockReq) :
    IO (Except VaultClientError (Except VaultError Unit × Option KeyedToken)) :=
  unpackPair (c.serviceClient.session.lifecycle.stepUp
    (.ofToken (SessionState.active uid) tok) req)

/-- `POST /vault/export` (in `.stepUp uid`, `.consume`): returns the ownership-proven export
and the stepped-down `.active uid` token. -/
def exportVault (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (OwnedExport uid × Option KeyedToken)) :=
  unpackPair (c.serviceClient.session.lifecycle.exportVault
    (.ofToken (SessionState.stepUp uid) tok))

end VaultClient

end PasswordManager
