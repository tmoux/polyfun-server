module

public import PolyFunServer.Http
public import PolyFunServer.Auth.Http
public import PasswordManager.Proofs

/-!
# Typed HTTP client for the password manager

Composes `PolyFunServer.Http.sendHttpRequest` with `PolyFunServer.Api.httpClient` (for `publicApi`)
and `PolyFunServer.Auth.bearerClientMiddleware` (for `vaultApi`), automatically encoding requests,
intercepting `429 Too Many Requests`, attaching `Authorization: Bearer <token>`, rotating successor
tokens from `x-session-token`, and decoding typed `Except VaultError` and ownership-refined
responses.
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

namespace VaultClient

/-- Create a client targeting `127.0.0.1:port`. -/
def loopback (port : UInt16) : VaultClient :=
  { http := ClientConfig.loopback port }

/-- Execute a raw HTTP wire request and surface transport errors as `VaultClientError`. -/
def sendRaw (c : VaultClient) (req : HttpRequest HttpBody) :
    IO (Except VaultClientError (HttpResponse HttpBody)) := do
  match ← sendHttpRequest c.http req with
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

/-- Call `GET /health` via `PolyFunServer.Api.httpClient publicApi`. -/
def health (c : VaultClient) : IO (Except VaultClientError PlainText) :=
  ExceptT.run do
    let pubClient := (httpClient publicApi).apply c.wireHandler
    match ← pubClient (.inl (⟨PUnit.unit, rfl⟩, PUnit.unit)) with
    | .ok txt => pure txt
    | .error err => throw (.decode 0 (reprStr err))

/-- Call `POST /register` via `PolyFunServer.Api.httpClient publicApi`. -/
def register (c : VaultClient) (reqBody : RegisterReq) :
    IO (Except VaultClientError (Except VaultError RegisterResp)) :=
  ExceptT.run do
    let pubClient := (httpClient publicApi).apply c.wireHandler
    match ← pubClient (.inr (⟨PUnit.unit, rfl⟩, reqBody)) with
    | .ok res => pure res
    | .error err => throw (.decode 0 (reprStr err))

/-- Send one authenticated `Endpoint` call through `PolyFunServer.Auth.bearerClientMiddleware`,
returning the decoded typed response and updated session token (preserving `tok?` on `.borrow`
endpoints when `newToken = none`). -/
def callSessionEndpoint (c : VaultClient) (ep : Endpoint SessionState SessionState)
    (tok? : Option SealedToken) (ctx : ep.guard.Ctx) (params : RequestSpec.Params ep.parts) :
    IO (Except VaultClientError (ep.Resp ctx params × Option SealedToken)) :=
  ExceptT.run do
    let sessClient :=
      (bearerClientMiddleware c.bearer TokenTextCodec.sealedToken).apply c.wireHandler
    match ← sessClient ⟨tok?, ep.encodeRequest params⟩ with
    | .error authErr => throw (.auth authErr)
    | .ok ⟨bodyResp, newTok?⟩ =>
      match ep.decodeResponse ctx params bodyResp with
      | .ok typedResp => pure (typedResp, newTok?.or tok?)
      | .error e => throw (.decode bodyResp.status.toCode (reprStr e))

/-- `POST /auth/login` (in `.unauth`): returns `Except VaultError LoginResp` and the minted
`mfaPending` (or `unauth`) token. -/
def login (c : VaultClient) (req : LoginReq) :
    IO (Except VaultClientError (Except VaultError LoginResp × Option SealedToken)) :=
  c.callSessionEndpoint loginEp none PUnit.unit req

/-- `POST /auth/mfa` (in `.mfaPending uid _`): returns `Except VaultError MfaResp` and the
rotated `active` (or decremented `mfaPending` / `closed`) token. -/
def verifyMfa (c : VaultClient) (tok : SealedToken) (uid : String) (req : MfaReq) :
    IO (Except VaultClientError (Except VaultError MfaResp × Option SealedToken)) :=
  c.callSessionEndpoint mfaEp (some tok) (uid, maxMfaAttempts) req

/-- `GET /vault/entries` (in `.active uid`, `.borrow`). -/
def listEntries (c : VaultClient) (tok : SealedToken) (uid : String) :
    IO (Except VaultClientError (OwnedEntries uid)) := do
  match ← c.callSessionEndpoint listEntriesEp (some tok) uid PUnit.unit with
  | .error e => pure (.error e)
  | .ok (es, _) => pure (.ok es)

/-- `POST /vault/entries` (in `.active uid`, `.borrow`). -/
def createEntry (c : VaultClient) (tok : SealedToken) (uid : String) (req : CreateEntryReq) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) := do
  match ← c.callSessionEndpoint createEntryEp (some tok) uid req with
  | .error e => pure (.error e)
  | .ok (res, _) => pure (.ok res)

/-- `GET /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def getEntry (c : VaultClient) (tok : SealedToken) (uid : String) (entryId : Nat) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) := do
  match ← c.callSessionEndpoint getEntryEp (some tok) uid entryId with
  | .error e => pure (.error e)
  | .ok (res, _) => pure (.ok res)

/-- `PUT /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def updateEntry (c : VaultClient) (tok : SealedToken) (uid : String)
    (entryId : Nat) (req : UpdateEntryReq) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) := do
  match ← c.callSessionEndpoint updateEntryEp (some tok) uid (entryId, req) with
  | .error e => pure (.error e)
  | .ok (res, _) => pure (.ok res)

/-- `DELETE /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def deleteEntry (c : VaultClient) (tok : SealedToken) (uid : String) (entryId : Nat) :
    IO (Except VaultClientError (Except VaultError Unit)) := do
  match ← c.callSessionEndpoint deleteEntryEp (some tok) uid entryId with
  | .error e => pure (.error e)
  | .ok (res, _) => pure (.ok res)

/-- `POST /vault/lock` (in `.active uid`, `.consume`): returns the new `.locked uid` token. -/
def lock (c : VaultClient) (tok : SealedToken) (uid : String) :
    IO (Except VaultClientError (Option SealedToken)) := do
  match ← c.callSessionEndpoint lockEp (some tok) uid PUnit.unit with
  | .error e => pure (.error e)
  | .ok ((), newTok?) => pure (.ok newTok?)

/-- `POST /vault/unlock` (in `.locked uid`, `.consume`): returns `Except VaultError Unit` and
the rotated `.active uid` (or `.locked uid`) token. -/
def unlock (c : VaultClient) (tok : SealedToken) (uid : String) (req : UnlockReq) :
    IO (Except VaultClientError (Except VaultError Unit × Option SealedToken)) :=
  c.callSessionEndpoint unlockEp (some tok) uid req

/-- `POST /vault/step-up` (in `.active uid`, `.consume`): returns `Except VaultError Unit` and
the single-use `.stepUp uid` (or `.active uid`) token. -/
def stepUp (c : VaultClient) (tok : SealedToken) (uid : String) (req : UnlockReq) :
    IO (Except VaultClientError (Except VaultError Unit × Option SealedToken)) :=
  c.callSessionEndpoint stepUpEp (some tok) uid req

/-- `POST /vault/export` (in `.stepUp uid`, `.consume`): returns the ownership-proven export
and the stepped-down `.active uid` token. -/
def exportVault (c : VaultClient) (tok : SealedToken) (uid : String) :
    IO (Except VaultClientError (OwnedExport uid × Option SealedToken)) :=
  c.callSessionEndpoint exportVaultEp (some tok) uid PUnit.unit

/-- `POST /auth/logout` (in any authenticated state, `.consume`): returns the `.closed` token. -/
def logout (c : VaultClient) (tok : SealedToken) (uid : String) :
    IO (Except VaultClientError (Option SealedToken)) := do
  match ← c.callSessionEndpoint logoutEp (some tok) uid PUnit.unit with
  | .error e => pure (.error e)
  | .ok ((), newTok?) => pure (.ok newTok?)

end VaultClient

end PasswordManager
