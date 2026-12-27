module

public import PolyFunServer.Http
public import PolyFunServer.Auth.Http
public import PasswordManager.Proofs

/-!
# Typed HTTP client for the password manager

Derives curried typed clients directly from `publicApi` (`ApiSpec.toClient`) and `vaultApi`
(`ApiSpec.toSessionClientWith`), backed by `PolyFunServer.Http.sendHttpRequest`. Automatically
encodes requests, intercepts `429 Too Many Requests`, attaches `Authorization: Bearer <token>`,
rotates successor tokens from `x-session-token`, and decodes typed `Except VaultError` and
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

/-- Derived curried client bundle for `publicApi` (`health`, `register`). -/
def publicClient (c : VaultClient) :
    publicApi.ClientT (ExceptT VaultClientError IO) ClientError :=
  publicApi.toClient ((httpClient publicApi).apply c.wireHandler)

/-- Derived curried session client bundle for `vaultApi` (`authApi`, `entriesApi`,
`vaultLifecycleApi`), preserving rotated tokens even if response decoding fails. -/
def sessionClient (c : VaultClient) :
    vaultApi.SessionClientT (ExceptT VaultClientError IO) SealedToken VaultClientError :=
  vaultApi.toSessionClientWith c.bearer TokenTextCodec.sealedToken
    VaultClientError.auth
    (fun st err ↦ VaultClientError.decode st.toCode (reprStr err))
    c.wireHandler

/-- Unpack a derived public-API call into `IO (Except VaultClientError α)`. -/
def runPublic {α : Type}
    (act : ExceptT VaultClientError IO (Except ClientError α)) :
    IO (Except VaultClientError α) := do
  match ← ExceptT.run act with
  | .error e => pure (.error e)
  | .ok (.error err) => pure (.error (.decode 0 (reprStr err)))
  | .ok (.ok a) => pure (.ok a)

/-- Unpack a derived session-API transition call into
`IO (Except VaultClientError (α × Option SealedToken))`. Note: this convenience wrapper drops any
rotated token if response decoding fails; callers that must retain the rotated token across decode
errors should invoke `c.sessionClient` directly. -/
def runSessionPair {α : Type}
    (act : ExceptT VaultClientError IO (Except VaultClientError α × Option SealedToken)) :
    IO (Except VaultClientError (α × Option SealedToken)) := do
  match ← ExceptT.run act with
  | .error e => pure (.error e)
  | .ok (.error e, _) => pure (.error e)
  | .ok (.ok a, tok?) => pure (.ok (a, tok?))

/-- Unpack a derived read-only (`.borrow`) session-API call, discarding the unchanged token. -/
def runSessionVal {α : Type}
    (act : ExceptT VaultClientError IO (Except VaultClientError α × Option SealedToken)) :
    IO (Except VaultClientError α) :=
  (·.map Prod.fst) <$> runSessionPair act

/-- Unpack a derived `Unit`-returning session transition call, returning only the rotated token. -/
def runSessionTok
    (act : ExceptT VaultClientError IO (Except VaultClientError Unit × Option SealedToken)) :
    IO (Except VaultClientError (Option SealedToken)) :=
  (·.map Prod.snd) <$> runSessionPair act

/-- Call `GET /health` via `publicApi.toClient`. -/
def health (c : VaultClient) : IO (Except VaultClientError PlainText) :=
  let ⟨healthCall, _⟩ := c.publicClient
  runPublic healthCall

/-- Call `POST /register` via `publicApi.toClient`. -/
def register (c : VaultClient) (reqBody : RegisterReq) :
    IO (Except VaultClientError (Except VaultError RegisterResp)) :=
  let ⟨_, registerCall⟩ := c.publicClient
  runPublic (registerCall reqBody)

/-- `POST /auth/login` (in `.unauth`): returns `Except VaultError LoginResp` and the minted
`mfaPending` (or `unauth`) token. -/
def login (c : VaultClient) (req : LoginReq) :
    IO (Except VaultClientError (Except VaultError LoginResp × Option SealedToken)) :=
  let ⟨loginCall, _⟩ := c.sessionClient.left
  runSessionPair (loginCall none req)

/-- `POST /auth/mfa` (in `.mfaPending uid _`): returns `Except VaultError MfaResp` and the
rotated `active` (or decremented `mfaPending` / `closed`) token. -/
def verifyMfa (c : VaultClient) (tok : SealedToken) (uid : String) (req : MfaReq) :
    IO (Except VaultClientError (Except VaultError MfaResp × Option SealedToken)) :=
  let ⟨_, mfaCall, _⟩ := c.sessionClient.left
  runSessionPair (mfaCall (some tok) (uid, maxMfaAttempts) req)

/-- `POST /auth/logout` (in any authenticated state, `.consume`): returns the `.closed` token. -/
def logout (c : VaultClient) (tok : SealedToken) (uid : String) :
    IO (Except VaultClientError (Option SealedToken)) :=
  let ⟨_, _, logoutCall⟩ := c.sessionClient.left
  runSessionTok (logoutCall (some tok) uid)

/-- `GET /vault/entries` (in `.active uid`, `.borrow`). -/
def listEntries (c : VaultClient) (tok : SealedToken) (uid : String) :
    IO (Except VaultClientError (OwnedEntries uid)) :=
  let ⟨listCall, _⟩ := c.sessionClient.right.left
  runSessionVal (listCall (some tok) uid)

/-- `POST /vault/entries` (in `.active uid`, `.borrow`). -/
def createEntry (c : VaultClient) (tok : SealedToken) (uid : String) (req : CreateEntryReq) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  let ⟨_, createCall, _⟩ := c.sessionClient.right.left
  runSessionVal (createCall (some tok) uid req)

/-- `GET /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def getEntry (c : VaultClient) (tok : SealedToken) (uid : String) (entryId : Nat) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  let ⟨_, _, getCall, _⟩ := c.sessionClient.right.left
  runSessionVal (getCall (some tok) uid entryId)

/-- `PUT /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def updateEntry (c : VaultClient) (tok : SealedToken) (uid : String)
    (entryId : Nat) (req : UpdateEntryReq) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  let ⟨_, _, _, updateCall, _⟩ := c.sessionClient.right.left
  runSessionVal (updateCall (some tok) uid entryId req)

/-- `DELETE /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def deleteEntry (c : VaultClient) (tok : SealedToken) (uid : String) (entryId : Nat) :
    IO (Except VaultClientError (Except VaultError Unit)) :=
  let ⟨_, _, _, _, deleteCall⟩ := c.sessionClient.right.left
  runSessionVal (deleteCall (some tok) uid entryId)

/-- `POST /vault/lock` (in `.active uid`, `.consume`): returns the new `.locked uid` token. -/
def lock (c : VaultClient) (tok : SealedToken) (uid : String) :
    IO (Except VaultClientError (Option SealedToken)) :=
  let ⟨lockCall, _⟩ := c.sessionClient.right.right
  runSessionTok (lockCall (some tok) uid)

/-- `POST /vault/unlock` (in `.locked uid`, `.consume`): returns `Except VaultError Unit` and
the rotated `.active uid` (or `.locked uid`) token. -/
def unlock (c : VaultClient) (tok : SealedToken) (uid : String) (req : UnlockReq) :
    IO (Except VaultClientError (Except VaultError Unit × Option SealedToken)) :=
  let ⟨_, unlockCall, _⟩ := c.sessionClient.right.right
  runSessionPair (unlockCall (some tok) uid req)

/-- `POST /vault/step-up` (in `.active uid`, `.consume`): returns `Except VaultError Unit` and
the single-use `.stepUp uid` (or `.active uid`) token. -/
def stepUp (c : VaultClient) (tok : SealedToken) (uid : String) (req : UnlockReq) :
    IO (Except VaultClientError (Except VaultError Unit × Option SealedToken)) :=
  let ⟨_, _, stepUpCall, _⟩ := c.sessionClient.right.right
  runSessionPair (stepUpCall (some tok) uid req)

/-- `POST /vault/export` (in `.stepUp uid`, `.consume`): returns the ownership-proven export
and the stepped-down `.active uid` token. -/
def exportVault (c : VaultClient) (tok : SealedToken) (uid : String) :
    IO (Except VaultClientError (OwnedExport uid × Option SealedToken)) :=
  let ⟨_, _, _, exportCall⟩ := c.sessionClient.right.right
  runSessionPair (exportCall (some tok) uid)

end VaultClient

end PasswordManager
