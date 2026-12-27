module

public import PolyFunServer.Http
public import PolyFunServer.Auth.Http
public import PasswordManager.Proofs

/-!
# Typed HTTP client for the password manager

Derives field-named typed clients directly from `publicRoutes` (`ApiGroup.toClient`) and
`vaultRoutes` (`ApiGroup.toSessionClientWith` and compile-time state-tracked
`ApiGroup.toHandleClientFlat`), backed by either `PolyFunServer.Http.sendHttpRequest` or a
pooled keep-alive `PolyFunServer.Http.HttpPool`. Automatically encodes requests, intercepts
`429 Too Many Requests`, attaches `Authorization: Bearer <token>`, rotates successor
`KeyedToken` values from `x-session-token`, and decodes typed `Except VaultError` and
ownership-refined responses with zero positional `:<|>` destructuring.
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

/-- Derived field-named client record for `publicRoutes` (`health`, `register`). -/
def publicClient (c : VaultClient) :
    ApiGroup.Client (ExceptT VaultClientError IO) ClientError publicRoutes :=
  ApiGroup.toClient publicRoutes ((httpClient publicApi).apply c.wireHandler)

/-- Derived field-named session client record for `vaultRoutes` (`auth`, `entries`, `lifecycle`),
preserving rotated tokens even if response decoding fails. -/
def sessionClient (c : VaultClient) :
    ApiGroup.SessionClient (ExceptT VaultClientError IO) KeyedToken VaultClientError
      vaultRoutes :=
  ApiGroup.toSessionClientWith vaultRoutes c.bearer TokenTextCodec.keyedToken
    VaultClientError.auth
    (fun st err ↦ VaultClientError.decode st.toCode (reprStr err))
    c.wireHandler

/-- Derived field-named compile-time state-tracked `SessionHandle` client record for
`vaultRoutes`, returning `ExceptT VaultClientError IO` directly with zero call-site guard
annotations. -/
def handleClient (c : VaultClient) :
    ApiGroup.HandleClientFlat IO KeyedToken VaultClientError vaultRoutes :=
  ApiGroup.toHandleClientFlat vaultRoutes c.bearer TokenTextCodec.keyedToken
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
`IO (Except VaultClientError (α × Option KeyedToken))`. Note: this convenience wrapper drops any
rotated token if response decoding fails; callers that must retain the rotated token across decode
errors should invoke `c.sessionClient` directly. -/
def runSessionPair {α : Type}
    (act : ExceptT VaultClientError IO (Except VaultClientError α × Option KeyedToken)) :
    IO (Except VaultClientError (α × Option KeyedToken)) := do
  match ← ExceptT.run act with
  | .error e => pure (.error e)
  | .ok (.error e, _) => pure (.error e)
  | .ok (.ok a, tok?) => pure (.ok (a, tok?))

/-- Unpack a derived read-only (`.borrow`) session-API call, discarding the unchanged token. -/
def runSessionVal {α : Type}
    (act : ExceptT VaultClientError IO (Except VaultClientError α × Option KeyedToken)) :
    IO (Except VaultClientError α) :=
  (·.map Prod.fst) <$> runSessionPair act

/-- Unpack a derived `Unit`-returning session transition call, returning only the rotated token. -/
def runSessionTok
    (act : ExceptT VaultClientError IO (Except VaultClientError Unit × Option KeyedToken)) :
    IO (Except VaultClientError (Option KeyedToken)) :=
  (·.map Prod.snd) <$> runSessionPair act

/-- Call `GET /health` via `publicRoutes`. -/
def health (c : VaultClient) : IO (Except VaultClientError PlainText) :=
  runPublic c.publicClient.health

/-- Call `POST /register` via `publicRoutes`. -/
def register (c : VaultClient) (reqBody : RegisterReq) :
    IO (Except VaultClientError (Except VaultError RegisterResp)) :=
  runPublic (c.publicClient.register reqBody)

/-- `POST /auth/login` (in `.unauth`): returns `Except VaultError LoginResp` and the minted
`mfaPending` (or `unauth`) token. -/
def login (c : VaultClient) (req : LoginReq) :
    IO (Except VaultClientError (Except VaultError LoginResp × Option KeyedToken)) :=
  runSessionPair (c.sessionClient.auth.login none req)

/-- `POST /auth/mfa` (in `.mfaPending uid _`): returns `Except VaultError MfaResp` and the
rotated `active` (or decremented `mfaPending` / `closed`) token. -/
def verifyMfa (c : VaultClient) (tok : KeyedToken) (uid : String) (req : MfaReq) :
    IO (Except VaultClientError (Except VaultError MfaResp × Option KeyedToken)) :=
  runSessionPair (c.sessionClient.auth.mfa (some tok) (uid, maxMfaAttempts) req)

/-- `POST /auth/logout` (in any authenticated state, `.consume`): returns the `.closed` token. -/
def logout (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (Option KeyedToken)) :=
  runSessionTok (c.sessionClient.auth.logout (some tok) uid)

/-- `GET /vault/entries` (in `.active uid`, `.borrow`). -/
def listEntries (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (OwnedEntries uid)) :=
  runSessionVal (c.sessionClient.entries.list (some tok) uid)

/-- `POST /vault/entries` (in `.active uid`, `.borrow`). -/
def createEntry (c : VaultClient) (tok : KeyedToken) (uid : String) (req : CreateEntryReq) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  runSessionVal (c.sessionClient.entries.create (some tok) uid req)

/-- `GET /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def getEntry (c : VaultClient) (tok : KeyedToken) (uid : String) (entryId : Nat) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  runSessionVal (c.sessionClient.entries.get (some tok) uid entryId)

/-- `PUT /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def updateEntry (c : VaultClient) (tok : KeyedToken) (uid : String)
    (entryId : Nat) (req : UpdateEntryReq) :
    IO (Except VaultClientError (Except VaultError (OwnedEntry uid))) :=
  runSessionVal (c.sessionClient.entries.update (some tok) uid entryId req)

/-- `DELETE /vault/entries/:id` (in `.active uid`, `.borrow`). -/
def deleteEntry (c : VaultClient) (tok : KeyedToken) (uid : String) (entryId : Nat) :
    IO (Except VaultClientError (Except VaultError Unit)) :=
  runSessionVal (c.sessionClient.entries.delete (some tok) uid entryId)

/-- `POST /vault/lock` (in `.active uid`, `.consume`): returns the new `.locked uid` token. -/
def lock (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (Option KeyedToken)) :=
  runSessionTok (c.sessionClient.lifecycle.lock (some tok) uid)

/-- `POST /vault/unlock` (in `.locked uid`, `.consume`): returns `Except VaultError Unit` and
the rotated `.active uid` (or `.locked uid`) token. -/
def unlock (c : VaultClient) (tok : KeyedToken) (uid : String) (req : UnlockReq) :
    IO (Except VaultClientError (Except VaultError Unit × Option KeyedToken)) :=
  runSessionPair (c.sessionClient.lifecycle.unlock (some tok) uid req)

/-- `POST /vault/step-up` (in `.active uid`, `.consume`): returns `Except VaultError Unit` and
the single-use `.stepUp uid` (or `.active uid`) token. -/
def stepUp (c : VaultClient) (tok : KeyedToken) (uid : String) (req : UnlockReq) :
    IO (Except VaultClientError (Except VaultError Unit × Option KeyedToken)) :=
  runSessionPair (c.sessionClient.lifecycle.stepUp (some tok) uid req)

/-- `POST /vault/export` (in `.stepUp uid`, `.consume`): returns the ownership-proven export
and the stepped-down `.active uid` token. -/
def exportVault (c : VaultClient) (tok : KeyedToken) (uid : String) :
    IO (Except VaultClientError (OwnedExport uid × Option KeyedToken)) :=
  runSessionPair (c.sessionClient.lifecycle.exportVault (some tok) uid)

end VaultClient

end PasswordManager
