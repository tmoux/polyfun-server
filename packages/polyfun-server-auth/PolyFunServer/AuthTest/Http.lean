import PolyFunServer.Auth.Http

/-!
# Tests for `PolyFunServer.Auth.Http`

Exercises `ApiSpec.toProtocolCodec` (with `ProtocolCodec.Lawful`), `BearerConfig`,
`bearerServerMiddleware`, `bearerClientMiddleware`, `bearerClient_apply_bearerServer_apply`,
`ApiSpec.toSessionClient`, `Endpoint.callSession_ok`,
`Endpoint.invokeGuard_toSessionClientWith_bearerServer_ok`, `mountPublicAndSession`
(including shared paths with merged `405 Allow`), case-insensitive scheme matching,
duplicate/malformed `Authorization` rejection, `WWW-Authenticate` headers,
`401`/`403`/`404`/`405`/`409`/`400` status differentiation, typed `Except E α` responses,
and `mkConcurrentRefBackend`.
-/

namespace PolyFunServer.AuthTest.Http

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation

set_option linter.hashCommand false

/-- Minimal two-state session protocol for HTTP auth adapter tests. -/
inductive SessionState where
  /-- Initial unauthenticated state. -/
  | anon
  /-- Authenticated state for user `uid`. -/
  | active (uid : String)
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema, StateGuards

/-- Domain error returned by an authenticated endpoint (to ensure 404 domain errors
round-trip as `Accepted` rather than `AuthError`). -/
inductive ItemErr where
  /-- Requested item does not exist. -/
  | missing
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

instance : HttpErrorCodec ItemErr where
  toStatus | .missing => .notFound

instance : LawfulHttpErrorCodec ItemErr where
  status_nonSuccess | .missing => rfl

/-- `POST /login` in `anon` transitions (`.consume`) into `active user`. -/
abbrev loginEp : Endpoint SessionState :=
  "login" :> ReqBody String :> Post String SessionState.anonGuard
    |>.consumeWithParams fun _ user _ ↦ .active user

/-- `GET /items/:id` in `active uid` borrows the session token with `Except ItemErr String`. -/
abbrev getItemEp : Endpoint String :=
  "items" :> Capture "id" Nat :> Get (Except ItemErr String) (StateGuard.id String)

/-- `POST /items` in `active uid` shares the `/items` path with a public `GET /items`. -/
abbrev createItemEp : Endpoint String :=
  "items" :> ReqBody String :> PostCreated String (StateGuard.id String)

/-- Read-only authenticated item routes scoped under `SessionState.activeGuard`. -/
abbrev itemsApi : ApiSpec SessionState :=
  ApiSpec.guardBorrow SessionState.activeGuard (getItemEp :<|> createItemEp)

/-- `POST /logout` in `active uid` consumes the token and returns to `anon`. -/
abbrev logoutEp : Endpoint SessionState :=
  "logout" :> PostNoContent Unit SessionState.activeGuard
    |>.consume fun _ _ ↦ .anon

/-- Combined session `ApiSpec`. -/
abbrev sessionApi : ApiSpec SessionState :=
  loginEp :<|> itemsApi :<|> logoutEp

/-- Public health endpoint. -/
abbrev healthEp : Endpoint :=
  "health" :> Get PlainText

/-- Public items list endpoint sharing `/items` with `sessionApi`. -/
abbrev publicItemsEp : Endpoint :=
  "items" :> Get String

/-- Public API with `/health` and `GET /items` sharing `/items` with `sessionApi`. -/
abbrev publicApi : ApiSpec :=
  healthEp :<|> publicItemsEp

theorem sessionApi_borrowStays : sessionApi.BorrowStays := by
  api_borrow_stays

theorem sessionApi_lawful : sessionApi.Lawful := by
  api_lawful

theorem sessionApi_wf : ∀ s : SessionState, sessionApi.WellFormedAt s = true :=
  sessionApi.wellFormedAt_of_globallyWellFormed (by decide)

/-- Compiled `Protocol` and lawful `ProtocolCodec`. -/
abbrev sessionProto : Protocol SessionState :=
  sessionApi.toProtocol .anon

abbrev sessionCodec : ProtocolCodec sessionProto (HttpRequest HttpBody) (HttpResponse HttpBody)
    RouteError :=
  sessionApi.toProtocolCodec .anon

instance : sessionCodec.Lawful :=
  sessionApi.toProtocolCodec_lawful .anon

/-- Pure in-memory session server for tests. -/
def sessionHandlers : sessionApi.ServerT Id :=
  (fun (user : String) ↦ (s!"welcome:{user}" : Id String)) :<|>
  ((fun (uid : String) (id : Nat) ↦
      (if id == 1 then .ok s!"{uid}:item1" else .error .missing : Id (Except ItemErr String))) :<|>
   (fun (uid : String) (name : String) ↦ (s!"created:{uid}:{name}" : Id String))) :<|>
  (fun (_uid : String) ↦ (() : Id Unit))

def testSealer : Sealer (TokenClaims SessionState Nat Nat) SealedToken Unit
    (SealError DecodeError) :=
  Sealer.hmac "test-secret-key".toUTF8 (ByteCodec.json _)

def bearerCfg : BearerConfig := {}

def compiledHttpServer (now : Nat := 10) :
    Handler (StateT RefStore Id) (HttpWire HttpBody) :=
  ((bearerServerMiddleware sessionApi bearerCfg TokenTextCodec.sealedToken).andThen
    (compile (AuthConfig.ofTtl (fun _ ↦ some 60)) sessionCodec)).apply
      (refBackend sessionHandlers.toServer (pure now) testSealer (fun _ ↦ ()))

-- 1. Unauthenticated request to a session-only route returns 401 with WWW-Authenticate.
#guard
  let resp := ((compiledHttpServer 10 ⟨.get, ["items", "1"], [], [], .empty, none⟩).run {}).1
  resp.status.toCode == 401 &&
  lookupHeader resp.headers "www-authenticate" == some "Bearer"

-- 2. Unknown path returns 404; wrong method returns 405; bad JSON body returns 400.
#guard
  let r404 := ((compiledHttpServer 10 ⟨.get, ["nonexistent"], [], [], .empty, none⟩).run {}).1
  let r405 := ((compiledHttpServer 10 ⟨.delete, ["login"], [], [], .empty, none⟩).run {}).1
  let r400 := ((compiledHttpServer 10 ⟨.post, ["login"], [], [], .json (.num 42), none⟩).run {}).1
  let dec405 := decodeBearerResponse bearerCfg TokenTextCodec.sealedToken r405
  r404.status.toCode == 404 &&
  r405.status.toCode == 405 &&
  (match dec405 with | .error (.badRequest (.methodNotAllowed [.post])) => true | _ => false) &&
  r400.status.toCode == 400

-- 3. Malformed, wrong-scheme, duplicate Authorization, tampered, and expired tokens all -> 401.
#guard
  let rBasic := ((compiledHttpServer 10 ⟨.get, ["items", "1"], [],
    [("Authorization", "Basic abc")], .empty, none⟩).run {}).1
  let rBadTok := ((compiledHttpServer 10 ⟨.get, ["items", "1"], [],
    [("Authorization", "Bearer !!!not-valid!!!")], .empty, none⟩).run {}).1
  let (loginResp, st1) :=
    (compiledHttpServer 10 ⟨.post, ["login"], [], [], .json (.str "alice"), none⟩).run {}
  match lookupHeader loginResp.headers "x-session-token" with
  | none => false
  | some tok =>
    let rDup := ((compiledHttpServer 10 ⟨.get, ["items", "1"], [],
      [("authorization", "Bearer " ++ tok), ("Authorization", "Bearer " ++ tok)],
      .empty, none⟩).run st1).1
    let rTampered := ((compiledHttpServer 10 ⟨.get, ["items", "1"], [],
      [("authorization", "Bearer " ++ tok ++ "A")], .empty, none⟩).run st1).1
    let rExpired := ((compiledHttpServer 70 ⟨.get, ["items", "1"], [],
      [("authorization", "Bearer " ++ tok)], .empty, none⟩).run st1).1
    rBasic.status.toCode == 401 &&
    rBadTok.status.toCode == 401 &&
    rDup.status.toCode == 401 &&
    rTampered.status.toCode == 401 &&
    rExpired.status.toCode == 401 &&
    lookupHeader rExpired.headers "x-auth-error" == some "expired"

-- 4. Full session flow with case-insensitive header/scheme ("Authorization", "bearer  <tok>"),
--    403 on wrong-state route, borrowed 200 & typed 404 domain error (decoded as Accepted!),
--    logout (204 + rotated token), and replay rejection (409).
#guard
  let st0 : RefStore := {}
  let loginReq : HttpRequest HttpBody := ⟨.post, ["login"], [], [], .json (.str "alice"), none⟩
  let (loginResp, st1) := (compiledHttpServer 10 loginReq).run st0
  let ok1 := loginResp.status.toCode == 200
  match lookupHeader loginResp.headers "x-session-token" with
  | none => false
  | some tok =>
    let authHdr := [("Authorization", "bearer   " ++ tok)]
    let (reloginResp, st2) :=
      (compiledHttpServer 10 ⟨.post, ["login"], [], authHdr, .json (.str "bob"), none⟩).run st1
    let okForbidden := reloginResp.status.toCode == 403 && st2 == st1
    let (itemResp1, st3) :=
      (compiledHttpServer 10 ⟨.get, ["items", "1"], [], authHdr, .empty, none⟩).run st2
    let (itemResp2, st4) :=
      (compiledHttpServer 10 ⟨.get, ["items", "99"], [], authHdr, .empty, none⟩).run st3
    let okBorrow :=
      itemResp1.status.toCode == 200 &&
      (lookupHeader itemResp1.headers "x-session-token").isNone &&
      itemResp2.status.toCode == 404 &&
      (lookupHeader itemResp2.headers "x-auth-error").isNone
    let okClientDecode :=
      match decodeBearerResponse bearerCfg TokenTextCodec.sealedToken itemResp2 with
      | .ok acc => acc.newToken.isNone && acc.body.status.toCode == 404
      | .error _ => false
    let (logoutResp, st5) :=
      (compiledHttpServer 10 ⟨.post, ["logout"], [], authHdr, .empty, none⟩).run st4
    let (replayResp, _st6) :=
      (compiledHttpServer 10 ⟨.post, ["logout"], [], authHdr, .empty, none⟩).run st5
    let okLogoutReplay :=
      logoutResp.status.toCode == 204 &&
      (lookupHeader logoutResp.headers "x-session-token").isSome &&
      replayResp.status.toCode == 409 &&
      lookupHeader replayResp.headers "x-auth-error" == some "replayed"
    ok1 && okForbidden && okBorrow && okClientDecode && okLogoutReplay

-- 5. End-to-end executable `bearerClientMiddleware` over `compiledHttpServer`.
#guard
  let client := (bearerClientMiddleware bearerCfg TokenTextCodec.sealedToken).apply
    (compiledHttpServer 10)
  let loginEnv : Envelope SealedToken (HttpRequest HttpBody) :=
    ⟨none, ⟨.post, ["login"], [], [], .json (.str "alice"), none⟩⟩
  let (r1, st1) := (client loginEnv).run {}
  match r1 with
  | .ok ⟨resp1, some tok⟩ =>
    let itemEnv : Envelope SealedToken (HttpRequest HttpBody) :=
      ⟨some tok, ⟨.get, ["items", "1"], [], [], .empty, none⟩⟩
    let (r2, _) := (client itemEnv).run st1
    match r2 with
    | .ok ⟨resp2, none⟩ => resp1.status.toCode == 200 && resp2.status.toCode == 200
    | _ => false
  | _ => false

-- 6. `mountPublicAndSession` routes public/session methods on shared `/items` AND merges
--    `Allow: GET, POST` on `DELETE /items` (405).
#guard
  let pubServerT : publicApi.ServerT (StateT RefStore Id) :=
    ⟨(pure (PlainText.mk "ok") : StateT RefStore Id PlainText),
     (pure "public-list" : StateT RefStore Id String)⟩
  let pubHandler := (httpServer publicApi).apply pubServerT.toPFunctorHandler
  let combined := mountPublicAndSession publicApi sessionApi pubHandler (compiledHttpServer 10)
  let (rHealth, _) := (combined ⟨.get, ["health"], [], [], .empty, none⟩).run {}
  let (rPubItems, _) := (combined ⟨.get, ["items"], [], [], .empty, none⟩).run {}
  let (rSessItemsUnauth, _) :=
    (combined ⟨.post, ["items"], [], [], .json (.str "note"), none⟩).run {}
  let (rMerged405, _) := (combined ⟨.delete, ["items"], [], [], .empty, none⟩).run {}
  rHealth.status.toCode == 200 &&
  rPubItems.status.toCode == 200 &&
  rSessItemsUnauth.status.toCode == 401 &&
  rMerged405.status.toCode == 405 &&
  lookupHeader rMerged405.headers "allow" == some "GET, POST"

-- 7. Instantiate charge bounds and end-to-end bearer round-trip theorems.
example :
    (bearerServerMiddleware (TokErr := SealError DecodeError) sessionApi bearerCfg
      TokenTextCodec.sealedToken).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  bearerServerMiddleware_withinCharge sessionApi bearerCfg TokenTextCodec.sealedToken

example :
    (bearerClientMiddleware bearerCfg TokenTextCodec.sealedToken).WithinCharge
      (fun _ ↦ 1) (fun _ ↦ 1) :=
  bearerClientMiddleware_withinCharge bearerCfg TokenTextCodec.sealedToken

example (srv : Handler Id (StatelessF SealedToken (HttpRequest HttpBody) (HttpResponse HttpBody)
      (SealError DecodeError) RouteError))
    (env : Envelope SealedToken (HttpRequest HttpBody))
    (acc : Accepted SealedToken (HttpResponse HttpBody))
    (hNoAuth : lookupHeader env.body.headers bearerCfg.authHeader = none)
    (hNoLeadSp : ∀ t, env.token = some t →
      (TokenTextCodec.sealedToken.toText t).toList.head? ≠ some ' ')
    (hNoErr : lookupHeader acc.body.headers bearerCfg.authErrorHeader = none)
    (hNoTok : lookupHeader acc.body.headers bearerCfg.newTokenHeader = none)
    (hok : srv env = pure (.ok acc)) :
    ((bearerClientMiddleware bearerCfg TokenTextCodec.sealedToken).andThen
      (bearerServerMiddleware sessionApi bearerCfg TokenTextCodec.sealedToken)).apply srv env =
      pure (.ok acc) :=
  bearerClient_apply_bearerServer_ok sessionApi bearerCfg TokenTextCodec.sealedToken
    (by decide) srv env acc hNoAuth hNoLeadSp hNoErr hNoTok hok

-- 8. Typecheck `mkConcurrentRefBackend` instantiation in `IO`.
def makeConcurrentServer : IO (Handler IO (HttpWire HttpBody)) := do
  let ioSrv : sessionProto.Server IO :=
    (sessionHandlers.hoist (fun a ↦ pure a)).toServer
  let backend ← mkConcurrentRefBackend ioSrv (pure 10) testSealer (fun _ ↦ ())
  pure <| ((bearerServerMiddleware sessionApi bearerCfg TokenTextCodec.sealedToken).andThen
    (compile (AuthConfig.ofTtl (fun _ ↦ some 60)) sessionCodec)).apply backend

-- 9. End-to-end derived curried `ApiSpec.toSessionClient` flow over `compiledHttpServer`:
--    threads tokens across login → borrow 200 (token preserved) → borrow typed 404 →
--    create 201 (no cast needed!) → 403 wrong-state (token preserved) → logout 204 (token
--    rotated to tok2 ≠ tok1) → replay 409 on tok1 → re-login with tok2.
#guard
  let cli := sessionApi.toSessionClient bearerCfg TokenTextCodec.sealedToken (compiledHttpServer 10)
  let login := cli.left
  let getItem := cli.right.left.left
  let createItem := cli.right.left.right
  let logout := cli.right.right
  let ((rLogin, tok1?), st1) := (login none "alice").run {}
  match rLogin, tok1? with
  | .ok "welcome:alice", some tok1 =>
    let ((rGet1, tokGet1?), st2) := (getItem (some tok1) "alice" 1).run st1
    let ((rGet99, tokGet99?), st3) := (getItem tokGet1? "alice" 99).run st2
    let ((rCreate, tokCreate?), st4) := (createItem tokGet99? "alice" "secret").run st3
    let ((rWrongState, tokWrong?), st5) := (login tokCreate? "bob").run st4
    let ((rLogout, tok2?), st6) := (logout tokWrong? "alice").run st5
    let ((rReplay, _), st7) := (logout (some tok1) "alice").run st6
    let ((rRelogin, tok3?), _) := (login tok2? "bob").run st7
    let okBorrowPreserves := tokGet1? == some tok1 && tokGet99? == some tok1 &&
      tokCreate? == some tok1 && tokWrong? == some tok1
    let okGet1 := match rGet1 with | .ok (.ok "alice:item1") => true | _ => false
    let okGet99 := match rGet99 with | .ok (.error .missing) => true | _ => false
    let okCreate := match rCreate with | .ok s => s == "created:alice:secret" | _ => false
    let okWrongState := match rWrongState with
      | .error (.auth (.badRequest .forbidden)) => true
      | _ => false
    let okLogout := match rLogout, tok2? with
      | .ok (), some tok2 => tok2 != tok1
      | _, _ => false
    let okReplay := match rReplay with | .error (.auth .replayed) => true | _ => false
    let okRelogin := match rRelogin, tok3? with
      | .ok "welcome:bob", some _ => true
      | _, _ => false
    okBorrowPreserves && okGet1 && okGet99 && okCreate && okWrongState &&
      okLogout && okReplay && okRelogin
  | _, _ => false

-- 10. Decode failure on a `.consume` endpoint still returns the rotated `newTok?` (never stranding
--     the caller's session), and dependent `GetDep` + `WireRep` works via `toSessionClient`.
#guard
  let fakeTok : SealedToken := testSealer.mint ⟨.anon, 99, none⟩ ()
  let badWire : Handler Id (HttpWire HttpBody) :=
    ⟨fun _ ↦ ⟨.ok, [(bearerCfg.newTokenHeader, TokenTextCodec.sealedToken.toText fakeTok)],
      .json (.num 123)⟩⟩
  let (res, nextTok?) :=
    loginEp.toSessionClient bearerCfg TokenTextCodec.sealedToken badWire none "x"
  (match res with | .error (.decode _ _) => true | _ => false) &&
  nextTok? == some fakeTok

abbrev ownedCheckEp : Endpoint SessionState :=
  "owned" :> GetDep SessionState.activeGuard (fun uid ↦ { s : String // s == uid })

#guard
  let okWire : Handler Id (HttpWire HttpBody) :=
    ⟨fun _ ↦ ⟨.ok, [], .json (.str "alice")⟩⟩
  let (resOk, _) := ownedCheckEp.toSessionClient bearerCfg TokenTextCodec.sealedToken okWire
    none "alice"
  let (resBad, _) := ownedCheckEp.toSessionClient bearerCfg TokenTextCodec.sealedToken okWire
    none "bob"
  (match resOk with | .ok ⟨"alice", _⟩ => true | _ => false) &&
  (match resBad with | .error (.decode _ _) => true | _ => false)

-- 11. Instantiate `Endpoint.callSession_ok` (with token rotation) and the end-to-end
--     `Endpoint.invokeGuard_toSessionClientWith_bearerServer_ok` theorem on `loginEp`.
example (tok' : SealedToken)
    (sessClient : Handler Id
      (StatelessF SealedToken (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError))
    (hok : sessClient ⟨none, loginEp.encodeRequest "alice"⟩ =
      pure (.ok ⟨loginEp.encodeResponse (c := PUnit.unit) (p := "alice") "welcome:alice",
        some tok'⟩)) :
    loginEp.callSession SessionClientError.auth SessionClientError.decode
      sessClient none PUnit.unit "alice" = pure (.ok "welcome:alice", some tok') :=
  loginEp.callSession_ok SessionClientError.auth SessionClientError.decode
    sessClient none (some tok') PUnit.unit "alice" "welcome:alice" hok

example (tok' : SealedToken)
    (srv : Handler Id (StatelessF SealedToken (HttpRequest HttpBody) (HttpResponse HttpBody)
      (SealError DecodeError) RouteError))
    (hok : srv ⟨none, loginEp.encodeRequest "alice"⟩ =
      pure (.ok ⟨loginEp.encodeResponse (c := PUnit.unit) (p := "alice") "welcome:alice",
        some tok'⟩)) :
    Endpoint.invokeGuard
      (loginEp.toSessionClientWith bearerCfg TokenTextCodec.sealedToken
        SessionClientError.auth SessionClientError.decode
        ((bearerServerMiddleware sessionApi bearerCfg TokenTextCodec.sealedToken).apply srv) none)
      PUnit.unit "alice" =
      pure (.ok "welcome:alice", some tok') :=
  loginEp.invokeGuard_toSessionClientWith_bearerServer_ok sessionApi bearerCfg
    TokenTextCodec.sealedToken (by decide) SessionClientError.auth SessionClientError.decode
    srv none (some tok') PUnit.unit "alice" "welcome:alice"
    rfl (fun _ h ↦ nomatch h) rfl rfl hok

-- 12. `TokenTextCodec.keyedToken` round-trip and lawfulness.
#guard
  let kt : KeyedToken := ⟨"k1", "payload".toUTF8, "tag".toUTF8⟩
  (TokenTextCodec.keyedToken.ofText (TokenTextCodec.keyedToken.toText kt)).toOption == some kt

-- 13. Distinct 401 (`unauthenticated`), 403 (`forbidden`), 404 (`not_found`) round-trip tags.
#guard
  let r401 := authErrorToHttpResponse (TokErr := String) sessionApi bearerCfg false
    ⟨.post, ["logout"], [], [], .empty, none⟩ (.badRequest .notFound)
  let r403 := authErrorToHttpResponse (TokErr := String) sessionApi bearerCfg true
    ⟨.post, ["logout"], [], [], .empty, none⟩ (.badRequest .notFound)
  let r404 := authErrorToHttpResponse (TokErr := String) sessionApi bearerCfg true
    ⟨.get, ["nope"], [], [], .empty, none⟩ (.badRequest .notFound)
  (match decodeBearerResponse bearerCfg TokenTextCodec.sealedToken r401 with
   | .error (.badRequest .unauthorized) => true | _ => false) &&
  (match decodeBearerResponse bearerCfg TokenTextCodec.sealedToken r403 with
   | .error (.badRequest .forbidden) => true | _ => false) &&
  (match decodeBearerResponse bearerCfg TokenTextCodec.sealedToken r404 with
   | .error (.badRequest .notFound) => true | _ => false) &&
  r401.status.toCode == 401 && r403.status.toCode == 403 && r404.status.toCode == 404

-- 14. `ApiSpec.DisjointWith` on disjoint vs overlapping APIs.
#guard publicApi.DisjointWith sessionApi == true
#guard sessionApi.DisjointWith sessionApi == false

-- 15. `AuthInfra` + `ApiGroup.toSessionClient` + compile-time state-tracked `SessionHandle`.
structure AuthTestGroup where
  login : Endpoint SessionState := loginEp
  logout : Endpoint SessionState := logoutEp
  deriving ApiGroup

abbrev authTestRoutes : AuthTestGroup := {}

def keyedTestSealer : Sealer (TokenClaims SessionState Nat Nat) KeyedToken Unit
    (SealError DecodeError) :=
  Sealer.hmacKeyRing (KeyRing.single "k1" "test-secret".toUTF8) (ByteCodec.binary _)

def authTestServer : Handler (StateT RefStore Id) (HttpWire HttpBody) :=
  let infra : AuthInfra (StateT RefStore Id) SessionState Nat Nat KeyedToken
      (SealError DecodeError) :=
    { clock := ⟨fun _ ↦ pure 10⟩
      nullifier := refNullifier
      issue := ⟨fun q ↦ do
        let st ← get
        set { st with counter := st.counter + 1 }
        pure (keyedTestSealer.mint ⟨q.1, st.counter, q.2⟩ ())⟩
      verify := ⟨fun tok ↦ pure (keyedTestSealer.verify tok)⟩ }
  let srvM : sessionProto.Server (StateT RefStore Id) :=
    ApiSpec.ServerT.toServer (ApiSpec.ServerT.hoist (fun x ↦ pure x) sessionHandlers)
  ((bearerServerMiddleware sessionApi bearerCfg TokenTextCodec.keyedToken).andThen
    (compile (AuthConfig.ofTtl (fun _ ↦ some 60)) sessionCodec)).apply
      (infra.withServer srvM)

#guard
  let cli := ApiGroup.toSessionClient authTestRoutes bearerCfg TokenTextCodec.keyedToken
    authTestServer
  let ((r1, t1?), st1) := (cli.login none "alice").run {}
  match r1, t1? with
  | .ok msg, some t1 =>
    let ((r2, t2?), _) := (cli.logout (some t1) "alice").run st1
    msg == "welcome:alice" &&
      (match r2 with | .ok () => true | _ => false) &&
      (match t2? with | some t2 => t2 != t1 | none => false)
  | _, _ => false

-- 16. `ApiGroup.toHandleClient` auto-discharges `hc`, and `callBorrowHandle` works on `.borrow`.
#guard
  let hCli := ApiGroup.toHandleClient authTestRoutes bearerCfg TokenTextCodec.keyedToken
    authTestServer
  let h0 := SessionHandle.init KeyedToken SessionState.anon
  let (resLogin, st1) := (hCli.login h0 "alice").run {}
  match resLogin with
  | .ok ⟨msg, hActive⟩ =>
    let (resLogout, _) := (hCli.logout hActive ()).run st1
    msg == "welcome:alice" &&
      (match resLogout with
       | .ok ⟨(), hAnon⟩ => hAnon.token.isSome
       | .error _ => false)
  | .error _ => false

-- 17. `mountPublicAndSession` tags merged 405 with `x-auth-error: method_not_allowed`.
#guard
  let stub : Handler Id (HttpWire HttpBody) :=
    ⟨fun _ ↦ (⟨.notFound, [], .empty⟩ : HttpResponse)⟩
  let mounted := mountPublicAndSession publicApi sessionApi stub stub
  let r405 : HttpResponse := mounted ⟨.delete, ["items"], [], [], .empty, none⟩
  r405.status.toCode == 405 &&
    lookupHeader r405.headers bearerCfg.authErrorHeader == some "method_not_allowed"

#guard
  let sessCli := (bearerClientMiddleware bearerCfg TokenTextCodec.keyedToken).apply authTestServer
  let h0 : SessionHandle KeyedToken SessionState.anon :=
    SessionHandle.init KeyedToken SessionState.anon
  let (resLogin, st1) :=
    (loginEp.callHandle SessionClientError.auth SessionClientError.decode
      sessCli h0 "alice").run {}
  match resLogin with
  | .ok ⟨msg, hActive⟩ =>
    -- `hActive` has static type `SessionHandle KeyedToken (SessionState.active "alice")`!
    let (resLogout, _) :=
      (logoutEp.callHandle SessionClientError.auth SessionClientError.decode
        sessCli hActive ()).run st1
    msg == "welcome:alice" &&
      (match resLogout with
       | .ok ⟨(), hAnon⟩ => hAnon.token.isSome
       | .error _ => false)
  | .error _ => false

-- 18. `ApiGroup.toHandleClientFlat` eliminates double `Except` wrapping (happy path, outer
--     `ExceptT` error, and inner auth error), `callBorrowHandle` works on `.borrow`, and
--     `Endpoint.callHandleRecover` preserves rotated tokens on decode failure.
#guard
  let wireExcept : Handler (ExceptT SessionClientError (StateT RefStore Id)) (HttpWire HttpBody) :=
    ⟨fun req ↦ ExceptT.mk (pure <$> authTestServer req)⟩
  let hFlat := ApiGroup.toHandleClientFlat authTestRoutes bearerCfg TokenTextCodec.keyedToken
    SessionClientError.auth SessionClientError.decode wireExcept
  let h0 := SessionHandle.init KeyedToken SessionState.anon
  let (resOk, _) := (ExceptT.run (do
    let ⟨msg, hActive⟩ ← hFlat.login h0 "alice"
    let ⟨(), hAnon⟩ ← hFlat.logout hActive ()
    pure (msg, hAnon.token.isSome))).run {}
  let outerFailWire : Handler (ExceptT String Id) (HttpWire HttpBody) :=
    ⟨fun _ ↦ throw "transport-down"⟩
  let hFlatOuter := ApiGroup.toHandleClientFlat authTestRoutes bearerCfg TokenTextCodec.keyedToken
    (fun _ ↦ "auth") (fun _ _ ↦ "decode") outerFailWire
  let outerErr := ExceptT.run (hFlatOuter.login h0 "alice")
  let innerFailWire : Handler (ExceptT SessionClientError Id) (HttpWire HttpBody) :=
    ⟨fun _ ↦ pure ⟨.forbidden, [(bearerCfg.authErrorHeader, "forbidden")], .empty⟩⟩
  let hFlatInner := ApiGroup.toHandleClientFlat authTestRoutes bearerCfg TokenTextCodec.keyedToken
    SessionClientError.auth SessionClientError.decode innerFailWire
  let innerErr := ExceptT.run (hFlatInner.login h0 "alice")
  (match resOk with | .ok ("welcome:alice", true) => true | _ => false) &&
  (match outerErr with | .error "transport-down" => true | _ => false) &&
  (match innerErr with | .error (.auth (.badRequest .forbidden)) => true | _ => false)

#guard
  let sessCli := (bearerClientMiddleware bearerCfg TokenTextCodec.keyedToken).apply authTestServer
  let h0 := SessionHandle.init KeyedToken SessionState.anon
  let (resLogin, st1) :=
    (loginEp.callHandle SessionClientError.auth SessionClientError.decode
      sessCli h0 "alice").run {}
  match resLogin with
  | .ok ⟨_, hActive⟩ =>
    let hAlice : SessionHandle KeyedToken "alice" := ⟨hActive.token⟩
    let (resGet, _) :=
      (getItemEp.callBorrowHandle SessionClientError.auth SessionClientError.decode
        sessCli hAlice 1).run st1
    match resGet with
    | .ok (.ok "alice:item1") => true
    | _ => false
  | .error _ => false

#guard
  let fakeTok : SealedToken := testSealer.mint ⟨.anon, 99, none⟩ ()
  let badWire : Handler Id (HttpWire HttpBody) :=
    ⟨fun _ ↦ ⟨.ok, [(bearerCfg.newTokenHeader, TokenTextCodec.sealedToken.toText fakeTok)],
      .json (.num 123)⟩⟩
  let sessCli := (bearerClientMiddleware bearerCfg TokenTextCodec.sealedToken).apply badWire
  let h0 : SessionHandle SealedToken SessionState.anon :=
    SessionHandle.init SealedToken SessionState.anon
  match loginEp.callHandleRecover SessionClientError.auth SessionClientError.decode
      sessCli h0 "alice" with
  | .error (.decode _ _, some tok) => tok == fakeTok
  | _ => false

end PolyFunServer.AuthTest.Http
