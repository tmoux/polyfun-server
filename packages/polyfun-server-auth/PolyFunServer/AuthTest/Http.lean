import PolyFunServer.Auth.Http

/-!
# Tests for `PolyFunServer.Auth.Http`

Exercises trie-backed `ApiSpec.toProtocolCodec`, `AuthErrorTag`, `bearerServerMiddleware`,
`bearerClientMiddleware`, `parseAllowHeader` via `Std.Http.Method.ofString?`, unified
`ServiceClient`, `SessionHandle`, `SessionT`, `.borrow`/`.consume`/`.spawn` return signatures,
`Endpoint.callHandleRecover`, `mountMiddleware` (`WithinCharge` + `mountMiddleware_disjoint`),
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

instance : ErrorStatus ItemErr where
  toStatus | .missing => .notFound

/-- `POST /login` in `anon` transitions (`.consume`) into `active user`. -/
abbrev loginInnerEp : Endpoint PUnit (Option SessionState) :=
  "login" :> Body String :> Post String
    |>.consumeWithParams fun _ user _ ↦ some (.active user)

/-- Scoped `POST /login` API active only in `.anon`. -/
abbrev loginEp : ApiSpec SessionState :=
  ApiSpec.whenStay SessionState.anonPred loginInnerEp

/-- `GET /items/:id` in `active uid` borrows the session token with `Except ItemErr String`. -/
abbrev getItemEp : Endpoint String :=
  "items" :> Capture "id" Nat :> Get (Except ItemErr String)

/-- `POST /items` in `active uid` shares the `/items` path with a public `GET /items`. -/
abbrev createItemEp : Endpoint String :=
  "items" :> Body String :> Post (Created String)

/-- Read-only authenticated item routes scoped under `SessionState.activePreview`. -/
abbrev itemsApi : ApiSpec SessionState :=
  ApiSpec.focusBorrow SessionState.activePreview (getItemEp :<|> createItemEp)

/-- `POST /delegate` in `active uid` spawns a child token while keeping the parent valid. -/
abbrev delegateInnerEp : Endpoint String String :=
  "delegate" :> Post String |>.spawn fun uid _ ↦ uid

/-- Scoped `POST /delegate` API active only in `.active _`. -/
abbrev delegateEp : ApiSpec SessionState :=
  ApiSpec.focusOptic SessionState.activePreview (fun _ u ↦ .active u)
    (by intro s u h; cases s <;> simp_all [SessionState.activePreview]) delegateInnerEp

/-- `POST /logout` in `active uid` consumes the token and returns to `anon`. -/
abbrev logoutInnerEp : Endpoint String SessionState :=
  "logout" :> Post NoContent |>.consume fun _ _ ↦ .anon

/-- Scoped `POST /logout` API active only in `.active _`. -/
abbrev logoutEp : ApiSpec SessionState :=
  ApiSpec.guard SessionState.activePreview logoutInnerEp

/-- Combined session `ApiSpec`. -/
abbrev sessionApi : ApiSpec SessionState :=
  loginEp :<|> itemsApi :<|> delegateEp :<|> logoutEp

/-- Public health endpoint. -/
abbrev healthEp : Endpoint :=
  "health" :> Get PlainText

/-- Public items list endpoint sharing `/items` with `sessionApi`. -/
abbrev publicItemsEp : Endpoint :=
  "items" :> Get String

/-- Public API with `/health` and `GET /items` sharing `/items` with `sessionApi`. -/
abbrev publicApi : ApiSpec :=
  healthEp :<|> publicItemsEp

theorem sessionApi_borrowSafe : sessionApi.borrowSafe = true := by decide
theorem sessionApi_lawful : sessionApi.Lawful := by api_lawful
theorem sessionApi_wf : ∀ s : SessionState, sessionApi.WellFormedAt s = true :=
  sessionApi.wellFormedAt_of_globallyWellFormed (by decide)

/-- Compiled `Protocol` and lawful trie-backed `ProtocolCodec`. -/
abbrev sessionProto : Protocol SessionState := sessionApi.toProtocol .anon
abbrev sessionCodec : ProtocolCodec sessionProto (HttpRequest HttpBody) (HttpResponse HttpBody)
    RouteError :=
  sessionApi.toProtocolCodec .anon

instance : sessionCodec.Lawful := sessionApi.toProtocolCodec_lawful .anon

/-- Pure in-memory session server for tests. -/
def sessionHandlers : sessionApi.ServerT Id :=
  (fun (user : String) ↦ (s!"welcome:{user}" : Id String)) :<|>
  ((fun (uid : String) (id : Nat) ↦
      (if id == 1 then .ok s!"{uid}:item1" else .error .missing : Id (Except ItemErr String))) :<|>
   (fun (uid : String) (name : String) ↦ (s!"created:{uid}:{name}" : Id String))) :<|>
  (fun (uid : String) ↦ (s!"child:{uid}" : Id String)) :<|>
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

-- 3. `parseAllowHeader` delegates to `Std.Http.Method.ofString?`, covering extension methods.
#guard
  parseAllowHeader "GET, PROPFIND, MKCOL, BOGUS" == [.get, .propfind, .mkcol]

-- 4. Malformed, wrong-scheme, duplicate Authorization, tampered, and expired tokens all -> 401.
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
    rBasic.status.toCode == 401 && rBadTok.status.toCode == 401 &&
    rDup.status.toCode == 401 && rTampered.status.toCode == 401 &&
    rExpired.status.toCode == 401 &&
    lookupHeader rExpired.headers "x-auth-error" == some "expired"

-- 5. Full session flow: case-insensitive scheme, 403 wrong-state, borrowed 200 & 404 domain err,
--    logout (204 + rotated token), and replay rejection (409).
#guard
  let (loginResp, st1) :=
    (compiledHttpServer 10 ⟨.post, ["login"], [], [], .json (.str "alice"), none⟩).run {}
  match lookupHeader loginResp.headers "x-session-token" with
  | none => false
  | some tok =>
    let authHdr := [("Authorization", "bearer   " ++ tok)]
    let (reloginResp, st2) :=
      (compiledHttpServer 10 ⟨.post, ["login"], [], authHdr, .json (.str "bob"), none⟩).run st1
    let (itemResp1, st3) :=
      (compiledHttpServer 10 ⟨.get, ["items", "1"], [], authHdr, .empty, none⟩).run st2
    let (itemResp2, st4) :=
      (compiledHttpServer 10 ⟨.get, ["items", "99"], [], authHdr, .empty, none⟩).run st3
    let (logoutResp, st5) :=
      (compiledHttpServer 10 ⟨.post, ["logout"], [], authHdr, .empty, none⟩).run st4
    let (replayResp, _) :=
      (compiledHttpServer 10 ⟨.post, ["logout"], [], authHdr, .empty, none⟩).run st5
    loginResp.status.toCode == 200 && reloginResp.status.toCode == 403 && st2 == st1 &&
    itemResp1.status.toCode == 200 && (lookupHeader itemResp1.headers "x-session-token").isNone &&
    itemResp2.status.toCode == 404 && (lookupHeader itemResp2.headers "x-auth-error").isNone &&
    (match decodeBearerResponse bearerCfg TokenTextCodec.sealedToken itemResp2 with
     | .ok acc => acc.newToken.isNone && acc.body.status.toCode == 404
     | .error _ => false) &&
    logoutResp.status.toCode == 204 && (lookupHeader logoutResp.headers "x-session-token").isSome &&
    replayResp.status.toCode == 409 &&
    lookupHeader replayResp.headers "x-auth-error" == some "replayed"

-- 6. End-to-end executable `bearerClientMiddleware` over `compiledHttpServer`.
#guard
  let client := (bearerClientMiddleware bearerCfg TokenTextCodec.sealedToken).apply
    (compiledHttpServer 10)
  let (r1, st1) := (client ⟨none, ⟨.post, ["login"], [], [], .json (.str "alice"), none⟩⟩).run {}
  match r1 with
  | .ok ⟨resp1, some tok⟩ =>
    let (r2, _) := (client ⟨some tok, ⟨.get, ["items", "1"], [], [], .empty, none⟩⟩).run st1
    match r2 with
    | .ok ⟨resp2, none⟩ => resp1.status.toCode == 200 && resp2.status.toCode == 200
    | _ => false
  | _ => false

-- 7. `mountPublicAndSession` routes shared `/items` and tags merged 405 Allow.
#guard
  let pubServerT : publicApi.ServerT (StateT RefStore Id) :=
    ⟨(pure (PlainText.mk "ok") : StateT RefStore Id PlainText),
     (pure "public-list" : StateT RefStore Id String)⟩
  let pubHandler := (httpServer publicApi).apply pubServerT.toPFunctorHandler
  let combined := mountPublicAndSession publicApi sessionApi pubHandler (compiledHttpServer 10)
  let (rHealth, _) := (combined ⟨.get, ["health"], [], [], .empty, none⟩).run {}
  let (rPubItems, _) := (combined ⟨.get, ["items"], [], [], .empty, none⟩).run {}
  let (rSessUnauth, _) :=
    (combined ⟨.post, ["items"], [], [], .json (.str "note"), none⟩).run {}
  let (rMerged405, _) := (combined ⟨.delete, ["items"], [], [], .empty, none⟩).run {}
  rHealth.status.toCode == 200 && rPubItems.status.toCode == 200 &&
  rSessUnauth.status.toCode == 401 && rMerged405.status.toCode == 405 &&
  lookupHeader rMerged405.headers "allow" == some "GET, POST" &&
  lookupHeader rMerged405.headers bearerCfg.authErrorHeader == some "method_not_allowed"

-- 8. Named `ApiGroup`s, `ServiceClient`, `.borrow`/`.consume`/`.spawn`, and `SessionT`.
structure PublicTestGroup where
  health : Endpoint := healthEp
  items : Endpoint := publicItemsEp
  deriving ApiGroup

structure AuthTestGroup where
  login : ApiSpec SessionState := loginEp
  getItem : ApiSpec SessionState := ApiSpec.focusBorrow SessionState.activePreview getItemEp
  delegate : ApiSpec SessionState := delegateEp
  logout : ApiSpec SessionState := logoutEp
  deriving ApiGroup

abbrev pubTestRoutes : PublicTestGroup := {}
abbrev authTestRoutes : AuthTestGroup := {}

def mountedTestServer : Handler (StateT RefStore Id) (HttpWire HttpBody) :=
  let pubH := (httpServer publicApi).apply
    (ApiSpec.ServerT.toPFunctorHandler
      (⟨(pure (PlainText.mk "ok") : StateT RefStore Id PlainText),
        (pure "pub-list" : StateT RefStore Id String)⟩ : publicApi.ServerT (StateT RefStore Id)))
  mountPublicAndSession publicApi sessionApi pubH (compiledHttpServer 10)

#guard
  let svc := ServiceClient.ofPureWire pubTestRoutes authTestRoutes bearerCfg
    TokenTextCodec.sealedToken mountedTestServer
  let h0 := SessionHandle.init SealedToken SessionState.anon
  let (res, _) := (do
    let hp : PlainText ← svc.pub.health
    let ⟨msg, hActive⟩ ← svc.session.login h0 "alice"
    let item1 ← svc.session.getItem hActive 1
    let item99 ← svc.session.getItem hActive 99
    let ⟨childMsg, hChild⟩ ← svc.session.delegate hActive
    let ⟨(), hAnon⟩ ← svc.session.logout hChild
    let stillValid ← svc.session.getItem hActive 1
    pure (hp.text, msg, item1, item99, childMsg, hAnon.token.isSome, stillValid)).run.run {}
  match res with
  | .ok ("ok", "welcome:alice", .ok "alice:item1", .error .missing,
      "child:alice", true, .ok "alice:item1") => true
  | _ => false

#guard
  let svc := ServiceClient.ofPureWire pubTestRoutes authTestRoutes bearerCfg
    TokenTextCodec.sealedToken mountedTestServer
  let h0 := SessionHandle.init SealedToken SessionState.anon
  let sessAct :
      SessionT SealedToken SessionClientError (StateT RefStore Id) SessionState.anon String := do
    let hInit ← read
    let ⟨_, hActive⟩ ← svc.session.login hInit "alice"
    SessionT.enter hActive do
      let h ← read
      match ← svc.session.getItem h 1 with
      | .ok s => pure s
      | .error _ => pure "missing"
  match (SessionT.run h0 sessAct).run {} with
  | (.ok "alice:item1", _) => true
  | _ => false

-- 9. Decode failure on `.consume` retains rotated token via `callHandleRecover`, and
--    dependent `Endpoint.refine` works via `toSessionClient`.
#guard
  let fakeTok : SealedToken := testSealer.mint ⟨.anon, 99, none⟩ ()
  let badWire : Handler Id (HttpWire HttpBody) :=
    ⟨fun _ ↦ ⟨.ok, [(bearerCfg.newTokenHeader, TokenTextCodec.sealedToken.toText fakeTok)],
      .json (.num 123)⟩⟩
  let sessCli := (bearerClientMiddleware bearerCfg TokenTextCodec.sealedToken).apply badWire
  let h0 : SessionHandle SealedToken PUnit.unit := .init SealedToken PUnit.unit
  match loginInnerEp.callHandleRecover SessionClientError.auth SessionClientError.decode
      sessCli h0 "alice" with
  | .error (.decode _ _, some tok) => tok == fakeTok
  | _ => false

abbrev ownedCheckEp : Endpoint String :=
  "owned" :> (Get String).refine fun uid _ s ↦ s == uid

#guard
  let okWire : Handler Id (HttpWire HttpBody) :=
    ⟨fun _ ↦ ⟨.ok, [], .json (.str "alice")⟩⟩
  let hAlice : SessionHandle SealedToken "alice" := .init SealedToken "alice"
  let hBob : SessionHandle SealedToken "bob" := .init SealedToken "bob"
  let rA := (ApiGroup.toSessionClient ownedCheckEp bearerCfg TokenTextCodec.sealedToken okWire
    (by decide) hAlice).run
  let rB := (ApiGroup.toSessionClient ownedCheckEp bearerCfg TokenTextCodec.sealedToken okWire
    (by decide) hBob).run
  (match rA with | .ok ⟨"alice", _⟩ => true | _ => false) &&
  (match rB with | .error (.decode _ _) => true | _ => false)

-- 10. Distinct 401/403/404 tags, `AuthErrorTag` round-trip, and `DisjointWith`.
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
  publicApi.DisjointWith sessionApi == true && sessionApi.DisjointWith sessionApi == false

-- 11. Proof instantiations: charge bounds, `mountMiddleware_disjoint`, round-trips.
example :
    (bearerServerMiddleware (TokErr := SealError DecodeError) sessionApi bearerCfg
      TokenTextCodec.sealedToken).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  bearerServerMiddleware_withinCharge sessionApi bearerCfg TokenTextCodec.sealedToken

example :
    (bearerClientMiddleware bearerCfg TokenTextCodec.sealedToken).WithinCharge
      (fun _ ↦ 1) (fun _ ↦ 1) :=
  bearerClientMiddleware_withinCharge bearerCfg TokenTextCodec.sealedToken

example :
    (mountMiddleware publicApi sessionApi bearerCfg).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  mountMiddleware_withinCharge publicApi sessionApi bearerCfg

example (s : SessionState) (req : HttpRequest HttpBody) (r : sessionApi.toTransitionSpec.Req s)
    (hmatch : sessionApi.matchRequestAt s req = .ok r) :
    mountMiddleware publicApi sessionApi bearerCfg req =
      FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inr req) :=
  mountMiddleware_disjoint publicApi sessionApi (by decide) s req r hmatch bearerCfg

example (tok' : SealedToken)
    (srv : Handler Id (StatelessF SealedToken (HttpRequest HttpBody) (HttpResponse HttpBody)
      (SealError DecodeError) RouteError))
    (hok : srv ⟨none, loginInnerEp.encodeRequest "alice"⟩ =
      pure (.ok ⟨loginInnerEp.encodeResponse (s := PUnit.unit) (p := "alice") "welcome:alice",
        some tok'⟩)) :
    loginInnerEp.callHandleRecover SessionClientError.auth SessionClientError.decode
        ((bearerClientMiddleware bearerCfg TokenTextCodec.sealedToken).apply
          ((bearerServerMiddleware sessionApi bearerCfg TokenTextCodec.sealedToken).apply srv))
        (SessionHandle.init SealedToken PUnit.unit) "alice" =
      pure (.ok ⟨"welcome:alice", ⟨some tok'⟩⟩) :=
  loginInnerEp.callHandleRecover_bearerServer_ok sessionApi bearerCfg TokenTextCodec.sealedToken
    (by decide) SessionClientError.auth SessionClientError.decode srv
    (SessionHandle.init SealedToken PUnit.unit) (some tok') "alice" "welcome:alice" []
    rfl (fun _ h ↦ nomatch h) rfl rfl (fun _ ↦ rfl) hok

-- 12. Missing successor token on `.consume`, `ExceptT` outer/inner error propagation, and
--     `ServiceClient` wrong-state (`403`) and replay (`409`) rejection.
#guard
  let noTokWire : Handler Id (HttpWire HttpBody) :=
    ⟨fun _ ↦ ⟨.ok, [], .json (.str "welcome:alice")⟩⟩
  let sessCli := (bearerClientMiddleware bearerCfg TokenTextCodec.sealedToken).apply noTokWire
  let h0 : SessionHandle SealedToken PUnit.unit := .init SealedToken PUnit.unit
  match loginInnerEp.callSession SessionClientError.auth SessionClientError.decode
      sessCli h0.token PUnit.unit "alice" with
  | (.error (.auth (.badToken _)), none) => true
  | _ => false

#guard
  let outerFailWire : Handler (ExceptT SessionClientError Id) (HttpWire HttpBody) :=
    ⟨fun _ ↦ throw (.decode .serviceUnavailable (.invalidValue "transport down"))⟩
  let innerFailWire : Handler (ExceptT SessionClientError Id) (HttpWire HttpBody) :=
    ⟨fun _ ↦ pure ⟨.forbidden,
      [(bearerCfg.authErrorHeader, "forbidden")], .empty⟩⟩
  let svcOut := ServiceClient.ofGroups pubTestRoutes authTestRoutes bearerCfg
    TokenTextCodec.sealedToken SessionClientError.auth SessionClientError.decode outerFailWire
  let svcIn := ServiceClient.ofGroups pubTestRoutes authTestRoutes bearerCfg
    TokenTextCodec.sealedToken SessionClientError.auth SessionClientError.decode innerFailWire
  let h0 := SessionHandle.init SealedToken SessionState.anon
  (match (svcOut.session.login h0 "alice").run with
   | .error (.decode .serviceUnavailable (.invalidValue "transport down")) => true | _ => false) &&
  (match (svcIn.session.login h0 "alice").run with
   | .error (.auth (.badRequest .forbidden)) => true | _ => false)

#guard
  let svc := ServiceClient.ofPureWire pubTestRoutes authTestRoutes bearerCfg
    TokenTextCodec.sealedToken mountedTestServer
  let h0 := SessionHandle.init SealedToken SessionState.anon
  let (res, _) := (do
    let ⟨_, hActive⟩ ← svc.session.login h0 "alice"
    let hWrong : SessionHandle SealedToken SessionState.anon := { token := hActive.token }
    let badState ← ExceptT.lift (svc.session.login hWrong "bob").run
    let badOk := match badState with
      | .error (.auth (.badRequest .forbidden)) => true | _ => false
    let ⟨(), _⟩ ← svc.session.logout hActive
    let replayed ← ExceptT.lift (svc.session.logout hActive).run
    let replayOk := match replayed with
      | .error (.auth .replayed) => true | _ => false
    pure (badOk && replayOk)).run.run {}
  match res with
  | .ok true => true
  | _ => false

-- 13. Typecheck `mkConcurrentRefBackend` instantiation in `IO`.
def makeConcurrentServer : IO (Handler IO (HttpWire HttpBody)) := do
  let ioSrv : sessionProto.Server IO := (sessionHandlers.hoist (fun a ↦ pure a)).toServer
  let backend ← mkConcurrentRefBackend ioSrv (pure 10) testSealer (fun _ ↦ ())
  pure <| ((bearerServerMiddleware sessionApi bearerCfg TokenTextCodec.sealedToken).andThen
    (compile (AuthConfig.ofTtl (fun _ ↦ some 60)) sessionCodec)).apply backend

end PolyFunServer.AuthTest.Http
