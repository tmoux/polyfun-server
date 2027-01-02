import LSpec
import PolyFunServer.Auth.Http
import PolyFunServer.Api.DSL

/-!
# Tests for `PolyFunServer.Auth.Http`

Exercises trie-backed `ApiSpec.toProtocolCodec`, `AuthErrorTag`, `bearerServerMiddleware`,
`bearerClientMiddleware`, `parseAllowHeader` via `Std.Http.Method.ofString?`, unified
`ServiceClient`, `SessionHandle`, `.borrow`/`.consume`/`.spawn` return signatures,
`Endpoint.callHandle`, `mountMiddleware` (`WithinCharge` + `mountMiddleware_disjoint`),
and `mkConcurrentRefBackend`.
-/

namespace PolyFunServer.AuthTest.Http

open LSpec PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.DSL

/-- Minimal two-state session protocol for HTTP auth adapter tests. -/
inductive SessionState where
  /-- Initial unauthenticated state. -/
  | anon
  /-- Authenticated state for user `uid`. -/
  | active (uid : String)
  deriving DecidableEq, Repr, Wire

/-- Domain error returned by an authenticated endpoint (to ensure 404 domain errors
round-trip as `TokenReply` rather than `AuthError`). -/
inductive ItemErr where
  /-- Requested item does not exist. -/
  | missing
  deriving DecidableEq, Repr, Wire

instance : ErrorStatus ItemErr where
  toStatus | .missing => .notFound

/-- `POST /login` in `anon` transitions (`.consume`) into `active user`. -/
abbrev loginInnerEp : Endpoint PUnit (Option SessionState) :=
  "login" :> Body String :> Post String
    |>.consumeWithParams fun _ user _ ↦ some (.active user)

/-- Scoped `POST /login` API active only in `.anon`. -/
abbrev loginEp : ApiSpec SessionState :=
  ApiSpec.whenStay (when% | .anon) loginInnerEp

/-- `GET /items/:id` in `active uid` borrows the session token with `Except ItemErr String`. -/
abbrev getItemEp : Endpoint String :=
  "items" :> Capture "id" Nat :> Get (Except ItemErr String)

/-- `POST /items` in `active uid` shares the `/items` path with a public `GET /items`. -/
abbrev createItemEp : Endpoint String :=
  "items" :> Body String :> Post (Created String)

/-- Preview extracting the active user id. -/
abbrev activePreview : SessionState → Option String :=
  prism% | .active u => u

/-- Read-only authenticated item routes scoped under `activePreview`. -/
abbrev itemsApi : ApiSpec SessionState :=
  ApiSpec.focusBorrow activePreview (getItemEp :<|> createItemEp)

/-- `POST /delegate` in `active uid` spawns a child token while keeping the parent valid. -/
abbrev delegateInnerEp : Endpoint String String :=
  "delegate" :> Post String |>.spawn fun uid _ ↦ uid

/-- Scoped `POST /delegate` API active only in `.active _`. -/
abbrev delegateEp : ApiSpec SessionState :=
  ApiSpec.focus activePreview (fun _ u ↦ .active u)
    (by intro s u h; cases s <;> simp_all [activePreview]) delegateInnerEp

/-- `POST /logout` in `active uid` consumes the token and returns to `anon`. -/
abbrev logoutInnerEp : Endpoint String SessionState :=
  "logout" :> Post NoContent |>.consume fun _ _ ↦ .anon

/-- Scoped `POST /logout` API active only in `.active _`. -/
abbrev logoutEp : ApiSpec SessionState :=
  ApiSpec.guard activePreview logoutInnerEp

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
theorem sessionApi_wf : ∀ s : SessionState, sessionApi.wellFormedAt s = true :=
  sessionApi.wellFormedAt_of_globallyWellFormed (by decide)

/-- Compiled `Protocol` and lawful trie-backed `ProtocolCodec`. -/
abbrev sessionProto : Protocol SessionState := sessionApi.toProtocol .anon
abbrev sessionCodec : ProtocolCodec sessionProto (HttpRequest HttpBody) (HttpResponse HttpBody)
    RouteError :=
  sessionApi.toProtocolCodec .anon

instance : sessionCodec.Lawful := sessionApi.toProtocolCodec_lawful .anon

/-- Pure in-memory session server for tests. -/
def sessionHandlers : sessionApi.Server Id :=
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
    Handler (StateT RefNullifierState Id) (HttpWire HttpBody) :=
  ((bearerServerMiddleware sessionApi bearerCfg SealedToken.textCodec).andThen
    (compile (TokenPolicy.ofTtl (fun _ ↦ some 60)) sessionCodec)).wrap
      (refBackend sessionHandlers.toServer (pure now) testSealer (fun _ ↦ ()))

private def authMiddlewareSpec : Spec :=
  describe "Bearer middleware error handling and Allow parsing" do
    it "returns 401, 404, 405, and 400 with expected headers" do
      let r401 := ((compiledHttpServer 10 ⟨.get, ["items", "1"], [], [], .empty, none⟩).run {}).1
      shouldBe r401.status.toCode 401
      shouldBe (lookupHeader r401.headers "www-authenticate") (some "Bearer")
      let r404 := ((compiledHttpServer 10 ⟨.get, ["nonexistent"], [], [], .empty, none⟩).run {}).1
      let r405 := ((compiledHttpServer 10 ⟨.delete, ["login"], [], [], .empty, none⟩).run {}).1
      let r400 :=
        ((compiledHttpServer 10 ⟨.post, ["login"], [], [], .json (.num 42), none⟩).run {}).1
      let dec405 := decodeBearerResponse bearerCfg SealedToken.textCodec r405
      shouldBe r404.status.toCode 404
      shouldBe r405.status.toCode 405
      expect (match dec405 with
        | .error (.requestError (.methodNotAllowed [.post])) => true | _ => false)
      shouldBe r400.status.toCode 400
      shouldBe (parseAllowHeader "GET, PROPFIND, MKCOL, BOGUS") [.get, .propfind, .mkcol]
    it "rejects wrong scheme, malformed, duplicate, tampered, and expired tokens" do
      let rBasic := ((compiledHttpServer 10 ⟨.get, ["items", "1"], [],
        [("Authorization", "Basic abc")], .empty, none⟩).run {}).1
      let rBadTok := ((compiledHttpServer 10 ⟨.get, ["items", "1"], [],
        [("Authorization", "Bearer !!!not-valid!!!")], .empty, none⟩).run {}).1
      let (loginResp, st1) :=
        (compiledHttpServer 10 ⟨.post, ["login"], [], [], .json (.str "alice"), none⟩).run {}
      match lookupHeader loginResp.headers "x-session-token" with
      | none => fail "missing login token"
      | some tok =>
        let rDup := ((compiledHttpServer 10 ⟨.get, ["items", "1"], [],
          [("authorization", "Bearer " ++ tok), ("Authorization", "Bearer " ++ tok)],
          .empty, none⟩).run st1).1
        let rTampered := ((compiledHttpServer 10 ⟨.get, ["items", "1"], [],
          [("authorization", "Bearer " ++ tok ++ "A")], .empty, none⟩).run st1).1
        let rExpired := ((compiledHttpServer 70 ⟨.get, ["items", "1"], [],
          [("authorization", "Bearer " ++ tok)], .empty, none⟩).run st1).1
        shouldBe rBasic.status.toCode 401
        shouldBe rBadTok.status.toCode 401
        shouldBe rDup.status.toCode 401
        shouldBe rTampered.status.toCode 401
        shouldBe rExpired.status.toCode 401
        shouldBe (lookupHeader rExpired.headers "x-auth-error") (some "expired")

private def sessionFlowSpec : Spec :=
  describe "Bearer session lifecycle" do
    it "handles wrong-state 403, borrowed 200/404, logout 204, and replay 409" do
      let (loginResp, st1) :=
        (compiledHttpServer 10 ⟨.post, ["login"], [], [], .json (.str "alice"), none⟩).run {}
      match lookupHeader loginResp.headers "x-session-token" with
      | none => fail "missing login token"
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
        expect (loginResp.status.toCode == 200 && reloginResp.status.toCode == 403 && st2 == st1)
        expect (itemResp1.status.toCode == 200 &&
          (lookupHeader itemResp1.headers "x-session-token").isNone)
        expect (itemResp2.status.toCode == 404 &&
          (lookupHeader itemResp2.headers "x-auth-error").isNone)
        expect (match decodeBearerResponse bearerCfg SealedToken.textCodec itemResp2 with
          | .ok acc => acc.newToken.isNone && acc.body.status.toCode == 404
          | .error _ => false)
        expect (logoutResp.status.toCode == 204 &&
          (lookupHeader logoutResp.headers "x-session-token").isSome &&
          replayResp.status.toCode == 409 &&
          lookupHeader replayResp.headers "x-auth-error" == some "replayed")

private def clientMountSpec : Spec :=
  describe "Bearer client middleware and public mount" do
    it "runs bearerClientMiddleware and mountPublicAndSession" do
      let client := (bearerClientMiddleware bearerCfg SealedToken.textCodec).wrap
        (compiledHttpServer 10)
      let loginReq : HttpRequest HttpBody :=
        ⟨.post, ["login"], [], [], .json (.str "alice"), none⟩
      let (r1, st1) := (client ⟨none, loginReq⟩).run {}
      match r1 with
      | .ok ⟨resp1, some tok⟩ =>
        let (r2, _) := (client ⟨some tok, ⟨.get, ["items", "1"], [], [], .empty, none⟩⟩).run st1
        expect (match r2 with
          | .ok ⟨resp2, none⟩ => resp1.status.toCode == 200 && resp2.status.toCode == 200
          | _ => false)
      | _ => fail "client login failed"
      let pubSrv : publicApi.Server (StateT RefNullifierState Id) :=
        ⟨(pure (PlainText.mk "ok") : StateT RefNullifierState Id PlainText),
         (pure "public-list" : StateT RefNullifierState Id String)⟩
      let pubHandler := (routerMiddleware publicApi).wrap pubSrv.toPFunctorHandler
      let combined := mountPublicAndSession publicApi sessionApi pubHandler (compiledHttpServer 10)
      let (rHealth, _) := (combined ⟨.get, ["health"], [], [], .empty, none⟩).run {}
      let (rPubItems, _) := (combined ⟨.get, ["items"], [], [], .empty, none⟩).run {}
      let (rSessUnauth, _) :=
        (combined ⟨.post, ["items"], [], [], .json (.str "note"), none⟩).run {}
      let (rMerged405, _) := (combined ⟨.delete, ["items"], [], [], .empty, none⟩).run {}
      expect (rHealth.status.toCode == 200 && rPubItems.status.toCode == 200 &&
        rSessUnauth.status.toCode == 401 && rMerged405.status.toCode == 405 &&
        lookupHeader rMerged405.headers "allow" == some "GET, POST" &&
        lookupHeader rMerged405.headers bearerCfg.authErrorHeader == some "method_not_allowed")

-- 8. Named `RouteGroup`s, flat `ServiceClient`, and `.borrow`/`.consume`/`.spawn` signatures.
structure PublicTestGroup where
  health : Endpoint := healthEp
  items : Endpoint := publicItemsEp
  deriving RouteGroup

structure AuthTestGroup where
  login : ApiSpec SessionState := loginEp
  getItem : ApiSpec SessionState := ApiSpec.focusBorrow activePreview getItemEp
  delegate : ApiSpec SessionState := delegateEp
  logout : ApiSpec SessionState := logoutEp
  deriving RouteGroup

abbrev pubTestRoutes : PublicTestGroup := {}
abbrev authTestRoutes : AuthTestGroup := {}

def mountedTestServer : Handler (StateT RefNullifierState Id) (HttpWire HttpBody) :=
  let pubH := (routerMiddleware publicApi).wrap
    (ApiSpec.Server.toPFunctorHandler
      (⟨(pure (PlainText.mk "ok") : StateT RefNullifierState Id PlainText),
        (pure "pub-list" : StateT RefNullifierState Id String)⟩ :
          publicApi.Server (StateT RefNullifierState Id)))
  mountPublicAndSession publicApi sessionApi pubH (compiledHttpServer 10)

private def sessionClientSpec : Spec :=
  describe "ServiceClient and error tags" do
    it "runs flat ServiceClient borrow/consume/spawn workflow" do
      let svc := ServiceClient.ofPureWire (Tok := SealedToken) pubTestRoutes authTestRoutes
        bearerCfg mountedTestServer
      let (hp, st0) := svc.pub.health.run {}
      match hp with
      | .error _ => fail "health failed"
      | .ok hTxt =>
        let (loginRes, st1) := (svc.session.login none "alice").run st0
        match loginRes with
        | .ok (msg, tokActive) =>
          let (item1, st2) := (svc.session.getItem tokActive 1).run st1
          let (item99, st3) := (svc.session.getItem tokActive 99).run st2
          let (delRes, st4) := (svc.session.delegate tokActive).run st3
          match delRes with
          | .ok (childMsg, tokChild) =>
            let (outRes, st5) := (svc.session.logout tokChild).run st4
            let (stillValid, _) := (svc.session.getItem tokActive 1).run st5
            expect (hTxt.text == "ok" && msg == "welcome:alice" &&
              (item1 matches .ok (.ok "alice:item1")) &&
              (item99 matches .ok (.error .missing)) &&
              childMsg == "child:alice" &&
              (outRes matches .ok ((), _)) &&
              (stillValid matches .ok (.ok "alice:item1")))
          | .error _ => fail "delegate failed"
        | .error _ => fail "login failed"
    it "distinguishes 401/403/404 tags and disjointWith" do
      let r401 := authErrorToHttpResponse (TokErr := String) sessionApi bearerCfg.toErrorConfig
        false ⟨.post, ["logout"], [], [], .empty, none⟩ (.requestError .notFound)
      let r403 := authErrorToHttpResponse (TokErr := String) sessionApi bearerCfg.toErrorConfig
        true ⟨.post, ["logout"], [], [], .empty, none⟩ (.requestError .notFound)
      let r404 := authErrorToHttpResponse (TokErr := String) sessionApi bearerCfg.toErrorConfig
        true ⟨.get, ["nope"], [], [], .empty, none⟩ (.requestError .notFound)
      expect (match decodeBearerResponse bearerCfg SealedToken.textCodec r401 with
        | .error (.requestError .unauthorized) => true | _ => false)
      expect (match decodeBearerResponse bearerCfg SealedToken.textCodec r403 with
        | .error (.requestError .forbidden) => true | _ => false)
      expect (match decodeBearerResponse bearerCfg SealedToken.textCodec r404 with
        | .error (.requestError .notFound) => true | _ => false)
      let r500 := tagAuthError bearerCfg.toErrorConfig .policyError
        (HttpError.internalServerError "policy boom")
      shouldBe (AuthErrorTag.ofHeaderValue? "policy_error") (some .policyError)
      shouldBe r500.status.toCode 500
      shouldBe (lookupHeader r500.headers bearerCfg.authErrorHeader) (some "policy_error")
      expect (match decodeAuthErrorHeader bearerCfg.authErrorHeader r500 with
        | some (.badToken "policy boom") => true | _ => false)
      expect (publicApi.disjointWith sessionApi && !sessionApi.disjointWith sessionApi)

abbrev ownedCheckEp : Endpoint String :=
  "owned" :> (Get String).refine fun uid s ↦ s = uid

-- 11. Proof instantiations: charge bounds, `mountMiddleware_disjoint`, round-trips.
example :
    (bearerServerMiddleware (TokErr := SealError DecodeError) sessionApi bearerCfg
      SealedToken.textCodec).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  bearerServerMiddleware_withinCharge sessionApi bearerCfg SealedToken.textCodec

example :
    (bearerClientMiddleware bearerCfg SealedToken.textCodec).WithinCharge
      (fun _ ↦ 1) (fun _ ↦ 1) :=
  bearerClientMiddleware_withinCharge bearerCfg SealedToken.textCodec

example :
    (mountMiddleware publicApi sessionApi bearerCfg.toErrorConfig).WithinCharge
      (fun _ ↦ 1) (fun _ ↦ 1) :=
  mountMiddleware_withinCharge publicApi sessionApi bearerCfg.toErrorConfig

example (s : SessionState) (req : HttpRequest HttpBody) (r : sessionApi.toOpenProtocol.Req s)
    (hmatch : sessionApi.matchRequestAt s req = .ok r) :
    mountMiddleware publicApi sessionApi bearerCfg.toErrorConfig req =
      FreeM.lift (P := HttpWire HttpBody + HttpWire HttpBody) (.inr req) :=
  mountMiddleware_disjoint publicApi sessionApi (by decide) s req r hmatch bearerCfg.toErrorConfig

example (tok' : SealedToken)
    (srv : Handler Id (AuthWire SealedToken (HttpRequest HttpBody) (HttpResponse HttpBody)
      (SealError DecodeError) RouteError))
    (hNewTokSize : bearerCfg.maxTokenBytes?.any
      ((SealedToken.textCodec.toText tok').utf8ByteSize > ·) = false)
    (hok : srv ⟨none, loginInnerEp.encodeRequest "alice"⟩ =
      pure (.ok ⟨loginInnerEp.encodeResponse (s := PUnit.unit) (p := "alice") "welcome:alice",
        some tok'⟩)) :
    loginInnerEp.callHandle PureSessionClientError.auth PureSessionClientError.decode
        ((bearerClientMiddleware bearerCfg SealedToken.textCodec).wrap
          ((bearerServerMiddleware sessionApi bearerCfg SealedToken.textCodec).wrap srv))
        (SessionHandle.init PUnit.unit) "alice" =
      pure (.ok ⟨"welcome:alice", ⟨some tok'⟩⟩) :=
  loginInnerEp.callHandle_bearerServer_ok
    PureSessionClientError.auth PureSessionClientError.decode
    sessionApi bearerCfg SealedToken.textCodec (by decide) srv
    (SessionHandle.init PUnit.unit) (some tok') "alice" "welcome:alice" []
    rfl (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ by cases h; exact hNewTokSize)
    rfl rfl (fun _ ↦ rfl) hok

private def maxTokenBytesSpec : Spec :=
  describe "BearerConfig.maxTokenBytes?" do
    it "enforces exact boundary, rejects oversize, and allows none on req and resp" do
      let tok : SealedToken := testSealer.mint ⟨.anon, 1, none⟩ ()
      let txt := SealedToken.textCodec.toText tok
      let sz := txt.utf8ByteSize
      let req : HttpRequest HttpBody :=
        ⟨.get, [], [], [(bearerCfg.authHeader, s!"Bearer {txt}")], .empty, none⟩
      let resp : HttpResponse HttpBody :=
        ⟨.ok, [(bearerCfg.newTokenHeader, txt)], .empty⟩
      let cfgOver : BearerConfig := { bearerCfg with maxTokenBytes? := some (sz - 1) }
      let cfgExact : BearerConfig := { bearerCfg with maxTokenBytes? := some sz }
      let cfgNone : BearerConfig := { bearerCfg with maxTokenBytes? := none }
      expect (parseBearerRequest cfgOver SealedToken.textCodec req matches .error _)
      expect (parseBearerRequest cfgExact SealedToken.textCodec req matches .ok ⟨some _, _⟩)
      expect (parseBearerRequest cfgNone SealedToken.textCodec req matches .ok ⟨some _, _⟩)
      expect (decodeBearerResponse cfgOver SealedToken.textCodec resp matches
        .error (.badToken _))
      expect (decodeBearerResponse cfgExact SealedToken.textCodec resp matches
        .ok ⟨_, some _⟩)
      expect (decodeBearerResponse cfgNone SealedToken.textCodec resp matches
        .ok ⟨_, some _⟩)
      let hugeKid := String.ofList (List.replicate 300 'k')
      let hugeReq : HttpRequest HttpBody :=
        ⟨.get, [], [], [(bearerCfg.authHeader, s!"Bearer {hugeKid}.AA.AA")], .empty, none⟩
      expect (parseBearerRequest cfgNone KeyedToken.textCodec hugeReq matches .error _)

private def recoverySpec : Spec :=
  describe "Token recovery and refinement" do
    it "retains rotated token on decode failure and enforces Endpoint.refine" do
      let fakeTok : SealedToken := testSealer.mint ⟨.anon, 99, none⟩ ()
      let badWire : Handler Id (HttpWire HttpBody) :=
        ⟨fun _ ↦ ⟨.ok, [(bearerCfg.newTokenHeader, SealedToken.textCodec.toText fakeTok)],
          .json (.num 123)⟩⟩
      let sessCli := (bearerClientMiddleware bearerCfg SealedToken.textCodec).wrap badWire
      let h0 : SessionHandle SealedToken PUnit.unit := .init PUnit.unit
      expect (match loginInnerEp.callHandle
          PureSessionClientError.auth PureSessionClientError.decode sessCli h0 "alice" with
        | .error (.decode _ _, some tok) => tok == fakeTok | _ => false)
      let okWire : Handler Id (HttpWire HttpBody) :=
        ⟨fun _ ↦ ⟨.ok, [], .json (.str "alice")⟩⟩
      let svc := ServiceClient.ofPureWire (Tok := SealedToken) pubTestRoutes ownedCheckEp
        bearerCfg okWire
      let rA := svc.session fakeTok "alice"
      let rB := svc.session fakeTok "bob"
      expect ((match rA with | .ok ⟨"alice", _⟩ => true | _ => false) &&
        (match rB with | .error (.decode _ _) => true | _ => false))

private def errorPropagationSpec : Spec :=
  describe "Missing token, ExceptT propagation, and replay" do
    it "rejects missing successor token, propagates ExceptT errors, and blocks replay" do
      let noTokWire : Handler Id (HttpWire HttpBody) :=
        ⟨fun _ ↦ ⟨.ok, [], .json (.str "welcome:alice")⟩⟩
      let sessCli := (bearerClientMiddleware bearerCfg SealedToken.textCodec).wrap noTokWire
      let h0 : SessionHandle SealedToken PUnit.unit := .init PUnit.unit
      expect (match loginInnerEp.callSession
          PureSessionClientError.auth PureSessionClientError.decode
          sessCli h0.token PUnit.unit "alice" with
        | (.error (.auth (.badToken _)), none) => true | _ => false)
      let outerFailWire : Handler (ExceptT PureSessionClientError Id) (HttpWire HttpBody) :=
        ⟨fun _ ↦ throw (.decode .serviceUnavailable (.invalidValue "transport down"))⟩
      let innerFailWire : Handler (ExceptT PureSessionClientError Id) (HttpWire HttpBody) :=
        ⟨fun _ ↦ pure ⟨.forbidden, [(bearerCfg.authErrorHeader, "forbidden")], .empty⟩⟩
      let svcOut := ServiceClient.ofBearer (Tok := SealedToken) pubTestRoutes authTestRoutes
        bearerCfg PureSessionClientError.auth PureSessionClientError.decode outerFailWire
      let svcIn := ServiceClient.ofBearer (Tok := SealedToken) pubTestRoutes authTestRoutes
        bearerCfg PureSessionClientError.auth PureSessionClientError.decode innerFailWire
      expect (match svcOut.session.login none "alice" with
        | .error (.decode .serviceUnavailable (.invalidValue "transport down")) => true
        | _ => false)
      expect (match svcIn.session.login none "alice" with
        | .error (.auth (.requestError .forbidden)) => true | _ => false)
      let svc := ServiceClient.ofPureWire (Tok := SealedToken) pubTestRoutes authTestRoutes
        bearerCfg mountedTestServer
      let (loginRes, st1) := (svc.session.login none "alice").run {}
      match loginRes with
      | .ok (_, tokActive) =>
        let (badState, st2) := (svc.session.login tokActive "bob").run st1
        let (outRes, st3) := (svc.session.logout tokActive).run st2
        let (replayed, _) := (svc.session.logout tokActive).run st3
        expect ((badState matches .error (.auth (.requestError .forbidden))) &&
          (outRes matches .ok ((), _)) &&
          (replayed matches .error (.auth .replayed)))
      | .error _ => fail "expected initial login to succeed"

/-- Inline dual service verifying flat `Server` and `ServiceClient` projections end-to-end. -/
service FlatInlineService (SessionState, .anon) where
  public where
    ping : GET "ping" => PlainText
  session where
    enter : POST "enter" [Query "u" String] => String
      | when .anon
      | consume fun _ r ↦ .active r
    whoami : GET "me" => String
      | when .active u => u

private def flatInlineSpec : Spec :=
  describe "Flat inline dual service" do
    it "serves and calls flat public and session routes via testClient" do
      let srv : FlatInlineService.Server IO :=
        { ping := pure "pong", enter := fun u ↦ pure u, whoami := fun u ↦ pure u }
      let store ← Std.Mutex.new ({} : RefNullifierState)
      let infra := AuthInfra.concurrentRef store (pure 10) testSealer (fun _ ↦ ())
      let svc := FlatInlineService.toSpec
      let auth : SessionAuth svc :=
        { errorCfg := bearerCfg.toErrorConfig
          buildSession s := pure <| ((bearerServerMiddleware svc.sessionApi bearerCfg
            SealedToken.textCodec).andThen
            (compile (TokenPolicy.ofTtl (fun _ ↦ some 60)) svc.toProtocolCodec)).wrap
            (infra.withServer s) }
      let app := PolyFunServer.Http.HttpApp.ofService FlatInlineService srv auth
      let client : FlatInlineService.Client SealedToken ←
        FlatInlineService.testClient app bearerCfg
      let pRes ← client.ping
      let eRes ← client.enter none "alice"
      match pRes, eRes with
      | .ok p, .ok (u, tok) =>
        match ← client.whoami tok with
        | .ok me => expect (p.text == "pong" && u == "alice" && me == "alice")
        | .error e => fail s!"whoami failed: {reprStr e}"
      | .error e, _ => fail s!"ping failed: {reprStr e}"
      | _, .error e => fail s!"enter failed: {reprStr e}"

/-- Custom 3-state error for testing `.consume` rotation recovery on domain `Except.error`. -/
private inductive CustomErr : Type
  | rejected
  deriving DecidableEq, Repr, Wire
private instance : ErrorStatus CustomErr where toStatus | .rejected => .unprocessableEntity

/-- Custom 3-state user-defined inductive verifying zero prescriptive session shape. -/
private inductive CustomPhase : Type
  | start | ready (user : String) | finished (user : String)
  deriving DecidableEq, Repr, Wire

service CustomThreeStateService (CustomPhase, .start) where
  public where
    ping : GET "ping" => PlainText
  session where
    begin : POST "begin" [Query "u" String] => String
      | when .start | consume fun _ u ↦ .ready u
    check : POST "check" [Query "ok" Bool] => Except CustomErr String
      | when .ready u => u
      | consume fun u r ↦ match r with | .ok _ => .ready u | .error _ => .ready u
    mintChild : POST "child" => String
      | when .ready u => u | spawn fun _ _ ↦ .finished "child"
    status : GET "status" => String
      | when .ready u => u
    finish : POST "finish" => String
      | when .ready u => u | consume fun u _ ↦ .finished u

private def verifyAtomicTokenJar : IO (Option String) := do
  let tag := PolyFunServer.Schema.base64UrlEncode (← IO.getRandomBytes 8)
  let path : System.FilePath := s!"/tmp/polyfun-auth-tok-{tag}"
  let jar : TokenJar IO KeyedToken := TokenJar.atomicFile path
  try
    if (← jar.load).isSome then return some "expected none for missing token file"
    jar.clear -- idempotent on missing file
    let t : KeyedToken := ⟨"k1", "hi".toUTF8, "sig".toUTF8⟩
    jar.save t
    let loaded ← jar.load
    if loaded != some t then return some "atomicFile round-trip mismatch"
    IO.FS.writeFile path "   \n"
    let emptyThrew ← try let _ ← jar.load; pure false catch _ => pure true
    if !emptyThrew then return some "expected empty file to throw"
    IO.FS.writeFile path "not-a-valid-token!!!"
    let corruptThrew ← try let _ ← jar.load; pure false catch _ => pure true
    if !corruptThrew then return some "expected corrupt file to throw"
    jar.clear
    if (← jar.load).isSome then return some "expected none after clear"
    pure none
  finally
    try jar.clear catch _ => pure ()

private def storedSessionSpec : Spec :=
  describe "Custom 3-state inductive with SessionAuth.hmac and TokenJar" do
    it "persists rotated .consume tokens on domain/decode errors and leaves .spawn parent" do
      let pruned ← IO.mkRef (0 : Nat)
      let baseNs ← NullifierStore.mkConcurrentRef (Time := Nat)
      let ns : NullifierStore IO Nat Nat :=
        { baseNs with pruneExpired := fun _ ↦ do pruned.modify (· + 1); pure 0 }
      let kr := KeyRing.single "k1" "custom-three-state-test-key-32b!".toUTF8
      let srv : CustomThreeStateService.Server IO :=
        { ping := pure "pong", begin := fun u ↦ pure u
          check := fun u ok ↦ pure (if ok then .ok u else .error .rejected)
          mintChild := fun u ↦ pure s!"child:{u}", status := fun u ↦ pure s!"ok:{u}"
          finish := fun u ↦ pure s!"done:{u}" }
      let app := PolyFunServer.Http.HttpApp.ofService CustomThreeStateService srv
        (SessionAuth.hmac (TokenPolicy.constTtl 60) kr ns (clock := pure 10) (bearer := bearerCfg))
      let jar ← TokenJar.memory (Tok := KeyedToken)
      let client ← CustomThreeStateService.testStoredClient jar app bearerCfg
      shouldBe (← pruned.get) 1
      match ← client.begin "alice" with
      | .error e => fail s!"begin failed: {reprStr e}"
      | .ok u => shouldBe u "alice"
      -- Domain Except.error on .consume MUST save rotated token.
      match ← client.check false with
      | .ok (.error .rejected) => pure ()
      | other => fail s!"expected domain rejected, got {reprStr other}"
      let parentAfterErr ← jar.load
      match ← client.mintChild with
      | .ok (childMsg, _) =>
        shouldBe childMsg "child:alice"
        -- .spawn MUST NOT overwrite parent token in jar.
        expect ((← jar.load) == parentAfterErr)
      | .error e => fail s!"mintChild failed: {reprStr e}"
      -- Corrupt response body on .consume MUST still save rotated token before decoding fails.
      let rawApp ← app.build
      let corruptHandler : Handler IO (HttpWire HttpBody) := ⟨fun req ↦ do
        let resp ← rawApp req
        pure (if req.path == ["finish"] then { resp with body := .raw "text/plain" "bad".toUTF8 }
              else resp)⟩
      let corruptCli := CustomThreeStateService.storedClient jar
        (PolyFunServer.Http.HttpClient.ofHandler corruptHandler) bearerCfg
      let tokBeforeFinish ← jar.load
      match ← corruptCli.finish with
      | .error (.decode _ _) => expect ((← jar.load) != tokBeforeFinish)
      | other => fail s!"expected decode error on corrupted finish, got {reprStr other}"
      match ← verifyAtomicTokenJar with
      | none => pure ()
      | some msg => fail msg

/-- `LSpec` suite for `PolyFunServer.Auth.Http`. -/
def spec : Spec :=
  describe "Auth.Http" do
    authMiddlewareSpec
    sessionFlowSpec
    clientMountSpec
    sessionClientSpec
    maxTokenBytesSpec
    recoverySpec
    errorPropagationSpec
    flatInlineSpec
    storedSessionSpec

-- 13. Typecheck `mkConcurrentRefBackend` instantiation in `IO`.
def makeConcurrentServer : IO (Handler IO (HttpWire HttpBody)) := do
  let ioSrv : sessionProto.Server IO := (sessionHandlers.hoist (fun a ↦ pure a)).toServer
  let backend ← mkConcurrentRefBackend ioSrv (pure 10) testSealer (fun _ ↦ ())
  pure <| ((bearerServerMiddleware sessionApi bearerCfg SealedToken.textCodec).andThen
    (compile (TokenPolicy.ofTtl (fun _ ↦ some 60)) sessionCodec)).wrap backend

end PolyFunServer.AuthTest.Http
