import PolyFunServer.Auth.Http

/-!
# Tests for `PolyFunServer.Auth.Http`

Exercises `ApiSpec.toProtocolCodec` (with `ProtocolCodec.Lawful`), `BearerConfig`,
`bearerServerMiddleware`, `bearerClientMiddleware`, `bearerClient_apply_bearerServer_apply`,
`mountPublicAndSession` (including shared paths with merged `405 Allow`), case-insensitive
scheme matching, duplicate/malformed `Authorization` rejection, `WWW-Authenticate` headers,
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
  deriving DecidableEq, Repr

instance : HasSchema SessionState :=
  HasSchema.ofPrism (α := String)
    (fun | .anon => "" | .active u => "u:" ++ u)
    (fun s ↦
      if s == "" then .ok .anon
      else if s.startsWith "u:" then .ok (.active ((s.drop 2).toString))
      else .error (.parseError "SessionState" s))

/-- Domain error returned by an authenticated endpoint (to ensure 404 domain errors
round-trip as `Accepted` rather than `AuthError`). -/
inductive ItemErr where
  /-- Requested item does not exist. -/
  | missing
  deriving DecidableEq, Repr

instance : HasSchema ItemErr :=
  HasSchema.ofPrism (α := String)
    (fun (e : ItemErr) ↦ match e with | .missing => "missing")
    (fun | "missing" => .ok ItemErr.missing | s => .error (.parseError "ItemErr" s))

instance : LawfulHasSchema ItemErr :=
  LawfulHasSchema.ofPrism (α := String)
    (fun (e : ItemErr) ↦ match e with | .missing => "missing")
    (fun | "missing" => .ok ItemErr.missing | s => .error (.parseError "ItemErr" s))
    (fun e ↦ by cases e; rfl)

instance : HttpErrorCodec ItemErr where
  toStatus | .missing => .notFound

instance : LawfulHttpErrorCodec ItemErr where
  status_nonSuccess | .missing => rfl

/-- `POST /login` in `anon` transitions (`.consume`) into `active user`. -/
abbrev loginEp : Endpoint SessionState SessionState :=
  Transition .post [RoutePart.lit "login", ReqBody String] .ok String .consume
    (fun _ user _ ↦ .active user)
    (StateGuard.when (· == .anon))

/-- `GET /items/:id` in `active uid` borrows the session token with `Except ItemErr String`. -/
abbrev getItemEp : Endpoint SessionState SessionState :=
  (("items" :> Capture "id" Nat :> Get (Except ItemErr String) (StateGuard.id String))
    |>.focus (fun | .active u => some u | _ => none) (fun s _ ↦ s))

/-- `POST /items` in `active uid` shares the `/items` path with a public `GET /items`. -/
abbrev createItemEp : Endpoint SessionState SessionState :=
  (("items" :> ReqBody String :> PostCreated String (StateGuard.id String))
    |>.focus (fun | .active u => some u | _ => none) (fun s _ ↦ s))

/-- `POST /logout` in `active uid` consumes the token and returns to `anon`. -/
abbrev logoutEp : Endpoint SessionState SessionState :=
  Transition .post [RoutePart.lit "logout"] .noContent Unit .consume
    (fun _ _ _ ↦ .anon)
    (StateGuard.ofPrism (fun | .active u => some u | _ => none))

/-- Combined session `ApiSpec`. -/
abbrev sessionApi : ApiSpec SessionState SessionState :=
  loginEp :<|> getItemEp :<|> createItemEp :<|> logoutEp

/-- Public API with `/health` and `GET /items` sharing `/items` with `sessionApi`. -/
abbrev publicApi : ApiSpec PUnit PUnit :=
  ("health" :> Get (S := PUnit) PlainText) :<|> ("items" :> Get (S := PUnit) String)

theorem sessionApi_borrowStays : sessionApi.BorrowStays := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ hu; cases hu
  · intro _ _ _ _ _ _; rfl
  · intro _ _ _ _ _ _; rfl
  · intro _ _ _ _ _ hu; cases hu

theorem sessionApi_lawful : sessionApi.Lawful := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Endpoint.Lawful.ofTransition .post [RoutePart.lit "login", ReqBody String]
      .ok String .consume _ _ ⟨trivial, ⟨inferInstance, trivial⟩⟩
  · exact Endpoint.Lawful.focus _ _
      (Endpoint.Lawful.prependLit "items"
        (Endpoint.Lawful.prependPart (inferInstance : RoutePart.Lawful (Capture "id" Nat))
          (Endpoint.Lawful.ofVerb .get .ok (Except ItemErr String)
            (guard := StateGuard.id String))))
  · exact Endpoint.Lawful.focus _ _
      (Endpoint.Lawful.prependLit "items"
        (Endpoint.Lawful.prependPart (inferInstance : RoutePart.Lawful (ReqBody String))
          (Endpoint.Lawful.ofVerb .post .created String (guard := StateGuard.id String))))
  · exact Endpoint.Lawful.ofTransition .post [RoutePart.lit "logout"]
      .noContent Unit .consume _ _ ⟨trivial, trivial⟩

theorem sessionApi_wf : ∀ s : SessionState, sessionApi.WellFormedAt s = true
  | .anon => by rfl
  | .active _ => by rfl

/-- Compiled `Protocol` and lawful `ProtocolCodec`. -/
abbrev sessionProto : Protocol SessionState :=
  sessionApi.toProtocol .anon sessionApi_borrowStays

abbrev sessionCodec : ProtocolCodec sessionProto (HttpRequest HttpBody) (HttpResponse HttpBody)
    RouteError :=
  sessionApi.toProtocolCodec .anon sessionApi_borrowStays

instance : sessionCodec.Lawful :=
  sessionApi.toProtocolCodec_lawful .anon sessionApi_borrowStays sessionApi_lawful sessionApi_wf

/-- Pure in-memory session server for tests. -/
def sessionHandlers : sessionApi.ServerT Id :=
  ⟨fun user ↦ pure s!"welcome:{user}",
   ⟨fun uid id ↦ pure (if id == 1 then .ok s!"{uid}:item1" else .error .missing),
    ⟨fun uid name ↦ pure s!"created:{uid}:{name}",
     fun _uid ↦ (pure () : Id Unit)⟩⟩⟩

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
    (hNoTok : acc.newToken = none → lookupHeader acc.body.headers bearerCfg.newTokenHeader = none)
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

end PolyFunServer.AuthTest.Http
