import LSpec
import PolyFunServer.Auth.Http
import PolyFunServer.Api.Syntax

/-!
# Tests for `PolyFunServer.Auth.Http.Cookie`

Exercises end-to-end `SessionAuth.hmacKeyRingCookie` + `testCookieSessionClient` across
`.borrow`, `.consume` (including domain `Except.error` token rotation), and `.spawn`,
sibling browser cookie coexistence, duplicate/oversized/post-decode/empty/invalid cookie
rejections, non-reflecting error messages, `Set-Cookie` attribute formatting and sanitization,
`401` responses omitting `WWW-Authenticate`, and compile-time theorem instantiations.
-/

namespace PolyFunServer.AuthTest.Cookie

open LSpec PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth
open scoped PolyFunServer.Api.Notation PolyFunServer.Api.DSL

/-- Session state for cookie transport tests. -/
inductive CookieState where
  /-- Unauthenticated caller state. -/
  | anon
  /-- Authenticated caller state carrying username. -/
  | ready (user : String)
  /-- Completed session state. -/
  | done (user : String)
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Domain error verifying rotated cookie persistence on `.consume`. -/
inductive CheckErr where
  /-- Business-rule rejection. -/
  | rejected
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

instance : ErrorStatus CheckErr where
  toStatus | .rejected => .unprocessableEntity

service CookieTestService (CookieState, .anon) where
  public where
    ping : GET "ping" => String
  session where
    login : POST "login" [Body String] => String
      | when .anon
      | consume fun _ u ↦ .ready u
    check : POST "check" [Query "ok" Bool] => Except CheckErr String
      | when .ready u => u
      | consume fun u r ↦ match r with | .ok _ => .ready u | .error _ => .ready u
    spawnChild : POST "child" => String
      | when .ready u => u
      | spawn fun _ _ ↦ .done "child"
    whoami : GET "whoami" => String
      | when .ready u => u

private def cookieCfg : CookieConfig :=
  { cookieName := "sid"
    attrs := { path := some "/", httpOnly := true, secure := true, sameSite := some .lax }
    authErrorHeader := "x-auth-error"
    maxTokenBytes? := some 512 }

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length ≥ 2

-- Compile-time theorem instantiations covering `KeyedToken` (`BoundedLawful`).
example :
    (cookieServerMiddleware (TokErr := Unit) CookieTestService.sessionApi cookieCfg
      (TokenTextCodec.keyedToken 64 512)).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  cookieServerMiddleware_withinCharge _ _ _

example :
    (cookieClientMiddleware cookieCfg (TokenTextCodec.keyedToken 64 512)).WithinCharge
      (fun _ ↦ 1) (fun _ ↦ 1) :=
  cookieClientMiddleware_withinCharge _ _

example {m : Type → Type} [Monad m] [LawfulMonad m]
    (srv : Handler m (StatelessF KeyedToken (HttpRequest HttpBody) (HttpResponse HttpBody)
      Unit RouteError))
    (env : Envelope KeyedToken (HttpRequest HttpBody))
    (acc : Accepted KeyedToken (HttpResponse HttpBody))
    (hV : ∀ t, env.token = some t → t.toText.utf8ByteSize ≤ 512 ∧ t.kid.toUTF8.size ≤ 64)
    (hNV : ∀ t, acc.newToken = some t → t.toText.utf8ByteSize ≤ 512 ∧ t.kid.toUTF8.size ≤ 64)
    (hNoC : lookupHeader env.body.headers "cookie" = none)
    (hNoE : lookupHeader acc.body.headers cookieCfg.authErrorHeader = none)
    (hNoSC : lookupHeader acc.body.headers "set-cookie" = none)
    (hSz : ∀ t, env.token = some t →
      cookieCfg.maxTokenBytes?.any (t.toText.utf8ByteSize > ·) = false)
    (hNSz : ∀ t, acc.newToken = some t →
      cookieCfg.maxTokenBytes?.any (t.toText.utf8ByteSize > ·) = false)
    (hok : srv env = pure (.ok acc)) :
    ((cookieClientMiddleware cookieCfg (TokenTextCodec.keyedToken 64 512)).andThen
      (cookieServerMiddleware CookieTestService.sessionApi cookieCfg
        (TokenTextCodec.keyedToken 64 512))).apply srv env = pure (.ok acc) :=
  cookieClient_apply_cookieServer_ok CookieTestService.sessionApi cookieCfg
    (TokenTextCodec.keyedToken 64 512) (by decide)
    srv env acc hV hNV hNoC hNoE hNoSC hSz hNSz hok

private def flowSpec : Spec :=
  describe "SessionAuth.hmacKeyRingCookie end-to-end" do
    it "handles borrow, consume rotation on domain error, and spawn" do
      let ts ← TokenStore.mkConcurrentRef (Time := Nat)
      let kr := KeyRing.single "k1" "cookie-transport-test-key-32byte".toUTF8
      let srv : CookieTestService.Server IO :=
        { ping := pure "pong", login := fun u ↦ pure u
          check := fun u ok ↦ pure (if ok then .ok u else .error .rejected)
          spawnChild := fun u ↦ pure s!"child:{u}", whoami := fun u ↦ pure u }
      let app := PolyFunServer.Http.HttpApp.ofService CookieTestService srv
        (SessionAuth.hmacKeyRingCookie (AuthConfig.constTtl 60) kr ts (pure 10) cookieCfg)
      let store ← SessionStore.memory (Tok := KeyedToken)
      let client ← CookieTestService.testCookieSessionClient TokenTextCodec.keyedToken
        store app cookieCfg
      match ← client.login "alice" with
      | .ok u => shouldBe u "alice"
      | .error e => fail s!"login failed: {reprStr e}"
      match ← client.whoami with
      | .ok u => shouldBe u "alice"
      | .error e => fail s!"whoami failed: {reprStr e}"
      let tokBeforeCheck ← store.load
      match ← client.check false with
      | .ok (.error .rejected) => expect ((← store.load) != tokBeforeCheck)
      | other => fail s!"expected domain rejected, got {reprStr other}"
      let parentAfterCheck ← store.load
      match ← client.spawnChild with
      | .ok (msg, _) =>
        shouldBe msg "child:alice"
        expect ((← store.load) == parentAfterCheck)
      | .error e => fail s!"spawnChild failed: {reprStr e}"

private def siblingSpec : Spec :=
  describe "Sibling browser cookies" do
    it "strips session cookie while preserving sibling cookies verbatim when absent" do
      let rawTok := TokenTextCodec.keyedToken.toText ⟨"k1", "hi".toUTF8, "sig".toUTF8⟩
      let captured ← IO.mkRef ([] : List (String × String))
      let inner : Handler IO (StatelessF KeyedToken (HttpRequest HttpBody) (HttpResponse HttpBody)
          Unit RouteError) := ⟨fun env ↦ do
        captured.set env.body.headers
        pure (.ok ⟨⟨.ok, [], .raw "text/plain" "ok".toUTF8⟩, none⟩)⟩
      let mw := cookieServerMiddleware CookieTestService.sessionApi cookieCfg
        TokenTextCodec.keyedToken
      let req : HttpRequest HttpBody :=
        { method := .get, path := ["whoami"]
          headers := [("Cookie", s!"theme=dark; sid={percentEncode rawTok}; locale=en")]
          body := .empty }
      let resp ← (mw.apply inner) req
      shouldBe resp.status.toCode 200
      shouldBe (← captured.get) [("Cookie", "theme=dark; locale=en")]
      let untouched := extractSessionCookie [("Cookie", "a=1; ; b=2")] "sid"
      shouldBe untouched (.ok (none, [("Cookie", "a=1; ; b=2")]))
      let trailing := extractSessionCookie [("Cookie", s!"sid={percentEncode rawTok}; ")] "sid"
      shouldBe trailing (.ok (some rawTok, []))

private def securitySpec : Spec :=
  describe "Cookie transport security" do
    it "rejects duplicates, invalid names, bad error headers, and omits WWW-Authenticate" do
      expect (extractSessionCookie [("Cookie", "sid=a; sid=b")] "sid" matches
        .error "duplicate session cookie")
      expect (extractSessionCookie [("cookie", "sid=a"), ("Cookie", "sid=b")] "sid" matches
        .error "duplicate session cookie")
      expect (extractMatchingSetCookie
        [("Set-Cookie", "sid=a; Path=/"), ("set-cookie", "sid=b; Path=/")] "sid" matches
        .error "duplicate Set-Cookie header")
      for bad in ["bad=name", "bad;name", "bad name", "", "a\"b", "a:b", "a/b", "\x01"] do
        expect (!validCookieName bad)
      let badCfg : CookieConfig := { cookieName := "sid; Domain=evil.com" }
      let req : HttpRequest HttpBody := ⟨.get, ["whoami"], [], [], .empty, none⟩
      expect (parseCookieRequest badCfg TokenTextCodec.sealedToken req matches .error _)
      let tok : SealedToken := ⟨"hi".toUTF8, "sig".toUTF8⟩
      shouldBe (encodeCookieRequest badCfg TokenTextCodec.sealedToken ⟨some tok, req⟩).headers []
      let baseResp : HttpResponse HttpBody := ⟨.ok, [], .empty⟩
      shouldBe (attachCookieToken badCfg TokenTextCodec.sealedToken ⟨baseResp, some tok⟩).headers []
      let collideCfg : CookieConfig := { cookieName := "sid", authErrorHeader := "Set-Cookie" }
      expect (!collideCfg.isValid)
      let leakResp : HttpResponse HttpBody := ⟨.ok, [("Set-Cookie", "sid=SECRET; Path=/")], .empty⟩
      expect (decodeCookieResponse collideCfg TokenTextCodec.sealedToken leakResp matches
        .error (.badToken "invalid session cookie configuration"))
      expect (decodeAuthErrorHeader "x-auth-error"
        ⟨.unauthorized, [("x-auth-error", "SECRET")], .empty⟩ ==
        some (.badToken "unrecognized auth error tag"))
      let ts ← TokenStore.mkConcurrentRef (Time := Nat)
      let kr := KeyRing.single "k1" "cookie-transport-test-key-32byte".toUTF8
      let srv : CookieTestService.Server IO :=
        { ping := pure "pong", login := fun u ↦ pure u, check := fun u _ ↦ pure (.ok u)
          spawnChild := fun u ↦ pure u, whoami := fun u ↦ pure u }
      let app ← (PolyFunServer.Http.HttpApp.ofService CookieTestService srv
        (SessionAuth.hmacKeyRingCookie (AuthConfig.constTtl 60) kr ts (pure 10) cookieCfg)).build
      for hdrs in [[], [("cookie", "sid=a; sid=b")], [("cookie", "sid=")]] do
        let resp ← app ⟨.get, ["whoami"], [], hdrs, .empty, none⟩
        shouldBe resp.status.toCode 401
        shouldBe (lookupHeader resp.headers "www-authenticate") none

private def boundsAndFormatSpec : Spec :=
  describe "Cookie bounds, error redaction, and Set-Cookie formatting" do
    it "enforces pre- and post-decode caps, zero cap, and non-reflecting decode errors" do
      let overPre := String.ofList (List.replicate 301 'a')
      let overPost := String.ofList (List.replicate 101 'a')
      let exact := String.ofList (List.replicate 100 'a')
      expect (extractSessionCookie [("cookie", s!"sid={overPre}")] "sid" (some 100) matches
        .error _)
      expect (extractSessionCookie [("cookie", s!"sid={overPost}")] "sid" (some 100) matches
        .error _)
      shouldBe (extractSessionCookie [("cookie", s!"sid={exact}")] "sid" (some 100))
        (.ok (some exact, []))
      let encodedExact := String.join (List.replicate 34 "%20")
      let encodedOver := String.join (List.replicate 35 "%20")
      shouldBe (extractSessionCookie [("cookie", s!"sid={encodedExact}")] "sid" (some 34))
        (.ok (some (String.ofList (List.replicate 34 ' ')), []))
      expect (extractSessionCookie [("cookie", s!"sid={encodedOver}")] "sid" (some 34) matches
        .error _)
      shouldBe (decodeCookieValue (some 0) "") (.ok "")
      expect (decodeCookieValue (some 0) "a" matches .error _)
      for bad in ["%ZZSECRET", "%2", "%FFSECRET"] do
        match decodeCookieValue (some 100) bad with
        | .error msg => expect (!containsSubstr msg "SECRET")
        | .ok _ => fail s!"expected decode error for {bad}"
      let otherBig := extractMatchingSetCookie
        [("Set-Cookie", s!"prefs={overPre}; Path=/"), ("Set-Cookie", "sid=ok; Path=/")] "sid"
        (some 100)
      shouldBe otherBig (.ok (some "ok", [("Set-Cookie", s!"prefs={overPre}; Path=/")]))
    it "formats and sanitizes Set-Cookie attributes including non-ASCII and whitespace" do
      let sc : SetCookie :=
        { name := "sid", value := "tok=1;2",
          attrs := { path := some " /app; Evil=1\r\n\u00e9 ", domain := some "ex.com\x00",
                     maxAge := some 60, httpOnly := false, secure := false,
                     sameSite := some .strict } }
      let hdr := sc.encodeHeader
      expect (containsSubstr hdr "Path=/app Evil=1" &&
        !containsSubstr hdr "; Evil=1" && !containsSubstr hdr "\u00e9" &&
        !containsSubstr hdr "\r" && !containsSubstr hdr "\n" &&
        containsSubstr hdr "Domain=ex.com" && containsSubstr hdr "Max-Age=60" &&
        !containsSubstr hdr "HttpOnly" && !containsSubstr hdr "Secure" &&
        containsSubstr hdr "SameSite=Strict")
      shouldBe (SameSite.toAttrString .none) "None"

/-- `LSpec` suite for `PolyFunServer.Auth.Http.Cookie`. -/
def spec : Spec :=
  describe "Auth.Http.Cookie" do
    flowSpec
    siblingSpec
    securitySpec
    boundsAndFormatSpec

end PolyFunServer.AuthTest.Cookie
