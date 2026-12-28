import PolyFunServer.Api

/-!
# Tests for HTTP primitives (`PolyFunServer.Api`)

Exercises:
* `Cookie`, `WithSetCookie`, `SetCookie.encodeHeader`/`decodeHeader`,
  multi-cookie and multi-header lookup, percent-encoding of special characters.
* `CaptureAll` (0, 1, many segments, typed `Nat`), `pathPatternWF`, and `PathPattern.disjoint`.
* `Query` and `Header` (multi-value, case-insensitive).
* `Body UrlEncodedForm` (`UrlEncodedForm` empty, single, multi, `+`→space decoding, lookups, and
  kernel-verified `decodeFormUrlEncoded_encodeFormUrlEncoded`).
* `Body MultipartForm` (`MultipartForm` empty, single, multi-part binary + filenames + content-type,
  boundary collision avoidance, quoted boundary extraction, malformed errors).
* `parseAccept`, `negotiateMediaType`, and `JsonOrText`.
* End-to-end `api_lawful`, `WellFormedAt`, and `httpClient_apply_httpServer` round-trips.
-/

namespace PolyFunServer.ApiTest.Primitives

set_option linter.hashCommand false

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
open scoped PolyFunServer.Api.Notation

/-! ## Cookies (`Cookie`, `WithSetCookie`, `SetCookie`) -/

#guard
  let sc : SetCookie :=
    { name := "sid", value := "a=b; c d", attrs :=
      { path := some "/app", domain := some "example.com", maxAge := some 3600,
        httpOnly := true, secure := true, sameSite := some .strict } }
  let hdr := sc.encodeHeader
  match SetCookie.decodeHeader hdr with
  | .ok decoded => decoded == sc
  | .error _ => false

#guard
  let hdrs := [("Cookie", "a=1; sid=hello%20world"), ("cookie", "sid=second; b=2")]
  lookupCookie hdrs "sid" == some "hello%20world" &&
  lookupCookie hdrs "b" == some "2" &&
  lookupCookie hdrs "missing" == none

#guard validCookieName "sid" == true
#guard validCookieName "bad=name" == false
#guard validCookieName "bad;name" == false
#guard validCookieName "bad name" == false
#guard validCookieName "" == false

/-! ## Form URL-encoded (`UrlEncodedForm`) -/

#guard
  let f : UrlEncodedForm := ⟨[("user", "alice bob"), ("note", "a=b&c+d%25")]⟩
  decodeFormUrlEncoded (encodeFormUrlEncoded f) == .ok f

#guard
  decodeFormUrlEncoded "a=hello+world&a=2&empty".toUTF8 ==
    .ok ⟨[("a", "hello world"), ("a", "2"), ("empty", "")]⟩

#guard
  let f : UrlEncodedForm := ⟨[("n", "42"), ("tag", "x"), ("tag", "y")]⟩
  f.lookup "n" == some "42" &&
  f.lookupAll "tag" == ["x", "y"] &&
  (f.decodeField (α := Nat) "n" == .ok 42)

theorem form_roundtrip_witness (f : UrlEncodedForm) :
    decodeFormUrlEncoded (encodeFormUrlEncoded f) = .ok f :=
  decodeFormUrlEncoded_encodeFormUrlEncoded f

/-! ## Multipart (`MultipartForm`) -/

#guard
  let form : MultipartForm :=
    ⟨[ { name := "meta", body := "hello".toUTF8 }
     , { name := "file;1", filename := some "a b.bin",
         contentType := some "application/octet-stream",
         body := ByteArray.mk #[0, 1, 2, 0x5F, 0x5F, 0x5F, 255] }
     , { name := "tricky", body := "contains --pf-___ inside".toUTF8 } ]⟩
  let (ct, body) := encodeMultipart form
  match decodeMultipart ct body with
  | .ok decoded => decoded == form
  | .error _ => false

#guard
  let emptyForm : MultipartForm := ⟨[]⟩
  let (ct, body) := encodeMultipart emptyForm
  match decodeMultipart ct body with
  | .ok decoded => decoded == emptyForm
  | .error _ => false

#guard
  extractMultipartBoundary "multipart/form-data; boundary=\"my-bound-123\"" == some "my-bound-123"
#guard extractMultipartBoundary "application/json" == none
#guard (decodeMultipart "multipart/form-data; boundary=x" ByteArray.empty).toOption.isNone

/-! ## Content negotiation (`parseAccept`, `negotiateMediaType`, `JsonOrText`) -/

#guard
  negotiateMediaType none ["application/json", "text/plain"] == some "application/json"
#guard
  negotiateMediaType (some "text/plain;q=0.9, application/json;q=0.5")
    ["application/json", "text/plain"] == some "text/plain"
#guard
  negotiateMediaType (some "application/*;q=0.8, application/json;q=0.0")
    ["application/json", "application/xml"] == some "application/xml"
#guard
  negotiateMediaType (some "text/*;q=0.9, text/plain;q=0.9")
    ["text/html", "text/plain"] == some "text/plain"
#guard
  negotiateMediaType (some "image/png") ["application/json", "text/plain"] == none

/-! ## End-to-end API combining all new primitives -/

/-- Simple payload used with `JsonOrText`. -/
structure Ping where
  /-- Ping message. -/
  msg : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

abbrev filesEp : Endpoint :=
  "files" :> CaptureAll "path" String :> Get (List String)

abbrev typedIdsEp : Endpoint :=
  "ids" :> CaptureAll "nums" Nat :> Get (List Nat)

instance : ValidCookieName "session" := ⟨by decide⟩

abbrev multiQueryHdrEp : Endpoint :=
  "search" :> Query "tag" (List String) :> Header "x-flag" (List String) :>
    Get (WithSetCookie "session" String {} PlainText)

abbrev cookieEp : Endpoint :=
  "whoami" :> Cookie "sid" String :> Cookie "theme" (Option String) :> Get PlainText

abbrev formEp : Endpoint :=
  "submit" :> Body UrlEncodedForm :> Post PlainText

abbrev uploadEp : Endpoint :=
  "upload" :> Body MultipartForm :> Post PlainText

abbrev negotiateEp : Endpoint :=
  "ping" :> Header "accept" (Option String) :> Get (JsonOrText Ping)

abbrev primitivesApi : ApiSpec :=
  filesEp :<|> typedIdsEp :<|> multiQueryHdrEp :<|> cookieEp :<|> formEp :<|>
    negotiateEp

theorem primitivesApi_lawful : primitivesApi.Lawful := by api_lawful

theorem primitivesApi_wf : primitivesApi.WellFormedAt PUnit.unit = true := by decide

-- `pathPatternWF` rejects non-terminal `CaptureAll`.
example :
    RequestSpec.pathPatternWF (RequestSpec.pathPattern [CaptureAll "rest" String, .lit "end"]) =
      false := by decide

-- `partsWF` rejects combining `Cookie` with an explicit `cookie` header, slash in `.lit`,
-- invalid RFC 9110 header name, and duplicate capture names.
example :
    RequestSpec.partsWF [Cookie "sid" (Option String), Header "Cookie" (Option String)] = false :=
  by decide
example : RequestSpec.partsWF [.lit "a/b"] = false := by decide
example : RequestSpec.partsWF [Header "bad header" (Option String)] = false := by decide
example : RequestSpec.partsWF [Capture "id" Nat, Capture "id" String] = false := by decide

-- `PathPattern.disjoint` separates `static/*` from `api/v1`, but rejects `files/*` vs `files/:id`.
example :
    PathPattern.disjoint [.lit "static", .captureAll "p"] [.lit "api", .lit "v1"] = true := by
  decide
example :
    PathPattern.disjoint [.lit "files", .captureAll "p"] [.lit "files", .capture "id"] = false := by
  decide

def primitivesHandlers : primitivesApi.ServerT Id :=
  (fun segs ↦ segs) :<|>
  (fun ids ↦ ids) :<|>
  (fun tags flags ↦ ⟨"tok=1;2", ⟨String.intercalate "," (tags ++ flags)⟩⟩) :<|>
  (fun sid theme ↦ ⟨sid ++ ":" ++ theme.getD "light"⟩) :<|>
  (fun form ↦ ⟨form.lookup "name" |>.getD "anon"⟩) :<|>
  (fun accept? ↦
    match negotiateMediaType accept? ["application/json", "text/plain"] with
    | some "text/plain" => .text "pong"
    | _ => .json ⟨"pong"⟩)

def primitivesHttp : Handler Id (HttpWire HttpBody) :=
  (httpServer primitivesApi).apply primitivesHandlers.toPFunctorHandler

def primitivesClient : primitivesApi.ClientT Id ClientError :=
  primitivesApi.toClient ((httpClient primitivesApi).apply primitivesHttp)

-- Round-trip checks covering 0, 1, and many segments/values.
#guard match primitivesClient.left [] with | .ok xs => xs == [] | .error _ => false
#guard match primitivesClient.left ["a", "b", "c"] with
  | .ok xs => xs == ["a", "b", "c"] | .error _ => false
#guard match primitivesClient.right.left [10, 20] with
  | .ok xs => xs == [10, 20] | .error _ => false
#guard
  match primitivesClient.right.right.left ["t1", "t2"] ["f1"] with
  | .ok w => w.cookieVal == "tok=1;2" && w.body.text == "t1,t2,f1"
  | .error _ => false
#guard
  match primitivesClient.right.right.right.left "s=1;2" (some "dark") with
  | .ok p => p.text == "s=1;2:dark"
  | .error _ => false
#guard
  match primitivesClient.right.right.right.right.left ⟨[("name", "alice bob")]⟩ with
  | .ok p => p.text == "alice bob"
  | .error _ => false
#guard
  match primitivesClient.right.right.right.right.right (some "text/plain") with
  | .ok (.text "pong") => true
  | _ => false
#guard
  match primitivesClient.right.right.right.right.right none with
  | .ok (.json ⟨"pong"⟩) => true
  | _ => false

-- Multipart endpoint runtime test.
def uploadHttp : Handler Id (HttpWire HttpBody) :=
  (httpServer (.ep uploadEp)).apply
    (ApiSpec.ServerT.toPFunctorHandler (api := .ep uploadEp) fun form ↦
      (⟨(form.lookupPart "doc").map (fun p ↦ p.filename.getD "") |>.getD "missing"⟩ : PlainText))

#guard
  let form : MultipartForm :=
    ⟨[{ name := "doc", filename := some "notes.txt", body := "abc".toUTF8 }]⟩
  let (ct, body) := encodeMultipart form
  let resp := uploadHttp ⟨.post, ["upload"], [], [], .raw ct body, none⟩
  resp.status.toCode == 200 &&
    resp.body == .raw "text/plain; charset=utf-8" "notes.txt".toUTF8

-- End-to-end theorem instantiation on `primitivesApi`.
theorem primitives_roundtrip (req : primitivesApi.toPFunctor.A) :
    ((httpClient primitivesApi).andThen (httpServer primitivesApi)).apply
      primitivesHandlers.toPFunctorHandler req =
      Except.ok <$> primitivesHandlers.toPFunctorHandler req :=
  httpClient_apply_httpServer primitivesApi primitivesApi_lawful primitivesApi_wf _ req

/-! ## Content-negotiation and media-range edge-case tests -/

-- Strict RFC 9110 `qvalue` and media-range parsing.
#guard parseQuality? "1" == some 1000
#guard parseQuality? "1.000" == some 1000
#guard parseQuality? "0.00" == some 0
#guard parseQuality? "0.75" == some 750
#guard parseQuality? "1.5" == none
#guard parseQuality? "1." == none
#guard parseQuality? "0." == none
#guard parseQuality? "0.1234" == none
#guard parseMediaRange? "application/json;q=1.5" == none
#guard parseMediaRange? "*/json" == none
#guard parseMediaRange? "application /json" == none

-- Strict RFC 9110 `tchar` cookie names and safe `Set-Cookie` attribute encoding.
#guard validCookieName "a\"b" == false
#guard validCookieName "a:b" == false
#guard validCookieName "a/b" == false
#guard validCookieName "\x01" == false
#guard validCookieName "my_sid-1.0!" == true
#guard
  let bad : SetCookie := { name := "sid", value := "v", attrs := { path := some "/; Evil=1" } }
  bad.encodeHeader?.toOption.isNone
#guard
  let bad : SetCookie := { name := "sid", value := "v", attrs := { domain := some "a\r\nb" } }
  bad.encodeHeader?.toOption.isNone

-- `WithSetCookie` decodes reordered `Set-Cookie` headers.
#guard
  let sc : SetCookie := { name := "session", value := "abc%3D1" }
  let resp : HttpResponse HttpBody :=
    { status := .ok
      headers := [("set-cookie", "other=1; Path=/"), ("Set-Cookie", sc.encodeHeader)]
      body := .raw "text/plain; charset=utf-8" "ok".toUTF8 }
  match HttpResponseCodec.decodeResp (status := .ok)
      (resp := WithSetCookie "session" String {} PlainText) resp with
  | .ok w => w.cookieVal == "abc%3D1" && w.body.text == "ok"
  | .error _ => false

-- Quote-aware multipart boundary and `Content-Disposition` parameter parsing.
#guard
  extractMultipartBoundary "multipart/form-data; x=\"a; boundary=fake\"; boundary=real" ==
    some "real"
#guard
  let raw :=
    ("Content-Disposition: form-data; name=\"f\"; filename=\"a;b.txt\"\r\n\r\nhello").toUTF8
  match parseMultipartSection raw with
  | .ok p => p.name == "f" && p.filename == some "a;b.txt" && p.body == "hello".toUTF8
  | .error _ => false

-- `encodeMultipart` strips CRLF/NUL from per-part `Content-Type` headers.
#guard
  let form : MultipartForm :=
    ⟨[{ name := "x", contentType := some "text/plain\r\nX-Injected: yes\x00",
        body := "hi".toUTF8 }]⟩
  let (ct, body) := encodeMultipart form
  match decodeMultipart ct body with
  | .ok decoded =>
    match decoded.parts with
    | [p] => p.contentType == some "text/plainX-Injected: yes"
    | _ => false
  | .error _ => false

-- `decodeMultipart` rejects missing closing boundary and ignores epilogue after `--<b-->`.
#guard
  let unclosed := "--b\r\nContent-Disposition: form-data; name=\"a\"\r\n\r\n1\r\n--b\r\n".toUTF8
  (decodeMultipart "multipart/form-data; boundary=b" unclosed).toOption.isNone
#guard
  let withEpilogue :=
    ("--b\r\nContent-Disposition: form-data; name=\"a\"\r\n\r\n1\r\n" ++
     "--b--\r\nignored epilogue").toUTF8
  match decodeMultipart "multipart/form-data; boundary=b" withEpilogue with
  | .ok ⟨[p]⟩ => p.name == "a" && p.body == "1".toUTF8
  | _ => false

-- `pickMultipartBoundary` stays ≤ 70 chars even with a long run of underscores.
#guard
  let longUnderscores := String.ofList (List.replicate 100 '_')
  let form : MultipartForm := ⟨[{ name := "blob", body := longUnderscores.toUTF8 }]⟩
  (pickMultipartBoundary form).length ≤ 70

-- Multipart filenames with `%` and escaped quotes/backslashes round-trip literally.
#guard
  let form : MultipartForm :=
    ⟨[ { name := "file1", filename := some "50%_off.pdf", body := "pdf".toUTF8 }
     , { name := "file2", filename := some "a\"b\\c.txt", body := "txt".toUTF8 } ]⟩
  let (ct, body) := encodeMultipart form
  match decodeMultipart ct body with
  | .ok decoded => decoded == form
  | .error _ => false

-- `parseCookiePair?` rejects names containing internal whitespace or non-`tchar` bytes.
#guard (parseCookiePair? "bad name=1").isNone
#guard (parseCookiePair? "good-name=1") == some ("good-name", "1")
example : LawfulHasAtom CookieName := inferInstance
example : LawfulHasSchema CookieName := inferInstance

-- `unquoteHttpString?` and `extractMultipartBoundary` reject unterminated/unescaped quotes.
#guard (unquoteHttpString? "\"a\\\"").isNone
#guard (unquoteHttpString? "\"\\\"").isNone
#guard unquoteHttpString? "\"\\\"\"" == some "\""
#guard (unquoteHttpString? "\"a\"b\"").isNone
#guard unquoteHttpString? "\"a\\\"b\"" == some "a\"b"
#guard unquoteHttpString? "plain" == some "plain"
#guard (extractMultipartBoundary "multipart/form-data; boundary=\"a\\\"").isNone

end PolyFunServer.ApiTest.Primitives
