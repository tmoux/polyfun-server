import LSpec
import PolyFunServer.Api

/-!
# Tests for HTTP primitives (`PolyFunServer.Api`)

Exercises:
* `CaptureAll` (0, 1, many segments, typed `Nat`), `pathPatternWF`, and `PathPattern.disjoint`.
* `Query` and `Header` (multi-value, case-insensitive) and `WithHeader`.
* `Body UrlEncodedForm` (`UrlEncodedForm` empty, single, multi, `+`→space decoding, lookups, and
  kernel-verified `decodeFormUrlEncoded_encodeFormUrlEncoded`).
* `Body MultipartForm` (`MultipartForm` empty, single, multi-part binary + filenames + content-type,
  boundary collision avoidance, quoted boundary extraction, malformed errors).
* `parseAccept`, `negotiateMediaType`, and `JsonOrText`.
* End-to-end `api_lawful`, `wellFormedAt`, and `clientCodecMiddleware_wrap_routerMiddleware`
  round-trips.
-/

namespace PolyFunServer.ApiTest.Primitives

open LSpec PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
open scoped PolyFunServer.Api.Notation

theorem form_roundtrip_witness (f : UrlEncodedForm) :
    decodeFormUrlEncoded (encodeFormUrlEncoded f) = .ok f :=
  decodeFormUrlEncoded_encodeFormUrlEncoded f

/-! ## End-to-end API combining all HTTP primitives -/

/-- Simple payload used with `JsonOrText`. -/
structure Ping where
  /-- Ping message. -/
  msg : String
  deriving DecidableEq, Repr, Wire

abbrev filesEp : Endpoint :=
  "files" :> CaptureAll "path" String :> Get (List String)

abbrev typedIdsEp : Endpoint :=
  "ids" :> CaptureAll "nums" Nat :> Get (List Nat)

abbrev multiQueryHdrEp : Endpoint :=
  "search" :> Query "tag" (List String) :> Header "x-flag" (List String) :>
    Get (WithHeader "x-session" String PlainText)

abbrev formEp : Endpoint :=
  "submit" :> Body UrlEncodedForm :> Post PlainText

abbrev uploadEp : Endpoint :=
  "upload" :> Body MultipartForm :> Post PlainText

abbrev negotiateEp : Endpoint :=
  "ping" :> Header "accept" (Option String) :> Get (JsonOrText Ping)

abbrev primitivesApi : ApiSpec :=
  filesEp :<|> typedIdsEp :<|> multiQueryHdrEp :<|> formEp :<|> negotiateEp

theorem primitivesApi_lawful : primitivesApi.Lawful := by api_lawful

theorem primitivesApi_wf : primitivesApi.wellFormedAt PUnit.unit = true := by decide

-- `pathPatternWF` rejects non-terminal `CaptureAll`.
example :
    RequestParts.pathPatternWF (RequestParts.pathPattern [CaptureAll "rest" String, .lit "end"]) =
      false := by decide

-- `partsWF` rejects slash in `.lit`, invalid RFC 9110 header name, and duplicate capture names.
example : RequestParts.partsWF [.lit "a/b"] = false := by decide
example : RequestParts.partsWF [Header "bad header" (Option String)] = false := by decide
example : RequestParts.partsWF [Capture "id" Nat, Capture "id" String] = false := by decide

-- `PathPattern.disjoint` separates `static/*` from `api/v1`, but rejects `files/*` vs `files/:id`.
example :
    PathPattern.disjoint [.lit "static", .captureAll "p"] [.lit "api", .lit "v1"] = true := by
  decide
example :
    PathPattern.disjoint [.lit "files", .captureAll "p"] [.lit "files", .capture "id"] = false := by
  decide

def primitivesHandlers : primitivesApi.Server Id :=
  (fun segs ↦ segs) :<|>
  (fun ids ↦ ids) :<|>
  (fun tags flags ↦ ⟨"tok=1;2", ⟨String.intercalate "," (tags ++ flags)⟩⟩) :<|>
  (fun form ↦ ⟨form.lookup "name" |>.getD "anon"⟩) :<|>
  (fun accept? ↦
    match negotiateMediaType accept? ["application/json", "text/plain"] with
    | some "text/plain" => .text "pong"
    | _ => .json ⟨"pong"⟩)

def primitivesHttp : Handler Id (HttpWire HttpBody) :=
  (routerMiddleware primitivesApi).wrap primitivesHandlers.toPFunctorHandler

def primitivesClient : primitivesApi.Client Id ResponseDecodeError :=
  primitivesApi.toClient ((clientCodecMiddleware primitivesApi).wrap primitivesHttp)

def uploadHttp : Handler Id (HttpWire HttpBody) :=
  (routerMiddleware (.ep uploadEp)).wrap
    (ApiSpec.Server.toPFunctorHandler (api := .ep uploadEp) fun form ↦
      (⟨(form.lookupPart "doc").map (fun p ↦ p.filename.getD "") |>.getD "missing"⟩ : PlainText))

-- End-to-end theorem instantiation on `primitivesApi`.
theorem primitives_roundtrip (req : primitivesApi.toPFunctor.A) :
    ((clientCodecMiddleware primitivesApi).andThen (routerMiddleware primitivesApi)).wrap
      primitivesHandlers.toPFunctorHandler req =
      Except.ok <$> primitivesHandlers.toPFunctorHandler req :=
  clientCodecMiddleware_wrap_routerMiddleware
    primitivesApi primitivesApi_lawful primitivesApi_wf _ req

private def formAndMultipartSpec : Spec :=
  describe "UrlEncodedForm and MultipartForm" do
    it "round-trips and decodes UrlEncodedForm fields" do
      let f : UrlEncodedForm := ⟨[("user", "alice bob"), ("note", "a=b&c+d%25")]⟩
      expect (decodeFormUrlEncoded (encodeFormUrlEncoded f) == .ok f)
      expect (decodeFormUrlEncoded "a=hello+world&a=2&empty".toUTF8 ==
        .ok ⟨[("a", "hello world"), ("a", "2"), ("empty", "")]⟩)
      let g : UrlEncodedForm := ⟨[("n", "42"), ("tag", "x"), ("tag", "y")]⟩
      shouldBe (g.lookup "n") (some "42")
      shouldBe (g.lookupAll "tag") ["x", "y"]
      expect (g.decodeField (α := Nat) "n" == .ok 42)
    it "round-trips multipart forms with binary data, tricky boundaries, and escapes" do
      let form : MultipartForm :=
        ⟨[ { name := "meta", body := "hello".toUTF8 }
         , { name := "file;1", filename := some "a b.bin",
             contentType := some "application/octet-stream",
             body := ByteArray.mk #[0, 1, 2, 0x5F, 0x5F, 0x5F, 255] }
         , { name := "tricky", body := "contains --pf-___ inside".toUTF8 } ]⟩
      let (ct, body) := encodeMultipart form
      expect ((decodeMultipart ct body).toOption == some form)
      let emptyForm : MultipartForm := ⟨[]⟩
      let (ect, ebody) := encodeMultipart emptyForm
      expect ((decodeMultipart ect ebody).toOption == some emptyForm)
      let escForm : MultipartForm :=
        ⟨[ { name := "file1", filename := some "50%_off.pdf", body := "pdf".toUTF8 }
         , { name := "file2", filename := some "a\"b\\c.txt", body := "txt".toUTF8 } ]⟩
      let (sct, sbody) := encodeMultipart escForm
      expect ((decodeMultipart sct sbody).toOption == some escForm)

private def multipartEdgeSpec : Spec :=
  describe "Multipart edge cases" do
    it "handles boundary extraction, CRLF stripping, epilogue, and quoted strings" do
      shouldBe (extractMultipartBoundary "multipart/form-data; boundary=\"my-bound-123\"")
        (some "my-bound-123")
      shouldBe (extractMultipartBoundary "application/json") none
      expect ((decodeMultipart "multipart/form-data; boundary=x" ByteArray.empty).toOption.isNone)
      shouldBe (extractMultipartBoundary
        "multipart/form-data; x=\"a; boundary=fake\"; boundary=real") (some "real")
      let raw :=
        "Content-Disposition: form-data; name=\"f\"; filename=\"a;b.txt\"\r\n\r\nhello".toUTF8
      expect (match parseMultipartSection raw with
        | .ok p => p.name == "f" && p.filename == some "a;b.txt" && p.body == "hello".toUTF8
        | .error _ => false)
      let injForm : MultipartForm :=
        ⟨[{ name := "x", contentType := some "text/plain\r\nX-Injected: yes\x00",
            body := "hi".toUTF8 }]⟩
      let (ict, ibody) := encodeMultipart injForm
      expect (match decodeMultipart ict ibody with
        | .ok ⟨[p]⟩ => p.contentType == some "text/plainX-Injected: yes"
        | _ => false)
      let unclosed := "--b\r\nContent-Disposition: form-data; name=\"a\"\r\n\r\n1\r\n--b\r\n".toUTF8
      expect ((decodeMultipart "multipart/form-data; boundary=b" unclosed).toOption.isNone)
      let withEp :=
        ("--b\r\nContent-Disposition: form-data; name=\"a\"\r\n\r\n1\r\n" ++
         "--b--\r\nignored epilogue").toUTF8
      expect (match decodeMultipart "multipart/form-data; boundary=b" withEp with
        | .ok ⟨[p]⟩ => p.name == "a" && p.body == "1".toUTF8
        | _ => false)
      let longU := String.ofList (List.replicate 100 '_')
      expect ((pickMultipartBoundary ⟨[{ name := "blob", body := longU.toUTF8 }]⟩).length ≤ 70)
      expect ((unquoteHttpString? "\"a\\\"").isNone && (unquoteHttpString? "\"\\\"").isNone)
      shouldBe (unquoteHttpString? "\"\\\"\"") (some "\"")
      expect ((unquoteHttpString? "\"a\"b\"").isNone)
      shouldBe (unquoteHttpString? "\"a\\\"b\"") (some "a\"b")
      shouldBe (unquoteHttpString? "plain") (some "plain")
      expect ((extractMultipartBoundary "multipart/form-data; boundary=\"a\\\"").isNone)

private def contentNegSpec : Spec :=
  describe "Content negotiation and qvalue parsing" do
    it "negotiates Accept headers across wildcards and priorities" do
      shouldBe (negotiateMediaType none ["application/json", "text/plain"])
        (some "application/json")
      shouldBe (negotiateMediaType (some "text/plain;q=0.9, application/json;q=0.5")
        ["application/json", "text/plain"]) (some "text/plain")
      shouldBe (negotiateMediaType (some "application/*;q=0.8, application/json;q=0.0")
        ["application/json", "application/xml"]) (some "application/xml")
      shouldBe (negotiateMediaType (some "text/*;q=0.9, text/plain;q=0.9")
        ["text/html", "text/plain"]) (some "text/plain")
      shouldBe (negotiateMediaType (some "image/png") ["application/json", "text/plain"]) none
    it "strictly parses RFC 9110 qvalues and media ranges" do
      shouldBe (parseQuality? "1") (some 1000)
      shouldBe (parseQuality? "1.000") (some 1000)
      shouldBe (parseQuality? "0.00") (some 0)
      shouldBe (parseQuality? "0.75") (some 750)
      for bad in ["1.5", "1.", "0.", "0.1234"] do
        shouldBe (parseQuality? bad) none
      for bad in ["application/json;q=1.5", "*/json", "application /json"] do
        shouldBe (parseMediaRange? bad) none

private def endToEndSpec : Spec :=
  describe "Primitives end-to-end client/server" do
    it "round-trips CaptureAll, headers, forms, negotiation, and multipart" do
      expect (match primitivesClient.left [] with | .ok xs => xs == [] | .error _ => false)
      expect (match primitivesClient.left ["a", "b", "c"] with
        | .ok xs => xs == ["a", "b", "c"] | .error _ => false)
      expect (match primitivesClient.right.left [10, 20] with
        | .ok xs => xs == [10, 20] | .error _ => false)
      expect (match primitivesClient.right.right.left ["t1", "t2"] ["f1"] with
        | .ok w => w.headerVal == "tok=1;2" && w.body.text == "t1,t2,f1" | .error _ => false)
      expect (match primitivesClient.right.right.right.left ⟨[("name", "alice bob")]⟩ with
        | .ok p => p.text == "alice bob" | .error _ => false)
      expect (match primitivesClient.right.right.right.right (some "text/plain") with
        | .ok (.text "pong") => true | _ => false)
      expect (match primitivesClient.right.right.right.right none with
        | .ok (.json ⟨"pong"⟩) => true | _ => false)
      let form : MultipartForm :=
        ⟨[{ name := "doc", filename := some "notes.txt", body := "abc".toUTF8 }]⟩
      let (ct, body) := encodeMultipart form
      let resp := uploadHttp ⟨.post, ["upload"], [], [], .raw ct body, none⟩
      shouldBe resp.status.toCode 200
      shouldBe resp.body (.raw "text/plain; charset=utf-8" "notes.txt".toUTF8)

/-- `LSpec` suite for HTTP primitives. -/
def spec : Spec :=
  describe "Primitives" do
    formAndMultipartSpec
    multipartEdgeSpec
    contentNegSpec
    endToEndSpec

end PolyFunServer.ApiTest.Primitives
