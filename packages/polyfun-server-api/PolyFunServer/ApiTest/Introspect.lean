import LSpec
import PolyFunServer.Api
import PolyFunServer.Api.Introspect

/-!
# Tests for `PolyFunServer.Api.Introspect`

Exercises route-table pretty-printing, Draft 2020-12 JSON Schema export for all `Schema` and
`ResponseSchema` variants (including nested `.named`, `.tagged .nil`, `.option (.scalar .unit)`,
and field docstrings overriding type docstrings), service JSON manifest generation,
`activeRoutesFrom`, and DOT/Mermaid state-machine graph export (including collision-free IDs,
reserved keywords, and special-character escaping).
-/

namespace PolyFunServer.ApiTest.Introspect

open Lean LSpec PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
open scoped PolyFunServer.Api.Notation

/-- Check whether `needle` appears as a substring of `haystack`. -/
private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length ≥ 2

/-- Sample record schema with field docstrings and nullable nested option. -/
private def sampleRecordSchema : Schema :=
  .named "Item" (some "A stored item") <|
    .record <|
      .cons "id" (some "Unique identifier") (.scalar .nat) <|
      .cons "note" none (.option (.option (.scalar .string))) <|
      .cons "tags" none (.array (.scalar .string)) <|
      .nil

/-- Sample tagged-union schema. -/
private def sampleUnionSchema : Schema :=
  .tagged <|
    .cons "ok" (some "Success") (.scalar .string) <|
    .cons "err" none (.scalar .int) <|
    .nil

private inductive Phase where
  | anon
  | authed (uid : Nat)
  deriving DecidableEq, Repr

private abbrev demoApi : ApiSpec Phase :=
  ApiSpec.when (fun | .anon => true | _ => false) (.ep <|
    "login" :> Body String :>
      Post (WithHeader "x-session" String PlainText)
      |>.consume (fun _ _ ↦ .anon) |>.withSummary "Start session")
  :<|> ApiSpec.guard (fun | .authed u => some u | _ => none) (.ep <|
    "items" :> Capture "id" Nat :> Query "v" (Option Nat) :> Header "X-Req" (Option String) :>
      Get PlainText |>.consume (fun u _ ↦ .authed u) |>.withSummary "Fetch\nitem")
  :<|> ApiSpec.guard (fun | .authed u => some u | _ => none) (.ep <|
    "files" :> CaptureAll "rest" String :> Query "dl" Bool :> Query "tag" (List String) :>
      Header "X-Key" String :> Header "X-Extra" (List String) :>
      Body UrlEncodedForm :> Post PlainText |>.consume (fun u _ ↦ .authed u))
  :<|> ApiSpec.guard (fun | .authed u => some u | _ => none) (.ep <|
    "upload" :> Body MultipartForm :> Post PlainText |>.consume (fun u _ ↦ .authed u))
  :<|> ApiSpec.guard (fun | .authed u => some u | _ => none) (.ep <|
    "raw" :> RawBody "application/octet-stream" :> Post PlainText
      |>.consume (fun u _ ↦ .authed u))

private abbrev demoSvc : VerifiedService Phase :=
  { init := .anon
    publicApi := .ep ("health" :> Get PlainText)
    sessionApi :=
      ApiSpec.when (fun | .anon => true | _ => false) (.ep <|
        "login" :> Body String :> Post (WithHeader "x-session" String PlainText)
          |>.consume (fun _ _ ↦ .anon))
      :<|> ApiSpec.guard (fun | .authed u => some u | _ => none) (.ep <|
        "items" :> Capture "id" Nat :> Get PlainText |>.consume (fun u _ ↦ .authed u)) }

private def internalUnionSchema : Schema :=
  .tagged <|
    .cons "ping" (some "Empty variant") (.record .nil) <|
    .cons "user" none (.record (.cons "id" none (.scalar .nat) .nil)) <|
    .nil

private def namedInternalUnion : Schema :=
  .tagged <|
    .cons "user" (some "Outer desc")
      (.named "User" (some "Inner desc") (.record (.cons "id" none (.scalar .nat) .nil)))
      .nil

private def shouldBeJson (actual expected : Json) : AssertM Unit :=
  if actual == expected then pure ()
  else fail s!"expected {expected.compress}, got {actual.compress}"

private def scalarAndOptionSpec : Spec :=
  describe "Scalar, Option, and empty JSON schemas" do
    it "exports all scalar schemas and text-position unit" do
      shouldBeJson (Scalar.toJsonSchema .unit) (Json.mkObj [("type", Json.str "null")])
      shouldBeJson (Scalar.toJsonSchema .bool) (Json.mkObj [("type", Json.str "boolean")])
      shouldBeJson (Scalar.toJsonSchema .nat)
        (Json.mkObj [("type", Json.str "integer"), ("minimum", Json.num 0)])
      shouldBeJson (Scalar.toJsonSchema .int) (Json.mkObj [("type", Json.str "integer")])
      shouldBeJson (Scalar.toJsonSchema .string) (Json.mkObj [("type", Json.str "string")])
      expect ((Scalar.toJsonSchema .bytes).getObjValAs? String "contentEncoding" == .ok "base64url")
      expect ((Scalar.toJsonSchema .bytes).getObjValAs? String "pattern" == .ok "^[A-Za-z0-9_-]*$")
      shouldBeJson (Scalar.toTextJsonSchema .unit)
        (Json.mkObj [("type", Json.str "string"), ("const", Json.str "")])
    it "wraps nullable Option branches and leaves non-nullable Option bare" do
      let nestedOpt := (Schema.toJsonSchema (.option (.option (.scalar .string)))).compress
      expect (containsSubstr nestedOpt "\"anyOf\"" && containsSubstr nestedOpt "\"some\"" &&
        containsSubstr nestedOpt "\"additionalProperties\":false")
      let optUnit := (Schema.toJsonSchema (.option (.scalar .unit))).compress
      expect (containsSubstr optUnit "\"anyOf\"" && containsSubstr optUnit "\"some\"")
      let optNamedUnit := (Schema.toJsonSchema (.option (.named "U" none (.scalar .unit)))).compress
      expect (containsSubstr optNamedUnit "\"anyOf\"" && containsSubstr optNamedUnit "\"some\"")
      let optStr := (Schema.toJsonSchema (.option (.scalar .string))).compress
      expect (containsSubstr optStr "\"anyOf\"" && !containsSubstr optStr "\"some\"")
    it "handles empty tagged unions and empty records" do
      shouldBeJson (Schema.toJsonSchema (.tagged .nil)) (Json.bool false)
      let emptyRec := (Schema.toJsonSchema (.record .nil)).compress
      expect (containsSubstr emptyRec "\"required\":[]" &&
        containsSubstr emptyRec "\"additionalProperties\":false")

private def recordAndUnionSpec : Spec :=
  describe "Named, record, union, and response schemas" do
    it "overrides nested metadata and field docstrings" do
      let nested := Schema.named "Outer" (some "Outer doc")
        (.named "Inner" (some "Inner doc") (.scalar .string))
      let js := Schema.toJsonSchema nested
      expect (js.getObjValAs? String "title" == .ok "Outer" &&
        js.getObjValAs? String "description" == .ok "Outer doc")
      let recSchema := Schema.record <|
        .cons "field" (some "Field doc")
          (.named "FieldType" (some "Type doc") (.scalar .int)) .nil
      let fieldDescOk := match (Schema.toJsonSchema recSchema).getObjVal? "properties" with
        | .ok props =>
          match props.getObjVal? "field" with
          | .ok fjs => fjs.getObjValAs? String "description" == .ok "Field doc"
          | .error _ => false
        | .error _ => false
      expect fieldDescOk
    it "exports record and tagged-union fields" do
      let recTxt := (Schema.toJsonSchema sampleRecordSchema).compress
      expect (containsSubstr recTxt "\"title\":\"Item\"" &&
        containsSubstr recTxt "\"description\":\"A stored item\"" &&
        containsSubstr recTxt "\"description\":\"Unique identifier\"" &&
        containsSubstr recTxt "\"note\"" && containsSubstr recTxt "\"tags\"" &&
        containsSubstr recTxt "\"items\"" &&
        containsSubstr recTxt "\"required\":[\"id\",\"note\",\"tags\"]" &&
        containsSubstr recTxt "\"additionalProperties\":false")
      let unionTxt := (Schema.toJsonSchema sampleUnionSchema).compress
      expect (containsSubstr unionTxt "\"oneOf\"" && containsSubstr unionTxt "\"const\":\"ok\"" &&
        containsSubstr unionTxt "\"const\":\"err\"" &&
        containsSubstr unionTxt "\"description\":\"Success\"")
    it "exports all ResponseSchema constructors" do
      expect ((ResponseSchema.toJsonSchema .empty).getObjValAs? String "kind" == .ok "empty")
      expect ((ResponseSchema.toJsonSchema (.json (.scalar .string))).getObjValAs?
        String "contentType" == .ok "application/json")
      expect ((ResponseSchema.toJsonSchema .plainText).getObjValAs? String "contentType" ==
        .ok "text/plain; charset=utf-8")
      expect ((ResponseSchema.toJsonSchema (.withHeader "x-id" .nat .empty)).getObjValAs?
        String "header" == .ok "x-id")
      expect (containsSubstr (ResponseSchema.toJsonSchema (.negotiated (.scalar .bool))).compress
        "\"variants\"")
      expect (containsSubstr
        (ResponseSchema.toJsonSchema (.fallible (.scalar .string) (.json (.scalar .nat)))).compress
        "\"error\"")

private def manifestAndTableSpec : Spec :=
  describe "Route table, JSON manifest, and active routes" do
    it "formats empty and populated route tables" do
      let emptyTbl := (ApiSpec.empty : ApiSpec Phase).formatRouteTable
      expect (containsSubstr emptyTbl "METHOD" && (emptyTbl.splitOn "\n").length == 1)
      let tbl := demoApi.formatRouteTable
      expect (containsSubstr tbl "POST" && containsSubstr tbl "/login" &&
        containsSubstr tbl "body" &&
        containsSubstr tbl "Start session" && containsSubstr tbl "Fetch item" &&
        containsSubstr tbl "/items/:id" && containsSubstr tbl "query=[v]" &&
        containsSubstr tbl "headers=[x-req]")
    it "exports OpenAPI 3.1.0 and activeRoutesFrom" do
      let m := demoApi.toOpenApi "demo" "1.0.0"
      let txt := m.compress
      expect ((m.getObjValAs? String "openapi" == .ok "3.1.0") &&
        ((m.getObjVal? "info").bind (·.getObjValAs? String "title") == .ok "demo") &&
        ((m.getObjVal? "info").bind (·.getObjValAs? String "version") == .ok "1.0.0") &&
        containsSubstr txt "https://json-schema.org/draft/2020-12/schema" &&
        containsSubstr txt "\"/items/{id}\"" && containsSubstr txt "\"/files/{rest}\"" &&
        containsSubstr txt "\"in\":\"header\"" && containsSubstr txt "\"x-req\"" &&
        containsSubstr txt "\"x-key\"" &&
        containsSubstr txt "\"application/x-www-form-urlencoded\"" &&
        containsSubstr txt "\"multipart/form-data\"" &&
        containsSubstr txt "\"contentMediaType\":\"application/octet-stream\"" &&
        containsSubstr txt "\"required\":false")
      let cookieJson := demoSvc.toOpenApi "demo" "1.0.0" (security := .cookie "sid")
      let cookieDoc := cookieJson.compress
      let pubNoSec := match (cookieJson.getObjVal? "paths").bind (·.getObjVal? "/health")
          |>.bind (·.getObjVal? "get") with
        | .ok op => match op.getObjVal? "security" with | .error _ => true | .ok _ => false
        | .error _ => false
      expect (pubNoSec &&
        containsSubstr cookieDoc "\"type\":\"apiKey\"" &&
        containsSubstr cookieDoc "\"in\":\"cookie\"" &&
        containsSubstr cookieDoc "\"name\":\"sid\"" &&
        containsSubstr cookieDoc "\"cookieAuth\":[]")
      let nesSch := (inferInstance : HasResponseSchema .ok NonEmptyString).responseSchema
      expect (containsSubstr (nesSch.toJsonSchema.compress) "\"minLength\":1")
      let active := demoApi.activeRoutesFrom [("anon", .anon), ("authed", .authed 1)]
      shouldBe (active.map fun (s, d) ↦ (s, d.path))
        [("anon", "/login"), ("authed", "/items/:id"), ("authed", "/files/*rest"),
         ("authed", "/upload"), ("authed", "/raw")]

private def graphSpec : Spec :=
  describe "DOT and Mermaid state-machine graphs" do
    it "renders empty graphs" do
      shouldBe (formatDotGraph "empty" []) "digraph \"empty\" {\n  rankdir=LR;\n}"
      shouldBe (formatMermaidGraph []) "stateDiagram-v2"
    it "escapes special characters and assigns collision-free IDs" do
      let edges : List StateTransitionEdge :=
        [ { fromLabel := "a-b", toLabel := "a b", method := .post, path := "/login",
            label := some "ok:1%%{init}%%#<script>;\"&", usage := some .spawn }
        , { fromLabel := "end", toLabel := "", method := .get, path := "/a\"b\\c\r\n",
            usage := some .borrow } ]
      let dot := formatDotGraph "g\"1" edges
      let mmd := formatMermaidGraph edges
      expect (containsSubstr dot "digraph \"g\\\"1\"" && containsSubstr dot "[spawn]" &&
        containsSubstr dot "[borrow]" && containsSubstr dot "/a\\\"b\\\\c\\r\\n" &&
        containsSubstr mmd "state \"a-b\" as s0" && containsSubstr mmd "state \"a b\" as s1" &&
        containsSubstr mmd "state \"end\" as s2" && containsSubstr mmd "state \"(empty)\" as s3" &&
        containsSubstr mmd "s0 --> s1" && containsSubstr mmd "s2 --> s3" &&
        containsSubstr mmd "#35;" && containsSubstr mmd "#37;#37;" &&
        containsSubstr mmd "#60;script#62;" && containsSubstr mmd "#59;" &&
        containsSubstr mmd "#34;" && containsSubstr mmd "#38;")

private def dynamicAndPointerSpec : Spec :=
  describe "Dict, recursive schemas, and JSON-Pointer escaping" do
    it "exports dict and recursive schemas with $defs/$ref" do
      let dictTxt := (Schema.toJsonSchema (.dict (.scalar .nat))).compress
      expect (containsSubstr dictTxt "\"type\":\"object\"" &&
        containsSubstr dictTxt "\"additionalProperties\"" && containsSubstr dictTxt "\"minimum\":0")
      let folderRec : RecSchema :=
        .recDef "Folder"
          [ ( "Folder"
            , .record
                [ ("name", .scalar .string), ("meta", .dict (.scalar .string))
                , ("children", .array (.ref "Folder")) ] ) ]
      let recTxt := (Schema.toJsonSchema (.dynamic folderRec)).compress
      expect (containsSubstr recTxt "\"$ref\":\"#/$defs/Folder\"" &&
        containsSubstr recTxt "\"$id\":\"urn:polyfun:rec:Folder\"" &&
        containsSubstr recTxt "\"$defs\"" && containsSubstr recTxt "\"additionalProperties\"" &&
        containsSubstr recTxt "\"children\"")
    it "exports JsonVal and RecSchema primitives with RFC 6901 escaping" do
      shouldBeJson (Schema.toJsonSchema (HasSchema.schema (α := JsonVal))) (Json.bool true)
      shouldBeJson (RecSchema.toJsonSchema .any) (Json.bool true)
      shouldBeJson (RecSchema.toJsonSchema (.tagged [])) (Json.bool false)
      shouldBeJson (RecSchema.toJsonSchema (.scalar .bool))
        (Json.mkObj [("type", Json.str "boolean")])
      expect (containsSubstr (RecSchema.toJsonSchema (.option (.scalar .string))).compress
        "\"anyOf\"")
      let tagTxt :=
        (RecSchema.toJsonSchema (.tagged [("a", .scalar .nat), ("b", .scalar .bool)])).compress
      expect (containsSubstr tagTxt "\"oneOf\"" && containsSubstr tagTxt "\"const\":\"a\"" &&
        containsSubstr tagTxt "\"const\":\"b\"")
      let escTxt := (RecSchema.toJsonSchema (.recDef "a/b~c %#" [("a/b~c %#", .any)])).compress
      expect (containsSubstr escTxt "\"$ref\":\"#/$defs/a~1b~0c%20%25%23\"" &&
        containsSubstr escTxt "\"$id\":\"urn:polyfun:rec:a~1b~0c%20%25%23\"")

private def encodingOptionsSpec : Spec :=
  describe "JsonEncodingOptions tag and option styles" do
    it "exports external, internal, adjacent, and wrapped styles" do
      expect (internalUnionSchema.WFFor { tagStyle := .internal "kind" })
      let extTxt := (Schema.toJsonSchema sampleUnionSchema { tagStyle := .external }).compress
      expect (containsSubstr extTxt "\"oneOf\"" &&
        containsSubstr extTxt "\"properties\":{\"ok\":" &&
        containsSubstr extTxt "\"required\":[\"ok\"]" &&
        containsSubstr extTxt "\"properties\":{\"err\":" &&
        containsSubstr extTxt "\"required\":[\"err\"]" &&
        containsSubstr extTxt "\"description\":\"Success\"")
      let intOpts : JsonEncodingOptions := { tagStyle := .internal "kind" }
      let intTxt := (Schema.toJsonSchema internalUnionSchema intOpts).compress
      expect (containsSubstr intTxt "\"kind\":{\"const\":\"ping\"}" &&
        containsSubstr intTxt "\"required\":[\"kind\"]" &&
        containsSubstr intTxt "\"description\":\"Empty variant\"" &&
        containsSubstr intTxt "\"kind\":{\"const\":\"user\"}" &&
        containsSubstr intTxt "\"id\":{" && containsSubstr intTxt "\"required\":[\"kind\",\"id\"]")
      let intValTxt :=
        (Schema.toJsonSchema sampleUnionSchema { tagStyle := .internal "kind" }).compress
      expect (containsSubstr intValTxt "\"kind\":{\"const\":\"ok\"}" &&
        containsSubstr intValTxt "\"value\":" &&
        containsSubstr intValTxt "\"required\":[\"kind\",\"value\"]")
      let adjTxt :=
        (Schema.toJsonSchema sampleUnionSchema { tagStyle := .adjacent "type" "data" }).compress
      expect (containsSubstr adjTxt "\"type\":{\"const\":\"ok\"}" &&
        containsSubstr adjTxt "\"data\":" &&
        containsSubstr adjTxt "\"required\":[\"type\",\"data\"]" &&
        containsSubstr adjTxt "\"description\":\"Success\"")
      let wrapTxt :=
        (Schema.toJsonSchema (.option (.scalar .string)) { optionStyle := .wrapped }).compress
      expect (containsSubstr wrapTxt "\"anyOf\"" && containsSubstr wrapTxt "\"some\"" &&
        containsSubstr wrapTxt "\"additionalProperties\":false")
    it "propagates options through named records, ResponseSchema, and manifests" do
      expect (namedInternalUnion.WFFor { tagStyle := .internal "kind" })
      let txt := (Schema.toJsonSchema namedInternalUnion { tagStyle := .internal "kind" }).compress
      expect (containsSubstr txt "\"title\":\"User\"" &&
        containsSubstr txt "\"additionalProperties\":false" &&
        containsSubstr txt "\"kind\":{\"const\":\"user\"}" &&
        containsSubstr txt "\"required\":[\"kind\",\"id\"]" &&
        containsSubstr txt "\"description\":\"Outer desc\"")
      let opts : JsonEncodingOptions := { tagStyle := .external }
      let rsTxt := (ResponseSchema.toJsonSchema (.json sampleUnionSchema) opts).compress
      let sumApi : ApiSpec Unit := ApiSpec.ep ("u" :> Body (Sum String Int) :> Post PlainText)
      let mTxt := (sumApi.toOpenApi "demo" "1.0.0" opts).compress
      expect (containsSubstr rsTxt "\"properties\":{\"ok\":" &&
        containsSubstr mTxt "\"properties\":{\"inl\":" &&
        containsSubstr mTxt "\"required\":[\"inl\"]")

private def constraintsSpec : Spec :=
  describe "ScalarConstraints JSON Schema export" do
    it "emits minLength, maxLength, minimum, maximum, and pattern for refined types" do
      let ne := Schema.toJsonSchema (HasSchema.schema (α := NonEmptyString))
      let bnd := Schema.toJsonSchema (HasSchema.schema (α := BoundedString 3 12))
      let nn := Schema.toJsonSchema (HasSchema.schema (α := NoNulString))
      let fin5 := Schema.toJsonSchema (HasSchema.schema (α := Fin 5))
      let fin0 := Schema.toJsonSchema (HasSchema.schema (α := Fin 0))
      let u8 := Schema.toJsonSchema (HasSchema.schema (α := UInt8))
      let u16 := Schema.toJsonSchema (HasSchema.schema (α := UInt16))
      let u32 := Schema.toJsonSchema (HasSchema.schema (α := UInt32))
      let u64 := Schema.toJsonSchema (HasSchema.schema (α := UInt64))
      let usz := Schema.toJsonSchema (HasSchema.schema (α := USize))
      let subU8 := Schema.toJsonSchema
        (HasSchema.schema (α := { x : UInt8 // x.toNat < 10 }))
      expect (ne.getObjValAs? Nat "minLength" == .ok 1 &&
        (ne.getObjVal? "title" matches .error _) &&
        bnd.getObjValAs? Nat "minLength" == .ok 3 &&
        bnd.getObjValAs? Nat "maxLength" == .ok 12 &&
        nn.getObjValAs? String "pattern" == .ok "^[^\\u0000]*$" &&
        fin5.getObjValAs? Int "minimum" == .ok 0 && fin5.getObjValAs? Int "maximum" == .ok 4 &&
        (fin0.getObjVal? "maximum" matches .error _) &&
        u8.getObjValAs? Int "minimum" == .ok 0 && u8.getObjValAs? Int "maximum" == .ok 255 &&
        u16.getObjValAs? Int "minimum" == .ok 0 && u16.getObjValAs? Int "maximum" == .ok 65535 &&
        u32.getObjValAs? Int "minimum" == .ok 0 &&
        u32.getObjValAs? Int "maximum" == .ok 4294967295 &&
        u64.getObjValAs? Int "minimum" == .ok 0 &&
        u64.getObjValAs? Int "maximum" == .ok 18446744073709551615 &&
        (usz.getObjVal? "maximum" matches .error _) &&
        subU8.getObjValAs? Int "maximum" == .ok 255)
      expect ((HasSchema.decodeJson (α := NonEmptyString) (.str "") matches .error _) &&
        (HasSchema.decodeJson (α := NonEmptyString) (.str "ok") |>.toOption.map (·.val)) ==
          some "ok" &&
        (HasSchema.decodeJson (α := BoundedString 2 4) (.str "a") matches .error _) &&
        (HasSchema.decodeJson (α := BoundedString 2 4) (.str "abc") |>.toOption.map (·.val)) ==
          some "abc" &&
        (HasSchema.decodeJson (α := NoNulString) (.str "a\x00b") matches .error _))
      let recStr := RecSchema.toJsonSchema
        (.scalar .string { minLength? := some 1, maxLength? := some 32 })
      expect (recStr.getObjValAs? Nat "minLength" == .ok 1 &&
        recStr.getObjValAs? Nat "maxLength" == .ok 32)

private def recEncodingOptionsSpec : Spec :=
  describe "Nested constraints and RecSchema encoding options" do
    it "intersects nested constraints and handles anonymous .named wrappers" do
      let anonDoc := Schema.toJsonSchema (.named "" (some "desc") (.scalar .string) {})
      let titled := Schema.toJsonSchema
        (.named "Title" none (.named "" none (.scalar .string) { minLength? := some 2 }) {})
      let tightened := Schema.toJsonSchema
        (.named "" none
          (.named "" none (.scalar .string) { minLength? := some 5, maxLength? := some 10,
                                              pattern? := some "^a" })
          { minLength? := some 2, maxLength? := some 20, pattern? := some "b$" })
      let patTxt := tightened.compress
      expect ((anonDoc.getObjVal? "title" matches .error _) &&
        anonDoc.getObjValAs? String "description" == .ok "desc" &&
        titled.getObjValAs? String "title" == .ok "Title" &&
        titled.getObjValAs? Nat "minLength" == .ok 2 &&
        tightened.getObjValAs? Int "minLength" == .ok 5 &&
        tightened.getObjValAs? Int "maxLength" == .ok 10 &&
        containsSubstr patTxt "\"allOf\"" &&
        containsSubstr patTxt "\"pattern\":\"^a\"" &&
        containsSubstr patTxt "\"pattern\":\"b$\"")
    it "honors tagStyle and optionStyle in RecSchema.toJsonSchema" do
      let recUnion : RecSchema := .tagged
        [ ("ok", .record [("id", .scalar .nat)])
        , ("bad", .record [("kind", .scalar .string)]) ]
      let ext := (Schema.toJsonSchema (.dynamic recUnion) { tagStyle := .external }).compress
      let int := (Schema.toJsonSchema (.dynamic recUnion) { tagStyle := .internal "kind" }).compress
      let valCol :=
        (RecSchema.toJsonSchema (.tagged [("v", .scalar .nat)])
          { tagStyle := .internal "value" }).compress
      let adj :=
        (Schema.toJsonSchema (.dynamic recUnion) { tagStyle := .adjacent "t" "v" }).compress
      let optWrap :=
        (RecSchema.toJsonSchema (.option (.scalar .string)) { optionStyle := .wrapped }).compress
      let optNull :=
        (RecSchema.toJsonSchema (.option (.scalar .string)) { optionStyle := .nullable }).compress
      let optRef :=
        (RecSchema.toJsonSchema (.option (.ref "T")) { optionStyle := .nullable }).compress
      expect (containsSubstr ext "\"properties\":{\"ok\":" &&
        containsSubstr int "\"required\":[\"kind\",\"id\"]" &&
        containsSubstr int "\"value\":{" &&
        containsSubstr valCol "\"required\":[\"value\"]" &&
        containsSubstr valCol "\"const\":\"v\"" &&
        containsSubstr adj "\"t\":{\"const\":\"ok\"}" &&
        containsSubstr adj "\"v\":" &&
        containsSubstr optWrap "\"some\"" &&
        !containsSubstr optNull "\"some\"" &&
        containsSubstr optRef "\"some\"")

/-- `LSpec` suite for `PolyFunServer.Api.Introspect`. -/
def spec : Spec :=
  describe "Introspect" do
    scalarAndOptionSpec
    recordAndUnionSpec
    manifestAndTableSpec
    graphSpec
    dynamicAndPointerSpec
    encodingOptionsSpec
    constraintsSpec
    recEncodingOptionsSpec

end PolyFunServer.ApiTest.Introspect
