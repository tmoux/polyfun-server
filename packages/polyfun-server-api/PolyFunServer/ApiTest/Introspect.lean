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

set_option linter.hashCommand false

open Lean PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api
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

-- Scalar JSON schemas (all 6 scalars + text-position `.unit`).
#guard Scalar.toJsonSchema .unit == Json.mkObj [("type", Json.str "null")]
#guard Scalar.toJsonSchema .bool == Json.mkObj [("type", Json.str "boolean")]
#guard Scalar.toJsonSchema .nat ==
  Json.mkObj [("type", Json.str "integer"), ("minimum", Json.num 0)]
#guard Scalar.toJsonSchema .int == Json.mkObj [("type", Json.str "integer")]
#guard Scalar.toJsonSchema .string == Json.mkObj [("type", Json.str "string")]
#guard (Scalar.toJsonSchema .bytes).getObjValAs? String "contentEncoding" == .ok "base64url"
#guard (Scalar.toJsonSchema .bytes).getObjValAs? String "pattern" == .ok "^[A-Za-z0-9_-]*$"
#guard Scalar.toTextJsonSchema .unit ==
  Json.mkObj [("type", Json.str "string"), ("const", Json.str "")]

-- Nested Option and Option Unit (where inner.canBeNull = true) wrap `some` branch.
#guard
  let txt := (Schema.toJsonSchema (.option (.option (.scalar .string)))).compress
  containsSubstr txt "\"anyOf\"" && containsSubstr txt "\"some\"" &&
    containsSubstr txt "\"additionalProperties\":false"
#guard
  let txt := (Schema.toJsonSchema (.option (.scalar .unit))).compress
  containsSubstr txt "\"anyOf\"" && containsSubstr txt "\"some\""
#guard
  let txt := (Schema.toJsonSchema (.option (.named "U" none (.scalar .unit)))).compress
  containsSubstr txt "\"anyOf\"" && containsSubstr txt "\"some\""

-- Non-nullable Option emits bare inner schema alongside null.
#guard
  let txt := (Schema.toJsonSchema (.option (.scalar .string))).compress
  containsSubstr txt "\"anyOf\"" && !containsSubstr txt "\"some\""

-- Empty record and empty tagged union (Draft 2020-12: `false`, not invalid `oneOf: []`).
#guard Schema.toJsonSchema (.tagged .nil) == Json.bool false
#guard
  let txt := (Schema.toJsonSchema (.record .nil)).compress
  containsSubstr txt "\"required\":[]" && containsSubstr txt "\"additionalProperties\":false"

-- Nested `.named`: outer title/description override inner metadata.
#guard
  let nested :=
    Schema.named "Outer" (some "Outer doc")
      (.named "Inner" (some "Inner doc") (.scalar .string))
  let js := Schema.toJsonSchema nested
  js.getObjValAs? String "title" == .ok "Outer" &&
  js.getObjValAs? String "description" == .ok "Outer doc"

-- Field docstring overrides inner `.named` type docstring.
#guard
  let recSchema :=
    Schema.record <|
      .cons "field" (some "Field doc")
        (.named "FieldType" (some "Type doc") (.scalar .int)) .nil
  match (Schema.toJsonSchema recSchema).getObjVal? "properties" with
  | .ok props =>
    match props.getObjVal? "field" with
    | .ok fjs => fjs.getObjValAs? String "description" == .ok "Field doc"
    | .error _ => false
  | .error _ => false

-- Record preserves title, field descriptions, required list, array items, and closed object.
#guard
  let txt := (Schema.toJsonSchema sampleRecordSchema).compress
  containsSubstr txt "\"title\":\"Item\"" &&
  containsSubstr txt "\"description\":\"A stored item\"" &&
  containsSubstr txt "\"description\":\"Unique identifier\"" &&
  containsSubstr txt "\"note\"" &&
  containsSubstr txt "\"tags\"" &&
  containsSubstr txt "\"items\"" &&
  containsSubstr txt "\"required\":[\"id\",\"note\",\"tags\"]" &&
  containsSubstr txt "\"additionalProperties\":false"

-- Tagged union emits `oneOf` with `const` tag discriminators.
#guard
  let txt := (Schema.toJsonSchema sampleUnionSchema).compress
  containsSubstr txt "\"oneOf\"" &&
  containsSubstr txt "\"const\":\"ok\"" &&
  containsSubstr txt "\"const\":\"err\"" &&
  containsSubstr txt "\"description\":\"Success\""

-- All 7 `ResponseSchema` constructors export expected fields.
#guard
  (ResponseSchema.toJsonSchema .empty).getObjValAs? String "kind" == .ok "empty" &&
  (ResponseSchema.toJsonSchema (.json (.scalar .string))).getObjValAs? String "contentType" ==
    .ok "application/json" &&
  (ResponseSchema.toJsonSchema .plainText).getObjValAs? String "contentType" ==
    .ok "text/plain; charset=utf-8" &&
  (ResponseSchema.toJsonSchema (.withHeader "x-id" .nat .empty)).getObjValAs? String "header" ==
    .ok "x-id" &&
  (ResponseSchema.toJsonSchema (.withSetCookie "sid" .string .plainText)).getObjValAs? String
    "cookie" == .ok "sid" &&
  containsSubstr (ResponseSchema.toJsonSchema (.negotiated (.scalar .bool))).compress
    "\"variants\"" &&
  containsSubstr
    (ResponseSchema.toJsonSchema (.fallible (.scalar .string) (.json (.scalar .nat)))).compress
    "\"error\""

-- Concrete stateful API for manifest, route-table, and `activeRoutesFrom` tests.
private inductive Phase where
  | anon
  | authed (uid : Nat)
  deriving DecidableEq, Repr

private abbrev demoApi : ApiSpec Phase :=
  ApiSpec.when (fun | .anon => true | _ => false) (.ep <|
    "login" :> Cookie "sid" (Option String) :> Body String :>
      Post (WithSetCookie "sid" String {} PlainText)
      |>.consume (fun _ _ ↦ .anon) |>.withSummary "Start session")
  :<|> ApiSpec.guard (fun | .authed u => some u | _ => none) (.ep <|
    "items" :> Capture "id" Nat :> Query "v" (Option Nat) :> Header "X-Req" (Option String) :>
      Get PlainText |>.consume (fun u _ ↦ .authed u) |>.withSummary "Fetch\nitem")
  :<|> ApiSpec.guard (fun | .authed u => some u | _ => none) (.ep <|
    "files" :> CaptureAll "rest" String :> Query "dl" Bool :> Query "tag" (List String) :>
      Header "X-Key" String :> Header "X-Extra" (List String) :> Cookie "sid" String :>
      Body UrlEncodedForm :> Post PlainText |>.consume (fun u _ ↦ .authed u))
  :<|> ApiSpec.guard (fun | .authed u => some u | _ => none) (.ep <|
    "upload" :> Body MultipartForm :> Post PlainText |>.consume (fun u _ ↦ .authed u))
  :<|> ApiSpec.guard (fun | .authed u => some u | _ => none) (.ep <|
    "raw" :> RawBody "application/octet-stream" :> Post PlainText
      |>.consume (fun u _ ↦ .authed u))

-- Empty API route table contains header only.
#guard
  let emptyTbl := (ApiSpec.empty : ApiSpec Phase).formatRouteTable
  containsSubstr emptyTbl "METHOD" && (emptyTbl.splitOn "\n").length == 1

-- Route table includes method, path, cookies, query, headers, body, and single-line summary.
#guard
  let tbl := demoApi.formatRouteTable
  containsSubstr tbl "POST" &&
  containsSubstr tbl "/login" &&
  containsSubstr tbl "cookies=[sid]" &&
  containsSubstr tbl "body" &&
  containsSubstr tbl "Start session" &&
  containsSubstr tbl "Fetch item" &&
  containsSubstr tbl "/items/:id" &&
  containsSubstr tbl "query=[v]" &&
  containsSubstr tbl "headers=[x-req]"

-- `EndpointDoc.cookies` captures declared cookie names.
#guard
  match demoApi.describe with
  | loginDoc :: itemDoc :: _ => loginDoc.cookies == ["sid"] && itemDoc.cookies == []
  | _ => false

-- Service JSON manifest covers all new request-part kinds and normalized header names.
#guard
  let m := demoApi.toJsonManifest "demo" "1.0.0"
  let txt := m.compress
  (m.getObjValAs? String "title" == .ok "demo") &&
  (m.getObjValAs? String "version" == .ok "1.0.0") &&
  containsSubstr txt "https://json-schema.org/draft/2020-12/schema" &&
  containsSubstr txt "\"catchAll\":true" &&
  containsSubstr txt "\"flag\":true" &&
  containsSubstr txt "\"multi\":true" &&
  containsSubstr txt "\"x-req\"" &&
  containsSubstr txt "\"x-key\"" &&
  containsSubstr txt "\"application/x-www-form-urlencoded\"" &&
  containsSubstr txt "\"multipart/form-data\"" &&
  containsSubstr txt "\"contentMediaType\":\"application/octet-stream\""

-- `activeRoutesFrom` filters routes by each sample state.
#guard
  let active := demoApi.activeRoutesFrom [("anon", .anon), ("authed", .authed 1)]
  active.map (fun (s, d) ↦ (s, d.path)) ==
    [ ("anon", "/login")
    , ("authed", "/items/:id")
    , ("authed", "/files/*rest")
    , ("authed", "/upload")
    , ("authed", "/raw") ]

-- Empty graph rendering.
#guard formatDotGraph "empty" [] == "digraph \"empty\" {\n  rankdir=LR;\n}"
#guard formatMermaidGraph [] == "stateDiagram-v2"

-- DOT and Mermaid graph export: escaping, collision-free IDs, keywords, empty label.
#guard
  let edges : List StateTransitionEdge :=
    [ { fromLabel := "a-b"
        toLabel := "a b"
        method := .post
        path := "/login"
        label := some "ok:1%%{init}%%#<script>;\"&"
        usage := some .spawn }
    , { fromLabel := "end"
        toLabel := ""
        method := .get
        path := "/a\"b\\c\r\n"
        usage := some .borrow } ]
  let dot := formatDotGraph "g\"1" edges
  let mmd := formatMermaidGraph edges
  containsSubstr dot "digraph \"g\\\"1\"" &&
  containsSubstr dot "[spawn]" &&
  containsSubstr dot "[borrow]" &&
  containsSubstr dot "/a\\\"b\\\\c\\r\\n" &&
  containsSubstr mmd "state \"a-b\" as s0" &&
  containsSubstr mmd "state \"a b\" as s1" &&
  containsSubstr mmd "state \"end\" as s2" &&
  containsSubstr mmd "state \"(empty)\" as s3" &&
  containsSubstr mmd "s0 --> s1" &&
  containsSubstr mmd "s2 --> s3" &&
  containsSubstr mmd "#35;" &&
  containsSubstr mmd "#37;#37;" &&
  containsSubstr mmd "#60;script#62;" &&
  containsSubstr mmd "#59;" &&
  containsSubstr mmd "#34;" &&
  containsSubstr mmd "#38;"

-- `.dict` exports `{"type": "object", "additionalProperties": ...}`.
#guard
  let txt := (Schema.toJsonSchema (.dict (.scalar .nat))).compress
  containsSubstr txt "\"type\":\"object\"" &&
  containsSubstr txt "\"additionalProperties\"" &&
  containsSubstr txt "\"minimum\":0"

-- `.dynamic` with `.recDef` / `.ref` exports Draft 2020-12 `$defs` and `$ref`.
#guard
  let folderRec : RecSchema :=
    .recDef "Folder"
      [ ( "Folder"
        , .record
            [ ("name", .scalar .string)
            , ("meta", .dict (.scalar .string))
            , ("children", .array (.ref "Folder")) ] ) ]
  let txt := (Schema.toJsonSchema (.dynamic folderRec)).compress
  containsSubstr txt "\"$ref\":\"#/$defs/Folder\"" &&
  containsSubstr txt "\"$id\":\"urn:polyfun:rec:Folder\"" &&
  containsSubstr txt "\"$defs\"" &&
  containsSubstr txt "\"additionalProperties\"" &&
  containsSubstr txt "\"children\""

-- `HasSchema JsonVal` exports `.any` as `true` (no dangling `$ref`).
#guard Schema.toJsonSchema (HasSchema.schema (α := JsonVal)) == Json.bool true
#guard RecSchema.toJsonSchema .any == Json.bool true
#guard RecSchema.toJsonSchema (.tagged []) == Json.bool false
#guard RecSchema.toJsonSchema (.scalar .bool) == Json.mkObj [("type", Json.str "boolean")]
#guard
  containsSubstr (RecSchema.toJsonSchema (.option (.scalar .string))).compress "\"anyOf\""
#guard
  let txt := (RecSchema.toJsonSchema (.tagged [("a", .scalar .nat), ("b", .scalar .bool)])).compress
  containsSubstr txt "\"oneOf\"" && containsSubstr txt "\"const\":\"a\"" &&
  containsSubstr txt "\"const\":\"b\""

-- RFC 6901 + URI-fragment escaping in `$ref` / `$id`.
#guard
  let txt := (RecSchema.toJsonSchema (.recDef "a/b~c %#" [("a/b~c %#", .any)])).compress
  containsSubstr txt "\"$ref\":\"#/$defs/a~1b~0c%20%25%23\"" &&
  containsSubstr txt "\"$id\":\"urn:polyfun:rec:a~1b~0c%20%25%23\""

-- `JsonEncodingOptions`: `.external`, `.internal`, `.adjacent`, and `.wrapped`.
private def internalUnionSchema : Schema :=
  .tagged <|
    .cons "ping" (some "Empty variant") (.record .nil) <|
    .cons "user" none (.record (.cons "id" none (.scalar .nat) .nil)) <|
    .nil

#guard internalUnionSchema.WFFor { tagStyle := .internal "kind" } == true

#guard
  let txt := (Schema.toJsonSchema sampleUnionSchema { tagStyle := .external }).compress
  containsSubstr txt "\"oneOf\"" &&
  containsSubstr txt "\"properties\":{\"ok\":" &&
  containsSubstr txt "\"required\":[\"ok\"]" &&
  containsSubstr txt "\"properties\":{\"err\":" &&
  containsSubstr txt "\"required\":[\"err\"]" &&
  containsSubstr txt "\"description\":\"Success\""

#guard
  let txt := (Schema.toJsonSchema internalUnionSchema { tagStyle := .internal "kind" }).compress
  containsSubstr txt "\"kind\":{\"const\":\"ping\"}" &&
  containsSubstr txt "\"required\":[\"kind\"]" &&
  containsSubstr txt "\"description\":\"Empty variant\"" &&
  containsSubstr txt "\"kind\":{\"const\":\"user\"}" &&
  containsSubstr txt "\"id\":{" &&
  containsSubstr txt "\"required\":[\"kind\",\"id\"]"

#guard
  let txt := (Schema.toJsonSchema sampleUnionSchema { tagStyle := .internal "kind" }).compress
  containsSubstr txt "\"kind\":{\"const\":\"ok\"}" &&
  containsSubstr txt "\"value\":" &&
  containsSubstr txt "\"required\":[\"kind\",\"value\"]"

#guard
  let txt :=
    (Schema.toJsonSchema sampleUnionSchema { tagStyle := .adjacent "type" "data" }).compress
  containsSubstr txt "\"type\":{\"const\":\"ok\"}" &&
  containsSubstr txt "\"data\":" &&
  containsSubstr txt "\"required\":[\"type\",\"data\"]" &&
  containsSubstr txt "\"description\":\"Success\""

#guard
  let txt :=
    (Schema.toJsonSchema (.option (.scalar .string)) { optionStyle := .wrapped }).compress
  containsSubstr txt "\"anyOf\"" &&
  containsSubstr txt "\"some\"" &&
  containsSubstr txt "\"additionalProperties\":false"

-- `.named` wrapping `.record` under `.internal`, plus non-default `opts` propagation.
private def namedInternalUnion : Schema :=
  .tagged <|
    .cons "user" (some "Outer desc")
      (.named "User" (some "Inner desc") (.record (.cons "id" none (.scalar .nat) .nil)))
      .nil

#guard namedInternalUnion.WFFor { tagStyle := .internal "kind" } == true
#guard
  let txt := (Schema.toJsonSchema namedInternalUnion { tagStyle := .internal "kind" }).compress
  containsSubstr txt "\"title\":\"User\"" &&
  containsSubstr txt "\"additionalProperties\":false" &&
  containsSubstr txt "\"kind\":{\"const\":\"user\"}" &&
  containsSubstr txt "\"required\":[\"kind\",\"id\"]" &&
  containsSubstr txt "\"description\":\"Outer desc\""

#guard
  let opts : JsonEncodingOptions := { tagStyle := .external }
  let rsTxt := (ResponseSchema.toJsonSchema (.json sampleUnionSchema) opts).compress
  let sumApi : ApiSpec Unit := ApiSpec.ep ("u" :> Body (Sum String Int) :> Post PlainText)
  let mTxt := (sumApi.toJsonManifest "demo" "1.0.0" opts).compress
  containsSubstr rsTxt "\"properties\":{\"ok\":" &&
  containsSubstr mTxt "\"properties\":{\"inl\":" &&
  containsSubstr mTxt "\"required\":[\"inl\"]"

end PolyFunServer.ApiTest.Introspect
