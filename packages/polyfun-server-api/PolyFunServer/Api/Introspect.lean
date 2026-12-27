module

public import PolyFunServer.Api.Compile

/-!
# Static API introspection, JSON Schema export, and state-graph rendering

Provides machine- and human-readable exports derived directly from `ApiSpec`, `Endpoint`,
`RoutePart`, `ResponseSchema`, and `PolyFunServer.Schema`:

* Route-table pretty-printing (`EndpointDoc.formatRow`, `ApiSpec.formatRouteTable`).
* Draft 2020-12 JSON Schema export (`Scalar.toJsonSchema`, `Scalar.toTextJsonSchema`,
  `Schema.toJsonSchema`, `ResponseSchema.toJsonSchema`).
* Full service manifest JSON export (`Endpoint.toJsonManifest`, `ApiSpec.toJsonManifest`).
* State-machine graph exporters (`StateTransitionEdge`, `ApiSpec.activeRoutesFrom`,
  `formatDotGraph`, `formatMermaidGraph`) with collision-free synthetic IDs and escaping.
-/

@[expose] public section

namespace PolyFunServer.Api

open Lean PolyFunServer.Core PolyFunServer.Schema

namespace IntrospectInternal

/-- Right-pad `s` with ASCII spaces to at least `width` characters. -/
def padRight (s : String) (width : Nat) : String :=
  if s.length ≥ width then s
  else s ++ String.ofList (List.replicate (width - s.length) ' ')

/-- Render an HTTP method name in uppercase. -/
def httpMethodUpper (m : Std.Http.Method) : String :=
  toString m |>.toUpper

/-- Collapse CR/LF in single-line table text into spaces. -/
def singleLine (s : String) : String :=
  String.ofList <| s.toList.flatMap fun
    | '\r' => []
    | '\n' => [' ']
    | c => [c]

end IntrospectInternal

/-! ## Route-table pretty-printing -/

/-- Render a single `EndpointDoc` as an aligned route-table row. -/
def EndpointDoc.formatRow (doc : EndpointDoc) (methodWidth : Nat := 7)
    (pathWidth : Nat := 32) : String :=
  let base :=
    s!"{IntrospectInternal.padRight (IntrospectInternal.httpMethodUpper doc.method) methodWidth} " ++
    s!"{IntrospectInternal.padRight doc.path pathWidth} {doc.status.toCode}"
  let extras :=
    let q := if doc.queryParams.isEmpty then []
      else [s!"query=[{String.intercalate "," doc.queryParams}]"]
    let h := if doc.headers.isEmpty then []
      else [s!"headers=[{String.intercalate "," doc.headers}]"]
    let c := if doc.cookies.isEmpty then []
      else [s!"cookies=[{String.intercalate "," doc.cookies}]"]
    let b := if doc.hasBody then ["body"] else []
    q ++ h ++ c ++ b
  let metaPart := if extras.isEmpty then "" else "  " ++ String.intercalate " " extras
  let sumPart := match doc.summary with
    | none => ""
    | some s => s!"  -- {IntrospectInternal.singleLine s}"
  base ++ metaPart ++ sumPart

/-- Render an aligned multi-line route table for every endpoint in `api`. -/
def ApiSpec.formatRouteTable {S_in S_out : Type} (api : ApiSpec S_in S_out) : String :=
  let docs := api.describe
  let mW := docs.foldl (init := 6) fun acc d ↦
    max acc (IntrospectInternal.httpMethodUpper d.method).length
  let pW := docs.foldl (init := 4) fun acc d ↦ max acc d.path.length
  let header :=
    s!"{IntrospectInternal.padRight "METHOD" mW} {IntrospectInternal.padRight "PATH" pW} STATUS"
  let rows := docs.map (·.formatRow mW pW)
  String.intercalate "\n" (header :: rows)

/-! ## JSON Schema (Draft 2020-12) export -/

/-- Export a `Scalar` descriptor to its JSON wire JSON Schema representation. -/
def Scalar.toJsonSchema : Scalar → Json
  | .unit => Json.mkObj [("type", Json.str "null")]
  | .bool => Json.mkObj [("type", Json.str "boolean")]
  | .nat => Json.mkObj [("type", Json.str "integer"), ("minimum", Json.num 0)]
  | .int => Json.mkObj [("type", Json.str "integer")]
  | .string => Json.mkObj [("type", Json.str "string")]
  | .bytes =>
    Json.mkObj
      [ ("type", Json.str "string")
      , ("contentEncoding", Json.str "base64url")
      , ("pattern", Json.str "^[A-Za-z0-9_-]*$") ]

/-- Export a `Scalar` descriptor as used in text positions (path captures, query parameters,
headers, and cookies), where `.unit` encodes to the empty string `""`. -/
def Scalar.toTextJsonSchema : Scalar → Json
  | .unit => Json.mkObj [("type", Json.str "string"), ("const", Json.str "")]
  | s => Scalar.toJsonSchema s

mutual
  /-- Export a `PolyFunServer.Schema.Schema` to Draft 2020-12 JSON Schema, matching the exact
  canonical encoding rules of `JsonCodec` (encode-exact: records, wrapped `some`, and tagged
  unions emit `additionalProperties: false`; `JsonCodec.decodeJson` ignores extra unknown keys).
  Uninhabited `.tagged .nil` exports as `false`. Assumes `Schema.WF` for distinct field/tag
  names. -/
  def Schema.toJsonSchema : Schema → Json
    | .scalar s => Scalar.toJsonSchema s
    | .option inner =>
      let someBranch :=
        if inner.canBeNull then
          Json.mkObj
            [ ("type", Json.str "object")
            , ("properties", Json.mkObj [("some", Schema.toJsonSchema inner)])
            , ("required", Json.arr #[Json.str "some"])
            , ("additionalProperties", Json.bool false) ]
        else
          Schema.toJsonSchema inner
      Json.mkObj
        [ ("anyOf", Json.arr #[Json.mkObj [("type", Json.str "null")], someBranch]) ]
    | .array elem =>
      Json.mkObj
        [ ("type", Json.str "array")
        , ("items", Schema.toJsonSchema elem) ]
    | .record fields =>
      let (props, req) := Entries.toRecordProps fields
      Json.mkObj
        [ ("type", Json.str "object")
        , ("properties", Json.mkObj props)
        , ("required", Json.arr (req.map Json.str).toArray)
        , ("additionalProperties", Json.bool false) ]
    | .tagged .nil => Json.bool false
    | .tagged vars =>
      Json.mkObj
        [ ("oneOf", Json.arr (Entries.toTaggedBranches vars).toArray) ]
    | .named name doc? inner =>
      let base := match Schema.toJsonSchema inner with
        | .obj kvs => kvs.toList
        | other => [("allOf", Json.arr #[other])]
      let descField := match doc? with
        | none => []
        | some d => [("description", Json.str d)]
      -- Append outer `title`/`description` last so they override any inner `.named` metadata.
      Json.mkObj (base ++ [("title", Json.str name)] ++ descField)

  /-- Collect `(fieldName, jsonSchema)` pairs and required field names for a record spine. -/
  def Entries.toRecordProps : Entries → List (String × Json) × List String
    | .nil => ([], [])
    | .cons name doc? schema rest =>
      let rawSchema := Schema.toJsonSchema schema
      let propSchema := match doc?, rawSchema with
        | some d, .obj kvs =>
          -- Append field description last so it overrides any inner `.named` type description.
          Json.mkObj (kvs.toList ++ [("description", Json.str d)])
        | some d, _ =>
          Json.mkObj [("allOf", Json.arr #[rawSchema]), ("description", Json.str d)]
        | none, _ => rawSchema
      let (tailProps, tailReq) := Entries.toRecordProps rest
      ((name, propSchema) :: tailProps, name :: tailReq)

  /-- Collect JSON Schema `oneOf` branches for a tagged-union spine. -/
  def Entries.toTaggedBranches : Entries → List Json
    | .nil => []
    | .cons tag doc? schema rest =>
      let descField := match doc? with
        | none => []
        | some d => [("description", Json.str d)]
      let branch := Json.mkObj
        ([ ("type", Json.str "object")
         , ("properties", Json.mkObj
             [ ("tag", Json.mkObj [("const", Json.str tag)])
             , ("value", Schema.toJsonSchema schema) ])
         , ("required", Json.arr #[Json.str "tag", Json.str "value"])
         , ("additionalProperties", Json.bool false) ] ++ descField)
      branch :: Entries.toTaggedBranches rest
end

/-- Export a `ResponseSchema` descriptor to a structured JSON object. -/
def ResponseSchema.toJsonSchema : ResponseSchema → Json
  | .empty =>
    Json.mkObj [("kind", Json.str "empty")]
  | .json s =>
    Json.mkObj
      [ ("kind", Json.str "json")
      , ("contentType", Json.str "application/json")
      , ("schema", Schema.toJsonSchema s) ]
  | .plainText =>
    Json.mkObj
      [ ("kind", Json.str "plainText")
      , ("contentType", Json.str "text/plain; charset=utf-8")
      , ("schema", Scalar.toJsonSchema .string) ]
  | .withHeader name atom inner =>
    Json.mkObj
      [ ("kind", Json.str "withHeader")
      , ("header", Json.str name)
      , ("schema", Scalar.toTextJsonSchema atom)
      , ("inner", ResponseSchema.toJsonSchema inner) ]
  | .withSetCookie name atom inner =>
    Json.mkObj
      [ ("kind", Json.str "withSetCookie")
      , ("cookie", Json.str name)
      , ("schema", Scalar.toTextJsonSchema atom)
      , ("inner", ResponseSchema.toJsonSchema inner) ]
  | .negotiated jsonSchema =>
    Json.mkObj
      [ ("kind", Json.str "negotiated")
      , ("variants", Json.arr
          #[ Json.mkObj
               [ ("contentType", Json.str "application/json")
               , ("schema", Schema.toJsonSchema jsonSchema) ]
           , Json.mkObj
               [ ("contentType", Json.str "text/plain; charset=utf-8")
               , ("schema", Scalar.toJsonSchema .string) ] ]) ]
  | .custom =>
    Json.mkObj [("kind", Json.str "custom")]
  | .fallible errSchema okSchema =>
    Json.mkObj
      [ ("kind", Json.str "fallible")
      , ("error", Schema.toJsonSchema errSchema)
      , ("ok", ResponseSchema.toJsonSchema okSchema) ]

/-! ## Service JSON manifest export -/

namespace IntrospectInternal

/-- Convert a single `RoutePart` into its `(manifestSection, jsonSpec)` pair, if any. -/
def describeRoutePartJson (part : RoutePart) : Option (String × Json) :=
  match part with
  | .lit _ => none
  | .capture name _ c =>
    some ("pathCaptures", Json.mkObj
      [("name", Json.str name), ("schema", Scalar.toTextJsonSchema c.scalar)])
  | .captureAll name _ c =>
    some ("pathCaptures", Json.mkObj
      [ ("name", Json.str name)
      , ("catchAll", Json.bool true)
      , ("schema", Json.mkObj
          [("type", Json.str "array"), ("items", Scalar.toTextJsonSchema c.scalar)]) ])
  | .queryParam name _ c =>
    some ("queryParams", Json.mkObj
      [ ("name", Json.str name), ("required", Json.bool false)
      , ("schema", Scalar.toTextJsonSchema c.scalar) ])
  | .queryParamReq name _ c =>
    some ("queryParams", Json.mkObj
      [ ("name", Json.str name), ("required", Json.bool true)
      , ("schema", Scalar.toTextJsonSchema c.scalar) ])
  | .queryParams name _ c =>
    some ("queryParams", Json.mkObj
      [ ("name", Json.str name), ("required", Json.bool false), ("multi", Json.bool true)
      , ("schema", Json.mkObj
          [("type", Json.str "array"), ("items", Scalar.toTextJsonSchema c.scalar)]) ])
  | .queryFlag name =>
    some ("queryParams", Json.mkObj
      [ ("name", Json.str name), ("required", Json.bool false), ("flag", Json.bool true)
      , ("schema", Scalar.toJsonSchema .bool) ])
  | .header name _ c =>
    some ("headers", Json.mkObj
      [ ("name", Json.str (normalizeHeaderName name)), ("required", Json.bool false)
      , ("schema", Scalar.toTextJsonSchema c.scalar) ])
  | .headerReq name _ c =>
    some ("headers", Json.mkObj
      [ ("name", Json.str (normalizeHeaderName name)), ("required", Json.bool true)
      , ("schema", Scalar.toTextJsonSchema c.scalar) ])
  | .headers name _ c =>
    some ("headers", Json.mkObj
      [ ("name", Json.str (normalizeHeaderName name)), ("required", Json.bool false)
      , ("multi", Json.bool true)
      , ("schema", Json.mkObj
          [("type", Json.str "array"), ("items", Scalar.toTextJsonSchema c.scalar)]) ])
  | .cookie name _ c =>
    some ("cookies", Json.mkObj
      [ ("name", Json.str name), ("required", Json.bool false)
      , ("schema", Scalar.toTextJsonSchema c.scalar) ])
  | .cookieReq name _ c =>
    some ("cookies", Json.mkObj
      [ ("name", Json.str name), ("required", Json.bool true)
      , ("schema", Scalar.toTextJsonSchema c.scalar) ])
  | .jsonBody _ c =>
    some ("requestBody", Json.mkObj
      [ ("contentType", Json.str "application/json")
      , ("schema", Schema.toJsonSchema c.schema) ])
  | .rawBody ct =>
    some ("requestBody", Json.mkObj
      [ ("contentType", Json.str ct)
      , ("schema", Json.mkObj [("type", Json.str "string"), ("contentMediaType", Json.str ct)]) ])
  | .formBody =>
    some ("requestBody", Json.mkObj
      [ ("contentType", Json.str "application/x-www-form-urlencoded")
      , ("schema", Json.mkObj [("type", Json.str "object")]) ])
  | .multipartBody =>
    some ("requestBody", Json.mkObj
      [ ("contentType", Json.str "multipart/form-data")
      , ("schema", Json.mkObj [("type", Json.str "object")]) ])

end IntrospectInternal

/-- Export a single `Endpoint` as a JSON manifest entry including path captures, query
parameters, headers, cookies, request body schema, and response schema. -/
def Endpoint.toJsonManifest {S_in S_out : Type} (ep : Endpoint S_in S_out) : Json :=
  let entries := ep.parts.filterMap IntrospectInternal.describeRoutePartJson
  let collect (key : String) : Array Json :=
    (entries.filterMap fun (k, v) ↦ if k == key then some v else none).toArray
  let bodyField :=
    match (collect "requestBody")[0]? with
    | none => []
    | some b => [("requestBody", b)]
  let sumField :=
    match ep.summary with
    | none => []
    | some s => [("summary", Json.str s)]
  Json.mkObj
    ([ ("method", Json.str (IntrospectInternal.httpMethodUpper ep.method))
     , ("path", Json.str ep.describe.path)
     , ("status", Json.num ep.status.toCode.toNat)
     , ("pathCaptures", Json.arr (collect "pathCaptures"))
     , ("queryParams", Json.arr (collect "queryParams"))
     , ("headers", Json.arr (collect "headers"))
     , ("cookies", Json.arr (collect "cookies"))
     , ("response", ResponseSchema.toJsonSchema ep.respCodec.describe) ]
     ++ bodyField ++ sumField)

/-- Export a machine-readable JSON service manifest for `api` referencing JSON Schema
Draft 2020-12. -/
def ApiSpec.toJsonManifest {S_in S_out : Type} (title version : String)
    (api : ApiSpec S_in S_out) : Json :=
  Json.mkObj
    [ ("schemaDialect", Json.str "https://json-schema.org/draft/2020-12/schema")
    , ("title", Json.str title)
    , ("version", Json.str version)
    , ("routes", Json.arr (api.endpoints.map Endpoint.toJsonManifest).toArray) ]

/-! ## State-machine graph exporters -/

/-- A labeled edge in a session protocol state-transition diagram. -/
structure StateTransitionEdge where
  /-- Source state label. -/
  fromLabel : String
  /-- Target state label. -/
  toLabel : String
  /-- HTTP method triggering the transition. -/
  method : Std.Http.Method
  /-- Path template triggering the transition. -/
  path : String
  /-- Optional extra edge label (e.g. `"ok"`, `"error"`, or guard note). -/
  label : Option String := none
  /-- Optional token-usage classification (`.borrow`, `.consume`, `.spawn`). -/
  usage : Option TokenUsage := none
  deriving Repr

/-- Format a `TokenUsage` tag for graph edge labels. -/
def formatTokenUsage : TokenUsage → String
  | .borrow => "borrow"
  | .consume => "consume"
  | .spawn => "spawn"

/-- Enumerate `(stateLabel, endpointDoc)` pairs for every active endpoint across the supplied
named sample states. -/
def ApiSpec.activeRoutesFrom {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (states : List (String × S_in)) : List (String × EndpointDoc) :=
  states.flatMap fun (name, s) ↦
    (api.activeEndpoints s).map fun ep ↦ (name, ep.describe)

/-- Escape a string for safe inclusion inside a Graphviz DOT double-quoted label. -/
def escapeDotString (s : String) : String :=
  String.ofList <| s.toList.flatMap fun
    | '\\' => ['\\', '\\']
    | '"' => ['\\', '"']
    | '\n' => ['\\', 'n']
    | '\r' => ['\\', 'r']
    | '\t' => ['\\', 't']
    | '\x00' => []
    | c => [c]

/-- Escape a string for safe inclusion inside a Mermaid `stateDiagram-v2` label or state
description (preventing `#` entity injection, `%%` directives, `;` statement termination,
and HTML/SVG characters). -/
def escapeMermaidLabel (s : String) : String :=
  String.ofList <| s.toList.flatMap fun
    | '#' => "#35;".toList
    | ':' => "#58;".toList
    | ';' => "#59;".toList
    | '%' => "#37;".toList
    | '<' => "#60;".toList
    | '>' => "#62;".toList
    | '"' => "#34;".toList
    | '&' => "#38;".toList
    | '\n' => [' ']
    | '\r' => []
    | c => [c]

namespace IntrospectInternal

/-- Format the label text for a `StateTransitionEdge`. -/
def edgeLabelText (e : StateTransitionEdge) : String :=
  let base := s!"{httpMethodUpper e.method} {e.path}"
  let uPart := match e.usage with
    | none => ""
    | some u => s!" [{formatTokenUsage u}]"
  let lPart := match e.label with
    | none => ""
    | some l => s!" ({l})"
  base ++ uPart ++ lPart

/-- Assign a collision-free synthetic identifier (`s0`, `s1`, ...) to each distinct label. -/
def internMermaidState (table : List (String × String)) (label : String) :
    String × List (String × String) :=
  match table.find? (fun p ↦ p.1 == label) with
  | some (_, id) => (id, table)
  | none =>
    let id := s!"s{table.length}"
    (id, (label, id) :: table)

end IntrospectInternal

/-- Render a list of `StateTransitionEdge`s as a Graphviz DOT `digraph`. -/
def formatDotGraph (graphName : String) (edges : List StateTransitionEdge) : String :=
  let lines := edges.map fun e ↦
    let src := escapeDotString e.fromLabel
    let dst := escapeDotString e.toLabel
    let lbl := escapeDotString (IntrospectInternal.edgeLabelText e)
    s!"  \"{src}\" -> \"{dst}\" [label=\"{lbl}\"];"
  String.intercalate "\n"
    ([s!"digraph \"{escapeDotString graphName}\" \{", "  rankdir=LR;"] ++ lines ++ ["}"])

/-- Render a list of `StateTransitionEdge`s as a Mermaid `stateDiagram-v2` diagram using
collision-free synthetic state IDs (`s0`, `s1`, ...) so arbitrary labels (including punctuation,
empty strings, and Mermaid keywords) never collide or break syntax. -/
def formatMermaidGraph (edges : List StateTransitionEdge) : String :=
  let (revEdges, table) :=
    edges.foldl (init := (([] : List (String × String × String)), ([] : List (String × String))))
      fun (accE, tbl) e ↦
        let (srcId, tbl) := IntrospectInternal.internMermaidState tbl e.fromLabel
        let (dstId, tbl) := IntrospectInternal.internMermaidState tbl e.toLabel
        ((srcId, dstId, escapeMermaidLabel (IntrospectInternal.edgeLabelText e)) :: accE, tbl)
  let nodeDecls := table.reverse.map fun (lbl, id) ↦
    let safeLbl := if lbl.isEmpty then "(empty)" else escapeMermaidLabel lbl
    s!"  state \"{safeLbl}\" as {id}"
  let edgeDecls := revEdges.reverse.map fun (srcId, dstId, lbl) ↦
    s!"  {srcId} --> {dstId} : {lbl}"
  String.intercalate "\n" (["stateDiagram-v2"] ++ nodeDecls ++ edgeDecls)

end PolyFunServer.Api
