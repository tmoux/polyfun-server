module

public import PolyFunServer.Api.Compile

/-!
# Static API introspection, JSON Schema export, and state-graph rendering

Opt-in module (excluded from the `PolyFunServer.Api` umbrella) providing machine- and
human-readable exports derived directly from `ApiSpec`, `Endpoint`, `RoutePart`,
`ResponseSchema`, and `PolyFunServer.Schema`:

* Route-table pretty-printing (`EndpointDoc.formatRow`, `ApiSpec.formatRouteTable`).
* Draft 2020-12 JSON Schema export (`Scalar.toJsonSchema`, `Scalar.toTextJsonSchema`,
  `RecSchema.toJsonSchema`, `Schema.toJsonSchema`, `ResponseSchema.toJsonSchema`) parameterized
  by `JsonEncodingOptions` (defaulting to `{}`).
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

/-- Collapse CR/LF in single-line table text into spaces. -/
def singleLine (s : String) : String :=
  String.ofList <| s.toList.flatMap fun
    | '\r' => []
    | '\n' => [' ']
    | c => [c]

/-- Construct a JSON Schema array descriptor. -/
def mkArraySchema (elem : Json) : Json :=
  Json.mkObj [("type", Json.str "array"), ("items", elem)]

/-- Construct a JSON Schema string-keyed dictionary descriptor. -/
def mkDictSchema (val : Json) : Json :=
  Json.mkObj [("type", Json.str "object"), ("additionalProperties", val)]

/-- Construct a closed JSON Schema object descriptor with required properties. -/
def mkObjectSchema (props : List (String × Json)) (req : List String) : Json :=
  Json.mkObj
    [ ("type", Json.str "object")
    , ("properties", Json.mkObj props)
    , ("required", Json.arr (req.map Json.str).toArray)
    , ("additionalProperties", Json.bool false) ]

/-- Construct a `oneOf` JSON Schema union descriptor (`false` when empty). -/
def mkOneOfSchema : List Json → Json
  | [] => Json.bool false
  | branches => Json.mkObj [("oneOf", Json.arr branches.toArray)]

/-- Construct a nullable JSON Schema `anyOf: [{"type": "null"}, branch]`. -/
def mkNullableSchema (branch : Json) : Json :=
  Json.mkObj [("anyOf", Json.arr #[Json.mkObj [("type", Json.str "null")], branch])]

/-- Attach an optional `"description"` field to a JSON Schema object, wrapping non-objects in
`allOf` when `wrapNonObj` is `true`. -/
def withDesc (desc? : Option String) (base : Json) (wrapNonObj : Bool := false) : Json :=
  match desc?, base with
  | some d, .obj kvs => Json.mkObj (kvs.toList ++ [("description", Json.str d)])
  | some d, _ =>
    if wrapNonObj then Json.mkObj [("allOf", Json.arr #[base]), ("description", Json.str d)]
    else base
  | none, _ => base

/-- Construct an adjacently tagged union branch `{tagField: {"const": tag}, valField: schema}`. -/
def mkAdjacentTaggedBranch (tagField valField tag : String) (valSchema : Json)
    (desc? : Option String := none) : Json :=
  withDesc desc? <| mkObjectSchema
    [(tagField, Json.mkObj [("const", Json.str tag)]), (valField, valSchema)]
    [tagField, valField]

/-- Construct an externally tagged union branch `{tag: schema}`. -/
def mkExternalTaggedBranch (tag : String) (valSchema : Json)
    (desc? : Option String := none) : Json :=
  withDesc desc? <| mkObjectSchema [(tag, valSchema)] [tag]

/-- Construct an internally tagged union branch matching `Entries.encodeTaggedWith` for `.internal`.
Record variants merge `tagField` into their object schema; all other variants fall back to
`{tagField: {"const": tag}, "value": rawSchema}`. -/
def mkInternalTaggedBranch (tagField tag : String) (inner : Schema) (rawSchema : Json)
    (desc? : Option String := none) : Json :=
  let tagEntry := (tagField, Json.mkObj [("const", Json.str tag)])
  match inner.unwrapNamed, rawSchema with
  | .record _, .obj kvs =>
    match kvs.get? "properties", kvs.get? "required" with
    | some (.obj props), some (.arr req) =>
      let mergedProps := Json.mkObj (props.toList ++ [tagEntry])
      let mergedReq := Json.arr (#[Json.str tagField] ++ req)
      let rest := kvs.toList.filter fun p : String × Json ↦
        p.1 != "properties" && p.1 != "required"
      withDesc desc? <|
        Json.mkObj (rest ++ [("properties", mergedProps), ("required", mergedReq)])
    | _, _ => mkAdjacentTaggedBranch tagField "value" tag rawSchema desc?
  | _, _ => mkAdjacentTaggedBranch tagField "value" tag rawSchema desc?

/-- Build a single tagged-union `oneOf` branch honoring `tagStyle`. -/
def mkTaggedBranch (tagStyle : TagStyle) (tag : String) (inner : Schema) (rawSchema : Json)
    (desc? : Option String := none) : Json :=
  match tagStyle with
  | .adjacent tf vf => mkAdjacentTaggedBranch tf vf tag rawSchema desc?
  | .external => mkExternalTaggedBranch tag rawSchema desc?
  | .internal tf => mkInternalTaggedBranch tf tag inner rawSchema desc?

/-- Convert `(name, jsonSchema)` pairs into JSON Schema `(properties, required)`. -/
def mkRecordProps (fields : List (String × Json)) : List (String × Json) × List String :=
  (fields, fields.map Prod.fst)

end IntrospectInternal

/-! ## Route-table pretty-printing -/

/-- Render a single `EndpointDoc` as an aligned route-table row. -/
def EndpointDoc.formatRow (doc : EndpointDoc) (methodWidth : Nat := 7)
    (pathWidth : Nat := 32) : String :=
  let m := IntrospectInternal.padRight (toString doc.method).toUpper methodWidth
  let base := s!"{m} {IntrospectInternal.padRight doc.path pathWidth} {doc.status.toCode}"
  let extras :=
    (if doc.queryParams.isEmpty then []
      else [s!"query=[{String.intercalate "," doc.queryParams}]"]) ++
    (if doc.headers.isEmpty then []
      else [s!"headers=[{String.intercalate "," doc.headers}]"]) ++
    (if doc.cookies.isEmpty then []
      else [s!"cookies=[{String.intercalate "," doc.cookies}]"]) ++
    (if doc.hasBody then ["body"] else [])
  let metaPart := if extras.isEmpty then "" else "  " ++ String.intercalate " " extras
  let sumPart := match doc.summary with
    | none => ""
    | some s => s!"  -- {IntrospectInternal.singleLine s}"
  base ++ metaPart ++ sumPart

/-- Render an aligned multi-line route table for every endpoint in `api`. -/
def ApiSpec.formatRouteTable {S_in S_out : Type} (api : ApiSpec S_in S_out) : String :=
  let docs := api.describe
  let mW := docs.foldl (init := 6) fun acc d ↦ max acc (toString d.method).toUpper.length
  let pW := docs.foldl (init := 4) fun acc d ↦ max acc d.path.length
  let header :=
    s!"{IntrospectInternal.padRight "METHOD" mW} {IntrospectInternal.padRight "PATH" pW} STATUS"
  String.intercalate "\n" (header :: docs.map (·.formatRow mW pW))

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

/-- Escape a single RFC 6901 JSON Pointer reference token and percent-encode URI-fragment
reserved characters so `$ref` / `$id` strings remain valid inside Draft 2020-12 URIs. -/
def escapeJsonPointerUri (s : String) : String :=
  let pct (b : UInt8) : String :=
    String.ofList ['%', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]
  let escChar (c : Char) : String :=
    match c with
    | '~' => "~0"
    | '/' => "~1"
    | '%' | '#' | '?' | ' ' | '"' | '<' | '>' | '[' | ']' | '\\'
    | '^' | '`' | '{' | '|' | '}' =>
      String.join (c.toString.toUTF8.data.toList.map pct)
    | _ =>
      if c.toNat < 0x20 || c.toNat == 0x7f || c.toNat > 0x7f then
        String.join (c.toString.toUTF8.data.toList.map pct)
      else c.toString
  String.join (s.toList.map escChar)

/-- Export a `PolyFunServer.Schema.RecSchema` to Draft 2020-12 JSON Schema, rendering
`.any` as `true`, `.ref name` as `{"$ref": "#/$defs/<escaped>"}`, and `.recDef root defs`
with a self-contained `$id: "urn:polyfun:rec:<escaped>"` (assumed unique per document) and
local `$defs` table. Assumes `RecSchema.WF`; `.option` emits bare `anyOf: [null, inner]`
without wrapping nullable inner types in `{"some": ...}`. -/
def RecSchema.toJsonSchema : RecSchema → Json
  | .any => Json.bool true
  | .scalar s => Scalar.toJsonSchema s
  | .option inner => IntrospectInternal.mkNullableSchema (RecSchema.toJsonSchema inner)
  | .array elem => IntrospectInternal.mkArraySchema (RecSchema.toJsonSchema elem)
  | .dict val => IntrospectInternal.mkDictSchema (RecSchema.toJsonSchema val)
  | .record fields =>
    let (props, req) := IntrospectInternal.mkRecordProps
      (fields.attach.map fun ⟨(n, s), h⟩ ↦
        have : sizeOf s < sizeOf fields := by
          have := List.sizeOf_lt_of_mem h; simp at this; omega
        (n, RecSchema.toJsonSchema s))
    IntrospectInternal.mkObjectSchema props req
  | .tagged vars =>
    IntrospectInternal.mkOneOfSchema <| vars.attach.map fun ⟨(tag, s), h⟩ ↦
      have : sizeOf s < sizeOf vars := by
        have := List.sizeOf_lt_of_mem h; simp at this; omega
      IntrospectInternal.mkAdjacentTaggedBranch "tag" "value" tag (RecSchema.toJsonSchema s)
  | .ref name => Json.mkObj [("$ref", Json.str s!"#/$defs/{escapeJsonPointerUri name}")]
  | .recDef root defs =>
    let esc := escapeJsonPointerUri root
    let entries := defs.attach.map fun ⟨(n, s), h⟩ ↦
      have : sizeOf s < sizeOf defs := by
        have := List.sizeOf_lt_of_mem h; simp at this; omega
      (n, RecSchema.toJsonSchema s)
    Json.mkObj
      [ ("$id", Json.str s!"urn:polyfun:rec:{esc}")
      , ("$ref", Json.str s!"#/$defs/{esc}")
      , ("$defs", Json.mkObj entries) ]

namespace IntrospectInternal

/-- Convert an `Entries` spine into a flat list of `(name, doc?, schema)` triples. -/
def entriesToList : Entries → List (String × Option String × Schema)
  | .nil => []
  | .cons n d s rest => (n, d, s) :: entriesToList rest

/-- Every schema element returned by `entriesToList` is strictly smaller than its parent spine. -/
theorem sizeOf_lt_of_mem_entriesToList :
    ∀ {es : Entries} {x : String × Option String × Schema},
      x ∈ entriesToList es → sizeOf x.2.2 < sizeOf es
  | .cons _ _ s rest, x, h => by
    simp only [entriesToList, List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · have := sizeOf_lt_of_mem_entriesToList h; simp; omega

end IntrospectInternal

/-- Export a `PolyFunServer.Schema.Schema` to Draft 2020-12 JSON Schema, matching the wire
encoding rules of `JsonCodec` under `opts` (default `{}`). Uninhabited `.tagged .nil` exports
as `false`. Assumes `Schema.WFFor opts` for distinct field/tag names. Note:
`additionalProperties: false` is encode-exact (`decodeJsonWith` ignores unknown keys on
`.record`, wrapped `.option`, `.adjacent`, and `.internal`, while `.external` rejects them). -/
def Schema.toJsonSchema (s : Schema) (opts : JsonEncodingOptions := {}) : Json :=
  match s with
  | .scalar sc => Scalar.toJsonSchema sc
  | .option inner =>
    let innerJs := Schema.toJsonSchema inner opts
    let someBranch :=
      if opts.optionStyle.wraps inner then
        IntrospectInternal.mkObjectSchema [("some", innerJs)] ["some"]
      else innerJs
    IntrospectInternal.mkNullableSchema someBranch
  | .array elem => IntrospectInternal.mkArraySchema (Schema.toJsonSchema elem opts)
  | .dict val => IntrospectInternal.mkDictSchema (Schema.toJsonSchema val opts)
  | .record fields =>
    let (props, req) := IntrospectInternal.mkRecordProps <|
      (IntrospectInternal.entriesToList fields).attach.map fun ⟨(n, doc?, sc), h⟩ ↦
        have : sizeOf sc < sizeOf fields := IntrospectInternal.sizeOf_lt_of_mem_entriesToList h
        (n, IntrospectInternal.withDesc doc? (Schema.toJsonSchema sc opts) (wrapNonObj := true))
    IntrospectInternal.mkObjectSchema props req
  | .tagged vars =>
    IntrospectInternal.mkOneOfSchema <|
      (IntrospectInternal.entriesToList vars).attach.map fun ⟨(tag, doc?, sc), h⟩ ↦
        have : sizeOf sc < sizeOf vars := IntrospectInternal.sizeOf_lt_of_mem_entriesToList h
        IntrospectInternal.mkTaggedBranch opts.tagStyle tag sc (Schema.toJsonSchema sc opts) doc?
  | .dynamic recSchema => RecSchema.toJsonSchema recSchema
  | .named name doc? inner =>
    let base := match Schema.toJsonSchema inner opts with
      | .obj kvs => kvs.toList
      | other => [("allOf", Json.arr #[other])]
    let descField := doc?.toList.map fun d ↦ ("description", Json.str d)
    Json.mkObj (base ++ [("title", Json.str name)] ++ descField)

/-- Export a `ResponseSchema` descriptor to a structured JSON object under `opts`. -/
def ResponseSchema.toJsonSchema (rs : ResponseSchema) (opts : JsonEncodingOptions := {}) : Json :=
  match rs with
  | .empty => Json.mkObj [("kind", Json.str "empty")]
  | .json s =>
    Json.mkObj
      [ ("kind", Json.str "json"), ("contentType", Json.str "application/json")
      , ("schema", Schema.toJsonSchema s opts) ]
  | .plainText =>
    Json.mkObj
      [ ("kind", Json.str "plainText"), ("contentType", Json.str "text/plain; charset=utf-8")
      , ("schema", Scalar.toJsonSchema .string) ]
  | .withHeader name atom inner =>
    Json.mkObj
      [ ("kind", Json.str "withHeader"), ("header", Json.str name)
      , ("schema", Scalar.toTextJsonSchema atom)
      , ("inner", ResponseSchema.toJsonSchema inner opts) ]
  | .withSetCookie name atom inner =>
    Json.mkObj
      [ ("kind", Json.str "withSetCookie"), ("cookie", Json.str name)
      , ("schema", Scalar.toTextJsonSchema atom)
      , ("inner", ResponseSchema.toJsonSchema inner opts) ]
  | .negotiated jsonSchema =>
    Json.mkObj
      [ ("kind", Json.str "negotiated")
      , ("variants", Json.arr
          #[ Json.mkObj
               [ ("contentType", Json.str "application/json")
               , ("schema", Schema.toJsonSchema jsonSchema opts) ]
           , Json.mkObj
               [ ("contentType", Json.str "text/plain; charset=utf-8")
               , ("schema", Scalar.toJsonSchema .string) ] ]) ]
  | .fallible errSchema okSchema =>
    Json.mkObj
      [ ("kind", Json.str "fallible"), ("error", Schema.toJsonSchema errSchema opts)
      , ("ok", ResponseSchema.toJsonSchema okSchema opts) ]

/-! ## Service JSON manifest export -/

namespace IntrospectInternal

/-- Build a JSON parameter entry for a path, query, header, or cookie extractor. -/
def paramEntry (sectionName name : String) (req : Bool) (schema : Json)
    (extra : List (String × Json) := []) : Option (String × Json) :=
  some (sectionName, Json.mkObj
    ([("name", Json.str name), ("required", Json.bool req)] ++ extra ++ [("schema", schema)]))

/-- Build a JSON request-body entry. -/
def bodyEntry (ct : String) (schema : Json) : Option (String × Json) :=
  some ("requestBody", Json.mkObj [("contentType", Json.str ct), ("schema", schema)])

/-- Convert a single `RoutePart` into its `(manifestSection, jsonSpec)` pair, if any. -/
def describeRoutePartJson (part : RoutePart) (opts : JsonEncodingOptions := {}) :
    Option (String × Json) :=
  match part.doc with
  | .lit _ => none
  | .capture name atom =>
    some ("pathCaptures", Json.mkObj
      [("name", Json.str name), ("schema", Scalar.toTextJsonSchema atom)])
  | .captureAll name atom =>
    some ("pathCaptures", Json.mkObj
      [ ("name", Json.str name), ("catchAll", Json.bool true)
      , ("schema", mkArraySchema (Scalar.toTextJsonSchema atom)) ])
  | .query name req mul flg atom =>
    if flg then
      paramEntry "queryParams" name false (Scalar.toJsonSchema .bool) [("flag", Json.bool true)]
    else if mul then
      paramEntry "queryParams" name req (mkArraySchema (Scalar.toTextJsonSchema atom))
        [("multi", Json.bool true)]
    else paramEntry "queryParams" name req (Scalar.toTextJsonSchema atom)
  | .header name req mul atom =>
    let hn := normalizeHeaderName name
    if mul then
      paramEntry "headers" hn req (mkArraySchema (Scalar.toTextJsonSchema atom))
        [("multi", Json.bool true)]
    else paramEntry "headers" hn req (Scalar.toTextJsonSchema atom)
  | .cookie name req atom =>
    paramEntry "cookies" name req (Scalar.toTextJsonSchema atom)
  | .jsonBody schema => bodyEntry "application/json" (Schema.toJsonSchema schema opts)
  | .rawBody ct =>
    bodyEntry ct (Json.mkObj [("type", Json.str "string"), ("contentMediaType", Json.str ct)])
  | .formBody =>
    bodyEntry "application/x-www-form-urlencoded" (Json.mkObj [("type", Json.str "object")])
  | .multipartBody => bodyEntry "multipart/form-data" (Json.mkObj [("type", Json.str "object")])

/-- Build the JSON manifest object for a single endpoint or mounted endpoint. -/
def buildRouteManifest (method : Std.Http.Method) (parts : List RoutePart)
    (status : Std.Http.Status) (resp : ResponseSchema) (summary : Option String)
    (opts : JsonEncodingOptions := {}) : Json :=
  let entries := parts.filterMap (describeRoutePartJson · opts)
  let collect (key : String) : Array Json :=
    (entries.filterMap fun (k, v) ↦ if k == key then some v else none).toArray
  let bodyField := (collect "requestBody")[0]?.toList.map fun b ↦ ("requestBody", b)
  let sumField := summary.toList.map fun s ↦ ("summary", Json.str s)
  Json.mkObj
    ([ ("method", Json.str (toString method).toUpper)
     , ("path", Json.str (formatPathTemplate (RequestSpec.pathPattern parts)))
     , ("status", Json.num status.toCode.toNat)
     , ("pathCaptures", Json.arr (collect "pathCaptures"))
     , ("queryParams", Json.arr (collect "queryParams"))
     , ("headers", Json.arr (collect "headers"))
     , ("cookies", Json.arr (collect "cookies"))
     , ("response", ResponseSchema.toJsonSchema resp opts) ]
     ++ bodyField ++ sumField)

end IntrospectInternal

/-- Export a single `Endpoint` as a JSON manifest entry under `opts`. -/
def Endpoint.toJsonManifest {S_in S_out : Type} (ep : Endpoint S_in S_out)
    (opts : JsonEncodingOptions := {}) : Json :=
  IntrospectInternal.buildRouteManifest ep.method ep.parts ep.status ep.respSchema ep.summary opts

/-- Export a `MountedEndpoint` (including accumulated prefixes) as a JSON manifest entry. -/
def MountedEndpoint.toJsonManifest {S_in S_out : Type} (m : MountedEndpoint S_in S_out)
    (opts : JsonEncodingOptions := {}) : Json :=
  IntrospectInternal.buildRouteManifest m.ep.method m.parts m.ep.status m.ep.respSchema
    m.ep.summary opts

/-- Export a machine-readable JSON service manifest for `api` referencing JSON Schema
Draft 2020-12. -/
def ApiSpec.toJsonManifest {S_in S_out : Type} (title version : String)
    (api : ApiSpec S_in S_out) (opts : JsonEncodingOptions := {}) : Json :=
  Json.mkObj
    [ ("schemaDialect", Json.str "https://json-schema.org/draft/2020-12/schema")
    , ("title", Json.str title)
    , ("version", Json.str version)
    , ("routes", Json.arr (api.endpoints.map (MountedEndpoint.toJsonManifest · opts)).toArray) ]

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
description. -/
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
  let base := s!"{(toString e.method).toUpper} {e.path}"
  let uPart := match e.usage with | none => "" | some u => s!" [{formatTokenUsage u}]"
  let lPart := match e.label with | none => "" | some l => s!" ({l})"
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
collision-free synthetic state IDs (`s0`, `s1`, ...). -/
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
