module

public import PolyFunServer.Api.Verify

/-!
# Static API introspection, JSON Schema export, and state-graph rendering

Opt-in module (excluded from the `PolyFunServer.Api` umbrella) providing machine- and
human-readable exports derived directly from `ApiSpec`, `Endpoint`, `RoutePart`,
`ResponseSchema`, and `PolyFunServer.Schema`:

* Route-table pretty-printing (`EndpointDoc.formatRow`, `ApiSpec.formatRouteTable`).
* Draft 2020-12 JSON Schema export (`Scalar.toJsonSchema`, `Scalar.toTextJsonSchema`,
  `RecSchema.toJsonSchema`, `Schema.toJsonSchema`, `ResponseSchema.toJsonSchema`) parameterized
  by `JsonEncodingOptions` (defaulting to `{}`).
* OpenAPI 3.1.0 document export (`ApiSpec.toOpenApi`, `VerifiedService.toOpenApi`,
  `VerifiedServiceGroup.toOpenApi`).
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

/-- Construct an adjacently tagged union branch `{tagField: {"const": tag}, valField: schema}`.
When `tagField == valField`, preserves both constraints via `allOf` with a single `required` key. -/
def mkAdjacentTaggedBranch (tagField valField tag : String) (valSchema : Json)
    (desc? : Option String := none) : Json :=
  if tagField == valField then
    withDesc desc? <| mkObjectSchema
      [(tagField, Json.mkObj [("allOf", Json.arr #[Json.mkObj [("const", Json.str tag)],
        valSchema])])]
      [tagField]
  else
    withDesc desc? <| mkObjectSchema
      [(tagField, Json.mkObj [("const", Json.str tag)]), (valField, valSchema)]
      [tagField, valField]

/-- Construct an externally tagged union branch `{tag: schema}`. -/
def mkExternalTaggedBranch (tag : String) (valSchema : Json)
    (desc? : Option String := none) : Json :=
  withDesc desc? <| mkObjectSchema [(tag, valSchema)] [tag]

/-- Merge `tagField: {"const": tag}` into a record JSON Schema object when possible. -/
def mergeInternalTagRecord (tagField tag : String) (rawSchema : Json)
    (desc? : Option String := none) : Option Json :=
  match rawSchema with
  | .obj kvs =>
    match kvs.get? "properties", kvs.get? "required" with
    | some (.obj props), some (.arr req) =>
      let tagEntry := (tagField, Json.mkObj [("const", Json.str tag)])
      let rest := kvs.toList.filter fun p : String × Json ↦
        p.1 != "properties" && p.1 != "required"
      some <| withDesc desc? <|
        Json.mkObj (rest ++
          [ ("properties", Json.mkObj (props.toList ++ [tagEntry]))
          , ("required", Json.arr (#[Json.str tagField] ++ req)) ])
    | _, _ => none
  | _ => none

/-- Construct an internally tagged union branch matching `Entries.encodeTaggedWith` for `.internal`.
Record variants merge `tagField` into their object schema; all other variants fall back to
`{tagField: {"const": tag}, "value": rawSchema}`. -/
def mkInternalTaggedBranch (tagField tag : String) (inner : Schema) (rawSchema : Json)
    (desc? : Option String := none) : Json :=
  match inner.unwrapNamed with
  | .record _ =>
    (mergeInternalTagRecord tagField tag rawSchema desc?).getD
      (mkAdjacentTaggedBranch tagField "value" tag rawSchema desc?)
  | _ => mkAdjacentTaggedBranch tagField "value" tag rawSchema desc?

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

/-- Parse an exact integer `Json.num` (`exponent = 0`). -/
def jsonInt? : Json → Option Int
  | .num n => if n.exponent == 0 then some n.mantissa else none
  | _ => none

/-- Merge a numeric bound into `kvs` using `combine`, avoiding silent weakening. -/
def mergeBound (key : String) (val : Int) (combine : Int → Int → Int)
    (kvs : List (String × Json)) : List (String × Json) :=
  match kvs.find? (·.1 == key) |>.bind (jsonInt? ·.2) with
  | some prev => kvs.map fun (k, v) ↦ if k == key then (k, Json.num (combine prev val)) else (k, v)
  | none => kvs ++ [(key, Json.num val)]

/-- Append non-empty `ScalarConstraints` keywords without weakening inner bounds or patterns. -/
def applyScalarConstraints (c : ScalarConstraints) (base : Json) : Json :=
  if c.isEmpty then base
  else
    let (kvs0, extraAllOf) : List (String × Json) × List Json := match base with
      | .obj m => (m.toList, [])
      | other => ([], [other])
    let kvs := match c.minLength? with
      | some n => mergeBound "minLength" n max kvs0 | none => kvs0
    let kvs := match c.maxLength? with
      | some n => mergeBound "maxLength" n min kvs | none => kvs
    let kvs := match c.minimum? with
      | some n => mergeBound "minimum" n max kvs | none => kvs
    let kvs := match c.maximum? with
      | some n => mergeBound "maximum" n min kvs | none => kvs
    let (kvs, extraAllOf) := match c.pattern? with
      | none => (kvs, extraAllOf)
      | some p =>
        match kvs.find? fun p : String × Json ↦ p.1 == "pattern" with
        | some (_, .str prev) =>
          if prev == p then (kvs, extraAllOf)
          else (kvs, extraAllOf ++ [Json.mkObj [("pattern", Json.str p)]])
        | _ => (kvs ++ [("pattern", Json.str p)], extraAllOf)
    if extraAllOf.isEmpty then Json.mkObj kvs
    else
      let existing := match kvs.find? fun p : String × Json ↦ p.1 == "allOf" with
        | some (_, .arr arr) => arr.toList | _ => []
      let rest := kvs.filter fun p : String × Json ↦ p.1 != "allOf"
      Json.mkObj (rest ++ [("allOf", Json.arr (existing ++ extraAllOf).toArray)])

/-- Build a single `RecSchema` tagged-union `oneOf` branch honoring `tagStyle`. -/
def mkRecTaggedBranch (tagStyle : TagStyle) (tag : String) (inner : RecSchema)
    (rawSchema : Json) : Json :=
  match tagStyle with
  | .adjacent tf vf => mkAdjacentTaggedBranch tf vf tag rawSchema
  | .external => mkExternalTaggedBranch tag rawSchema
  | .internal tf =>
    match inner with
    | .record fs =>
      if fs.any (·.1 == tf) then mkAdjacentTaggedBranch tf "value" tag rawSchema
      else (mergeInternalTagRecord tf tag rawSchema).getD
        (mkAdjacentTaggedBranch tf "value" tag rawSchema)
    | _ => mkAdjacentTaggedBranch tf "value" tag rawSchema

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

/-- Export a `Scalar` descriptor to its JSON wire JSON Schema representation, applying any
optional `ScalarConstraints` without weakening base bounds or patterns. -/
def Scalar.toJsonSchema (s : Scalar) (c : ScalarConstraints := {}) : Json :=
  let base := match s with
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
  IntrospectInternal.applyScalarConstraints c base

/-- Export a `Scalar` descriptor as used in text positions (path captures, query parameters,
and headers), where `.unit` encodes to the empty string `""`. -/
def Scalar.toTextJsonSchema (s : Scalar) (c : ScalarConstraints := {}) : Json :=
  match s with
  | .unit => IntrospectInternal.applyScalarConstraints c
      (Json.mkObj [("type", Json.str "string"), ("const", Json.str "")])
  | s => Scalar.toJsonSchema s c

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

/-- Export a `PolyFunServer.Schema.RecSchema` to Draft 2020-12 JSON Schema, honoring `opts`
for tagged unions (`tagStyle`) and optional values (`optionStyle`). Assumes `RecSchema.WF`. -/
def RecSchema.toJsonSchema (r : RecSchema) (opts : JsonEncodingOptions := {}) : Json :=
  match r with
  | .any => Json.bool true
  | .scalar s c => Scalar.toJsonSchema s c
  | .option inner =>
    let innerJs := RecSchema.toJsonSchema inner opts
    let wraps := match opts.optionStyle with
      | .wrapped => true
      | .nullable => inner.canBeNull
    let someBranch :=
      if wraps then IntrospectInternal.mkObjectSchema [("some", innerJs)] ["some"]
      else innerJs
    IntrospectInternal.mkNullableSchema someBranch
  | .array elem => IntrospectInternal.mkArraySchema (RecSchema.toJsonSchema elem opts)
  | .dict val => IntrospectInternal.mkDictSchema (RecSchema.toJsonSchema val opts)
  | .record fields =>
    let (props, req) := IntrospectInternal.mkRecordProps
      (fields.attach.map fun ⟨(n, s), h⟩ ↦
        have : sizeOf s < sizeOf fields := by
          have := List.sizeOf_lt_of_mem h; simp at this; omega
        (n, RecSchema.toJsonSchema s opts))
    IntrospectInternal.mkObjectSchema props req
  | .tagged vars =>
    IntrospectInternal.mkOneOfSchema <| vars.attach.map fun ⟨(tag, s), h⟩ ↦
      have : sizeOf s < sizeOf vars := by
        have := List.sizeOf_lt_of_mem h; simp at this; omega
      IntrospectInternal.mkRecTaggedBranch opts.tagStyle tag s (RecSchema.toJsonSchema s opts)
  | .ref name => Json.mkObj [("$ref", Json.str s!"#/$defs/{escapeJsonPointerUri name}")]
  | .recDef root defs =>
    let esc := escapeJsonPointerUri root
    let entries := defs.attach.map fun ⟨(n, s), h⟩ ↦
      have : sizeOf s < sizeOf defs := by
        have := List.sizeOf_lt_of_mem h; simp at this; omega
      (n, RecSchema.toJsonSchema s opts)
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
  | .dynamic recSchema => RecSchema.toJsonSchema recSchema opts
  | .named name doc? inner constraints =>
    let innerJs := Schema.toJsonSchema inner opts
    if name.isEmpty && doc?.isNone && constraints.isEmpty then innerJs
    else
      let base := IntrospectInternal.applyScalarConstraints constraints innerJs
      let fields :=
        (match base with | .obj kvs => kvs.toList | other => [("allOf", Json.arr #[other])]) ++
        (if name.isEmpty then [] else [("title", Json.str name)]) ++
        doc?.toList.map fun d ↦ ("description", Json.str d)
      Json.mkObj fields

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
  | .withHeader name atom inner constraints =>
    Json.mkObj
      [ ("kind", Json.str "withHeader"), ("header", Json.str name)
      , ("schema", Scalar.toTextJsonSchema atom constraints)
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

/-! ## OpenAPI 3.1.0 export -/

/-- OpenAPI 3.1.0 security scheme descriptor for session-authenticated services. -/
inductive OpenApiSecurity : Type where
  /-- Emit no `securitySchemes`. -/
  | none
  /-- HTTP Bearer authentication (`type: "http", scheme: "bearer"`). -/
  | bearer (schemeName : String := "bearerAuth")
  /-- HTTP Cookie authentication (`type: "apiKey", in: "cookie"`). -/
  | cookie (cookieName : String := "session") (schemeName : String := "cookieAuth")
  deriving DecidableEq, Repr

/-- Format a static `PathSeg` list as an OpenAPI 3.1 path template (e.g. `"/items/{id}"`). -/
def formatOpenApiPath (segs : List PathSeg) : String :=
  "/" ++ String.intercalate "/" (segs.map fun
    | .lit s => s
    | .capture name => "{" ++ name ++ "}"
    | .captureAll name => "{" ++ name ++ "}")

namespace IntrospectInternal

/-- Return the OpenAPI security scheme name, if enabled. -/
def securitySchemeName? : OpenApiSecurity → Option String
  | .none => none
  | .bearer schemeName => some schemeName
  | .cookie _ schemeName => some schemeName

/-- Render an OpenAPI `components.securitySchemes` entry, if enabled. -/
def securitySchemeEntry? : OpenApiSecurity → Option (String × Json)
  | .none => none
  | .bearer schemeName =>
    some (schemeName, Json.mkObj [("type", Json.str "http"), ("scheme", Json.str "bearer")])
  | .cookie cookieName schemeName =>
    some (schemeName, Json.mkObj
      [ ("type", Json.str "apiKey")
      , ("in", Json.str "cookie")
      , ("name", Json.str cookieName) ])

/-- Convert a `ParamLoc` to its OpenAPI `"in"` value. -/
def paramLocStr : ParamLoc → String
  | .path => "path"
  | .query => "query"
  | .header => "header"

/-- Build an OpenAPI 3.1 parameter object from open `PartParamMeta`, preserving constraints. -/
def openApiParam (p : PartParamMeta) : Json :=
  let baseSchema :=
    if p.flag then Scalar.toJsonSchema .bool
    else if p.multi then mkArraySchema (Scalar.toTextJsonSchema p.atom p.constraints)
    else Scalar.toTextJsonSchema p.atom p.constraints
  let req := p.loc == .path || (p.required && !p.flag)
  let desc := if p.catchAll then [("description", Json.str "Catch-all path segments")] else []
  Json.mkObj <|
    [ ("name", Json.str p.name)
    , ("in", Json.str (paramLocStr p.loc))
    , ("required", Json.bool req)
    , ("schema", baseSchema) ] ++ desc

/-- Build an OpenAPI 3.1 `requestBody` object from open `PartBodyMeta`. -/
def openApiRequestBody (b : PartBodyMeta) (opts : JsonEncodingOptions := {}) : Json :=
  let schema := match b.schema? with
    | some s => Schema.toJsonSchema s opts
    | none =>
      if b.isBinary then
        Json.mkObj [("type", Json.str "string"), ("contentMediaType", Json.str b.contentType)]
      else Json.mkObj [("type", Json.str "object")]
  Json.mkObj
    [ ("required", Json.bool b.required)
    , ("content", Json.mkObj [(b.contentType, Json.mkObj [("schema", schema)])]) ]

/-- Peel response headers and error schemas into OpenAPI 3.1 response fields. -/
def openApiRespParts (rs : ResponseSchema) (opts : JsonEncodingOptions := {}) :
    List (String × Json) × Option Json × List Json :=
  match rs with
  | .empty => ([], none, [])
  | .json s =>
    ([], some (Json.mkObj [("application/json",
      Json.mkObj [("schema", Schema.toJsonSchema s opts)])]), [])
  | .plainText =>
    ([], some (Json.mkObj [("text/plain; charset=utf-8",
      Json.mkObj [("schema", Scalar.toJsonSchema .string)])]), [])
  | .withHeader name atom inner c =>
    let (hdrs, content?, errs) := openApiRespParts inner opts
    let hdrs' := if hdrs.any (·.1 == name) then hdrs
      else (name, Json.mkObj [("schema", Scalar.toTextJsonSchema atom c)]) :: hdrs
    (hdrs', content?, errs)
  | .negotiated js =>
    ([], some (Json.mkObj
      [ ("application/json", Json.mkObj [("schema", Schema.toJsonSchema js opts)])
      , ("text/plain; charset=utf-8", Json.mkObj [("schema", Scalar.toJsonSchema .string)]) ]),
      [])
  | .fallible errS okS =>
    let (hdrs, content?, errs) := openApiRespParts okS opts
    (hdrs, content?, Schema.toJsonSchema errS opts :: errs)

/-- Build the OpenAPI 3.1 `responses` object for an endpoint. -/
def openApiResponses (status : Std.Http.Status) (resp : ResponseSchema)
    (opts : JsonEncodingOptions := {}) : Json :=
  let (hdrs, content?, errs) := openApiRespParts resp opts
  let okFields := [("description", Json.str s!"HTTP {status.toCode}")] ++
    (if hdrs.isEmpty then [] else [("headers", Json.mkObj hdrs)]) ++
    content?.toList.map fun c ↦ ("content", c)
  let errEntry := match errs with
    | [] => []
    | [es] => [("default", Json.mkObj
        [ ("description", Json.str "Error response")
        , ("content", Json.mkObj [("application/json", Json.mkObj [("schema", es)])]) ])]
    | es => [("default", Json.mkObj
        [ ("description", Json.str "Error response")
        , ("content", Json.mkObj
            [("application/json", Json.mkObj [("schema",
              Json.mkObj [("oneOf", Json.arr es.toArray)])])]) ])]
  Json.mkObj ((s!"{status.toCode}", Json.mkObj okFields) :: errEntry)

/-- Build a single OpenAPI 3.1 operation object for a mounted endpoint. -/
def openApiOperation (parts : List RoutePart) (status : Std.Http.Status)
    (resp : ResponseSchema) (info : EndpointMeta) (security : OpenApiSecurity)
    (opts : JsonEncodingOptions := {}) : Json :=
  let params := (parts.filterMap fun p ↦ p.doc.param?.map openApiParam).toArray
  let body? := (parts.findSome? fun p ↦ p.doc.body?).map (openApiRequestBody · opts)
  let secField := match securitySchemeName? security with
    | some sn => [("security", Json.arr #[Json.mkObj [(sn, Json.arr #[])]])]
    | none => []
  let fields :=
    [("responses", openApiResponses status resp opts)] ++
    info.summary.toList.map (fun s ↦ ("summary", Json.str s)) ++
    (if info.tags.isEmpty then [] else [("tags", Json.arr (info.tags.map Json.str).toArray)]) ++
    (if params.isEmpty then [] else [("parameters", Json.arr params)]) ++
    body?.toList.map (fun b ↦ ("requestBody", b)) ++
    secField
  Json.mkObj fields

/-- Group `(path, methodLower, operation)` entries into an OpenAPI `paths` object, keeping the
first matching declaration per `(path, method)`. -/
def buildOpenApiPaths (ops : List (String × String × Json)) : Json :=
  let grouped := ops.foldl (init := ([] : List (String × List (String × Json))))
    fun acc (path, meth, op) ↦
      match acc.find? fun p : String × List (String × Json) ↦ p.1 == path with
      | some _ => acc.map fun (k, ms) ↦
          if k == path && !ms.any (·.1 == meth) then (k, ms ++ [(meth, op)]) else (k, ms)
      | none => acc ++ [(path, [(meth, op)])]
  Json.mkObj (grouped.map fun (p, ms) ↦ (p, Json.mkObj ms))

/-- Assemble a complete OpenAPI 3.1.0 document from path operations. -/
def assembleOpenApi (title version : String) (ops : List (String × String × Json))
    (security : OpenApiSecurity := .bearer) : Json :=
  let components := match securitySchemeEntry? security with
    | some entry => [("components", Json.mkObj [("securitySchemes", Json.mkObj [entry])])]
    | none => []
  Json.mkObj
    ([ ("openapi", Json.str "3.1.0")
     , ("jsonSchemaDialect", Json.str "https://json-schema.org/draft/2020-12/schema")
     , ("info", Json.mkObj [("title", Json.str title), ("version", Json.str version)])
     , ("paths", buildOpenApiPaths ops) ] ++ components)

/-- Convert a list of mounted endpoints into OpenAPI `(path, method, operation)` triples. -/
def mountedToOps {S_in S_out : Type} (eps : List (MountedEndpoint S_in S_out))
    (security : OpenApiSecurity := .bearer) (opts : JsonEncodingOptions := {}) :
    List (String × String × Json) :=
  eps.map fun m ↦
    let p := formatOpenApiPath (RequestSpec.pathPattern m.parts)
    let meth := (toString m.ep.method).toLower
    let op := openApiOperation m.parts m.ep.status m.ep.respSchema m.ep.info security opts
    (p, meth, op)

end IntrospectInternal

/-- Export an `ApiSpec` as an OpenAPI 3.1.0 document under `opts`. -/
def ApiSpec.toOpenApi {S_in S_out : Type} (title version : String)
    (api : ApiSpec S_in S_out) (opts : JsonEncodingOptions := {})
    (secured : Bool := false) : Json :=
  let security : OpenApiSecurity := if secured then .bearer else .none
  IntrospectInternal.assembleOpenApi title version
    (IntrospectInternal.mountedToOps api.endpoints security opts) security

/-- Export a `VerifiedService` as a unified OpenAPI 3.1.0 document marking session routes with
the configured `OpenApiSecurity` scheme (default `bearerAuth`). -/
def VerifiedService.toOpenApi {S : Type} (title version : String)
    (svc : VerifiedService S) (opts : JsonEncodingOptions := {})
    (security : OpenApiSecurity := .bearer) : Json :=
  let sec := if svc.sessionApi.endpoints.isEmpty then .none else security
  let ops := IntrospectInternal.mountedToOps svc.publicApi.endpoints .none opts ++
    IntrospectInternal.mountedToOps svc.sessionApi.endpoints sec opts
  IntrospectInternal.assembleOpenApi title version ops sec

/-- Export a `VerifiedServiceGroup` as a unified OpenAPI 3.1.0 document. -/
def VerifiedServiceGroup.toOpenApi {S : Type} {G₁ G₂ : Type 1}
    [HasApiSpec G₁ PUnit PUnit] [HasApiSpec G₂ S S] {pubRoutes : G₁} {sessRoutes : G₂}
    (title version : String) (svc : VerifiedServiceGroup S pubRoutes sessRoutes)
    (opts : JsonEncodingOptions := {}) (security : OpenApiSecurity := .bearer) : Json :=
  svc.toVerifiedService.toOpenApi title version opts security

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
