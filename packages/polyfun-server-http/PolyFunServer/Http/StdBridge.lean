module

public import Std.Http.Data
public import PolyFunServer.Api.Wire
public import PolyFunServer.Api.Error

/-!
# Wire conversion between `Std.Http` and `PolyFunServer.Api`

Translates between `Std.Http` protocol data (`Request.Head`, `Response.Head`, `Headers`,
`RequestTarget`, `Body.Full`) and the pure `PolyFunServer.Api` wire model (`HttpRequest`,
`HttpResponse`, `HttpBody`).
-/

@[expose] public section

namespace PolyFunServer.Http

open PolyFunServer.Api

/-- Check whether a `Content-Type` header value denotes JSON (`application/json` or
a structured syntax suffix ending in `+json`). -/
def isJsonContentType (contentType : String) : Bool :=
  let media := mediaTypeEssence contentType
  media == "application/json" || media.endsWith "+json"

/-- Encode an `HttpBody` into raw wire bytes and an optional default `Content-Type`. -/
def encodeWireBody : HttpBody → ByteArray × Option String
  | .empty => (ByteArray.empty, none)
  | .json value => ((Lean.Json.compress value).toUTF8, some "application/json")
  | .raw contentType bytes => (bytes, some contentType)

/-- Decode raw wire bytes and an optional `Content-Type` header into an `HttpBody`.
When `bytes` is empty and `allowEmptyRaw` is `true`, a non-JSON `Content-Type` header
preserves `.raw ct ByteArray.empty` (so empty `PlainText` and `RawBody` payloads round-trip),
while missing or JSON `Content-Type` (or bodyless responses where `allowEmptyRaw = false`)
decode to `.empty`. Non-empty JSON payloads are parsed with `Lean.Json.parse`. -/
def decodeWireBody (contentType? : Option String) (bytes : ByteArray)
    (allowEmptyRaw : Bool := true) : Except String HttpBody :=
  if bytes.isEmpty then
    if !allowEmptyRaw then
      .ok .empty
    else
      match contentType? with
      | some ct =>
        if isJsonContentType ct then .ok .empty
        else .ok (.raw ct ByteArray.empty)
      | none => .ok .empty
  else
    match contentType? with
    | some ct =>
      if isJsonContentType ct then
        match String.fromUTF8? bytes with
        | none => .error "invalid UTF-8 in JSON body"
        | some text =>
          match Lean.Json.parse text with
          | .ok j => .ok (.json j)
          | .error msg => .error s!"malformed JSON body: {msg}"
      else
        .ok (.raw ct bytes)
    | none => .ok (.raw "application/octet-stream" bytes)

/-- Extract decoded path segments from a `Std.Http.RequestTarget` (`/` parses to `[]`). -/
def extractPathSegments (target : Std.Http.RequestTarget) : List String :=
  target.path.toDecodedSegments.toList

/-- Validate an incoming HTTP/1.1 request method and target form, rejecting `CONNECT`,
`asterisk-form`, and `authority-form` requests cleanly with `400 Bad Request`. -/
def validateRequestTarget (head : Std.Http.Request.Head) : Except HttpError Unit :=
  if head.method == .connect then
    .error (HttpError.badRequest "CONNECT method is not supported")
  else
    match head.uri with
    | .asteriskForm =>
      .error (HttpError.badRequest "asterisk-form request target is not supported")
    | .authorityForm _ =>
      .error (HttpError.badRequest "authority-form request target is not supported")
    | .originForm _ _ | .absoluteForm _ => .ok ()

/-- Extract decoded query parameters from a `Std.Http.RequestTarget`. -/
def extractQueryParams (target : Std.Http.RequestTarget) : List (String × Option String) :=
  target.query.toList.map fun (k, v) ↦
    (k.decode.getD (toString k), v.map fun val ↦ val.decode.getD (toString val))

/-- Build an origin-form `Std.Http.RequestTarget` from decoded path segments and query pairs. -/
def buildRequestTarget (path : List String) (query : List (String × Option String)) :
    Std.Http.RequestTarget :=
  let encodedPath : Std.Http.URI.Path :=
    { segments := (path.map Std.Http.URI.EncodedSegment.encode).toArray
      absolute := true }
  let encodedQuery : Option Std.Http.URI.Query :=
    if query.isEmpty then none
    else
      some <| Std.Http.URI.Query.ofList <| query.map fun (k, v) ↦
        (Std.Http.URI.EncodedQueryParam.encode k, v.map Std.Http.URI.EncodedQueryParam.encode)
  .originForm encodedPath encodedQuery

/-- Convert `Std.Http.Headers` to lowercase-keyed header pairs. -/
def headersToPairs (headers : Std.Http.Headers) : List (String × String) :=
  headers.toList.map fun (k, v) ↦ (k.value, v.value)

/-- Convert header pairs into `Std.Http.Headers`, failing if any header name or value
is syntactically invalid. -/
def pairsToHeaders (pairs : List (String × String)) : Except String Std.Http.Headers :=
  pairs.foldlM (init := Std.Http.Headers.empty) fun acc (k, v) ↦
    match acc.insert? k v with
    | some next => .ok next
    | none => .error s!"invalid HTTP header '{k}'"

/-- Strip framing headers managed by the HTTP/1.1 transport (`Content-Length` and
`Transfer-Encoding`). -/
def stripFramingHeaders (headers : Std.Http.Headers) : Std.Http.Headers :=
  (headers.erase Std.Http.Header.Name.contentLength).erase Std.Http.Header.Name.transferEncoding

/-- Convert a `Std.Http.Request.Head`, decoded body, and optional remote address into
a pure `HttpRequest HttpBody`. -/
def fromStdRequestHead (head : Std.Http.Request.Head) (body : HttpBody)
    (remoteAddr : Option String) : HttpRequest HttpBody where
  method := head.method
  path := extractPathSegments head.uri
  query := extractQueryParams head.uri
  headers := headersToPairs head.headers
  body := body
  remoteAddr := remoteAddr

/-- Convert a pure `HttpRequest HttpBody` into a `Std.Http.Request.Head` and payload bytes,
rejecting ambiguous `[""]` origin-form paths, stripping framing headers, validating headers and
`Host`, and adding a default `Content-Type` as needed. -/
def toStdRequestHead (hostHeader : String) (req : HttpRequest HttpBody) :
    Except String (Std.Http.Request.Head × ByteArray) := do
  if req.path == [""] then
    .error "cannot encode single empty path segment in origin-form URI"
  let (bytes, defaultCt?) := encodeWireBody req.body
  let baseHeaders := stripFramingHeaders (← pairsToHeaders req.headers)
  let headers ←
    match baseHeaders.getAll? Std.Http.Header.Name.host with
    | some vals =>
      if vals.size > 1 then .error "duplicate Host header"
      else .ok baseHeaders
    | none =>
      match baseHeaders.insert? "host" hostHeader with
      | some next => .ok next
      | none => .error s!"invalid Host header '{hostHeader}'"
  let headers ←
    match defaultCt? with
    | some ct =>
      if headers.contains Std.Http.Header.Name.contentType then .ok headers
      else
        match headers.insert? "content-type" ct with
        | some next => .ok next
        | none => .error s!"invalid Content-Type header '{ct}'"
    | none => .ok headers
  return ({ method := req.method
            version := .v11
            uri := buildRequestTarget req.path req.query
            headers := headers }, bytes)

/-- Convert a pure `HttpResponse HttpBody` into a `Std.Http.Response Std.Http.Body.Any`,
rejecting interim `1xx` statuses and invalid headers instead of dropping them silently. -/
def tryToStdResponse (resp : HttpResponse HttpBody) :
    Std.Async.Async (Except String (Std.Http.Response Std.Http.Body.Any)) := do
  if resp.status.isInformational then
    return .error "handler returned interim 1xx status"
  let (bytes, defaultCt?) := encodeWireBody resp.body
  let baseHeaders ← match pairsToHeaders resp.headers with
    | .ok hs => pure (stripFramingHeaders hs)
    | .error msg => return .error msg
  let headers ← match defaultCt? with
    | some ct =>
      if baseHeaders.contains Std.Http.Header.Name.contentType then pure baseHeaders
      else
        match baseHeaders.insert? "content-type" ct with
        | some next => pure next
        | none => return .error s!"invalid Content-Type header '{ct}'"
    | none => pure baseHeaders
  if bytes.isEmpty then
    let stdResp : Std.Http.Response Std.Http.Body.Empty :=
      { line := { status := resp.status, version := .v11, headers := headers }, body := {} }
    return .ok (stdResp : Std.Http.Response Std.Http.Body.Any)
  let full ← Std.Http.Body.Full.ofByteArray bytes
  let stdResp : Std.Http.Response Std.Http.Body.Full :=
    { line := { status := resp.status, version := .v11, headers := headers }, body := full }
  return .ok (stdResp : Std.Http.Response Std.Http.Body.Any)

/-- Convert a pure `HttpResponse HttpBody` into a `Std.Http.Response Std.Http.Body.Any`.
On invalid headers or interim `1xx` status, emits a clean `500 Internal Server Error` response
instead of silently dropping headers. -/
def toStdResponse (resp : HttpResponse HttpBody) :
    Std.Async.Async (Std.Http.Response Std.Http.Body.Any) := do
  match ← tryToStdResponse resp with
  | .ok stdResp => return stdResp
  | .error _ =>
    let errBytes := (Lean.Json.compress (Lean.Json.mkObj
      [("code", "internal_error"), ("message", "internal server error")])).toUTF8
    let full ← Std.Http.Body.Full.ofByteArray errBytes
    let base := (Std.Http.Headers.empty.insert? "content-type" "application/json").getD .empty
    let stdResp : Std.Http.Response Std.Http.Body.Full :=
      { line := { status := .internalServerError, version := .v11, headers := base }, body := full }
    return (stdResp : Std.Http.Response Std.Http.Body.Any)

/-- Join a reverse-ordered list of byte chunks into a single contiguous `ByteArray`
tail-recursively. -/
def joinReversedChunks (pieces : List ByteArray) (totalSize : Nat) : ByteArray :=
  match pieces with
  | [] => ByteArray.empty
  | [single] => single
  | _ => pieces.reverse.foldl (fun acc piece ↦ acc ++ piece) (.emptyWithCapacity totalSize)

/-- Encoding and decoding an empty HTTP body always recovers `.empty`. -/
@[simp] theorem decodeWireBody_encodeWireBody_empty (allowEmptyRaw : Bool := true) :
    decodeWireBody (encodeWireBody .empty).2 (encodeWireBody .empty).1 allowEmptyRaw =
      .ok .empty := by
  cases allowEmptyRaw <;> simp [encodeWireBody, decodeWireBody, ByteArray.isEmpty]

/-- Encoding and decoding a non-JSON raw body round-trips cleanly (for empty payloads when
`allowEmptyRaw = true`, and for all non-empty payloads). -/
theorem decodeWireBody_encodeWireBody_raw (ct : String) (bs : ByteArray)
    (hNonJson : isJsonContentType ct = false) (allowEmptyRaw : Bool := true)
    (hNonEmpty : allowEmptyRaw = false → bs.isEmpty = false) :
    let (bytes, ct?) := encodeWireBody (.raw ct bs)
    decodeWireBody ct? bytes allowEmptyRaw = .ok (.raw ct bs) := by
  dsimp only [encodeWireBody, decodeWireBody]
  cases hEmp : bs.isEmpty with
  | false => simp [hNonJson]
  | true =>
    have hAllow : allowEmptyRaw = true := by
      cases allowEmptyRaw with
      | true => rfl
      | false => exact absurd (hNonEmpty rfl) (by simp [hEmp])
    have hEq : ByteArray.empty = bs := by
      rcases bs with ⟨⟨l⟩⟩
      cases l with
      | nil => rfl
      | cons _ _ => simp [ByteArray.isEmpty, ByteArray.size] at hEmp
    simp [hAllow, hNonJson, hEq]

/-- `fromStdRequestHead` preserves the HTTP method verbatim. -/
@[simp] theorem fromStdRequestHead_method (head : Std.Http.Request.Head)
    (body : HttpBody) (remoteAddr : Option String) :
    (fromStdRequestHead head body remoteAddr).method = head.method := rfl

/-- `fromStdRequestHead` preserves the translated header pairs verbatim. -/
@[simp] theorem fromStdRequestHead_headers (head : Std.Http.Request.Head)
    (body : HttpBody) (remoteAddr : Option String) :
    (fromStdRequestHead head body remoteAddr).headers = headersToPairs head.headers := rfl

end PolyFunServer.Http
