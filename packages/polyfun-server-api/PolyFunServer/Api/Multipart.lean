module

public import PolyFunServer.Api.Request

/-!
# RFC 7578 multipart request bodies (`multipart/form-data`)

Provides pure codecs and lookup helpers for `MultipartPart` and `MultipartForm`, including
automatic collision-free boundary selection (`pickMultipartBoundary`), quote-aware boundary
extraction (`extractMultipartBoundary`), HTTP quoted-string escaping (`escapeHttpQuotedString` /
`unquoteHttpString?`), encoding, and decoding.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-- A single part inside a `multipart/form-data` payload. -/
structure MultipartPart where
  /-- Field name from `Content-Disposition: form-data; name="..."`. -/
  name : String
  /-- Optional uploaded filename. -/
  filename : Option String := none
  /-- Optional per-part `Content-Type` header. -/
  contentType : Option String := none
  /-- Raw part payload bytes. -/
  body : ByteArray
  deriving BEq

instance : Repr MultipartPart where
  reprPrec p prec :=
    Repr.addAppParen
      s!"MultipartPart.mk {repr p.name} {repr p.filename} {repr p.contentType} \
        {repr p.body.data}" prec

/-- Decoded `multipart/form-data` body preserving part order and duplicate names. -/
structure MultipartForm where
  /-- Ordered list of multipart entries. -/
  parts : List MultipartPart
  deriving BEq, Repr

namespace MultipartForm

/-- Look up the first part with field name `name`. -/
def lookupPart (form : MultipartForm) (name : String) : Option MultipartPart :=
  form.parts.find? fun p ↦ p.name == name

/-- Look up all parts with field name `name`, preserving wire order. -/
def lookupParts (form : MultipartForm) (name : String) : List MultipartPart :=
  form.parts.filter fun p ↦ p.name == name

end MultipartForm

/-- Returns `true` iff a multipart header value contains no CR, LF, or NUL bytes. -/
def isValidMultipartHeaderValue (s : String) : Bool :=
  s.toList.all fun c ↦ c != '\r' && c != '\n' && c != '\x00'

/-- Escape a string for inclusion inside an HTTP double-quoted parameter value, stripping CR, LF,
and NUL bytes and backslash-escaping `\` and `"`. -/
def escapeHttpQuotedString (s : String) : String :=
  String.ofList <| s.toList.flatMap fun
    | '\r' | '\n' | '\x00' => []
    | '\\' => ['\\', '\\']
    | '"' => ['\\', '"']
    | c => [c]

/-- Parse an HTTP quoted-string parameter value left-to-right, unescaping `\c` → `c` and
requiring an unescaped closing `"` at the end of input. Returns `none` for malformed quoted
strings (such as unterminated `"a\"` or unescaped interior quotes); unquoted values are returned
as `some raw`. -/
def unquoteHttpString? (raw : String) : Option String :=
  match raw.toList with
  | '"' :: rest => go rest false []
  | _ => some raw
where
  /-- Tail-recursive left-to-right unescaper requiring an unescaped closing `"` at end of input. -/
  go : List Char → Bool → List Char → Option String
    | [], _, _ => none
    | c :: cs, true, acc => go cs false (c :: acc)
    | '\\' :: cs, false, acc => go cs true acc
    | ['"'], false, acc => some (String.ofList acc.reverse)
    | '"' :: _ :: _, false, _ => none
    | c :: cs, false, acc => go cs false (c :: acc)

/-- Split a string on `;` while ignoring `;` inside double-quoted segments (honoring `\"`). -/
def splitOnSemiQuoted (s : String) : List String :=
  go s.toList false false [] []
where
  /-- Tail-recursive quote-aware `;` splitter. -/
  go : List Char → Bool → Bool → List Char → List String → List String
    | [], _, _, cur, acc => (String.ofList cur.reverse :: acc).reverse
    | c :: cs, true, true, cur, acc => go cs true false (c :: cur) acc
    | '\\' :: cs, true, false, cur, acc => go cs true true ('\\' :: cur) acc
    | '"' :: cs, inQ, false, cur, acc => go cs (!inQ) false ('"' :: cur) acc
    | ';' :: cs, false, false, cur, acc =>
      go cs false false [] (String.ofList cur.reverse :: acc)
    | c :: cs, inQ, esc, cur, acc => go cs inQ esc (c :: cur) acc

/-- Parse a quoted parameter value from a header parameter segment (`key=value`). -/
def parseQuotedParam? (seg key : String) : Option String :=
  match splitFirstChar '=' (trimAsciiWs seg).toList with
  | none => none
  | some (k, v) =>
    if asciiToLower (trimAsciiWs (String.ofList k)) != key then none
    else unquoteHttpString? (trimAsciiWs (String.ofList v))

/-- Extract the `boundary` parameter from a `multipart/form-data` `Content-Type` header using
quote-aware `;` splitting. -/
def extractMultipartBoundary (contentType : String) : Option String :=
  match splitOnSemiQuoted contentType with
  | [] => none
  | essence :: params =>
    if asciiToLower (trimAsciiWs essence) != "multipart/form-data" then none
    else
      params.findSome? fun seg ↦
        (parseQuotedParam? seg "boundary").filter fun u ↦ !u.isEmpty && u.length ≤ 70

namespace MultipartInternal

/-- Compare `needle` against the slice of `haystack` starting at `start` without allocating. -/
def bytesEqualAt (haystack needle : ByteArray) (start : Nat) : Bool :=
  if h : start + needle.size > haystack.size then false
  else go 0 (Nat.le_of_not_gt h)
where
  /-- Tail-recursive zero-allocation byte comparison loop. -/
  go (j : Nat) (hBound : start + needle.size ≤ haystack.size) : Bool :=
    if hj : j < needle.size then
      if haystack[start + j]'(by omega) == needle[j]'hj then go (j + 1) hBound
      else false
    else true
  termination_by needle.size - j
  decreasing_by omega

/-- Find the byte index of the first occurrence of `needle` in `haystack` starting at `pos`
without allocating intermediate `ByteArray` slices. -/
def findBytesAt (haystack needle : ByteArray) (pos : Nat) : Option Nat :=
  if h0 : needle.size = 0 then some pos
  else go (Nat.pos_of_ne_zero h0) pos
where
  /-- Tail-recursive byte search loop. -/
  go (hPos : 0 < needle.size) (i : Nat) : Option Nat :=
    if h : i + needle.size > haystack.size then none
    else if bytesEqualAt haystack needle i then some i
    else go hPos (i + 1)
  termination_by haystack.size - i
  decreasing_by omega

private theorem findBytesAt_go_ge (haystack needle : ByteArray) (hPos : 0 < needle.size) :
    ∀ (i idx : Nat), findBytesAt.go haystack needle hPos i = some idx → i ≤ idx
  | i, idx, h => by
    unfold findBytesAt.go at h
    split at h
    · cases h
    · split at h
      · cases h; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (findBytesAt_go_ge haystack needle hPos (i + 1) idx h)
  termination_by i => haystack.size - i
  decreasing_by omega

private theorem findBytesAt_ge (haystack needle : ByteArray) (pos idx : Nat)
    (h : findBytesAt haystack needle pos = some idx) : pos ≤ idx := by
  unfold findBytesAt at h
  split at h
  · cases h; exact Nat.le_refl _
  · exact findBytesAt_go_ge haystack needle _ pos idx h

/-- Total byte-sequence splitter handling empty separators cleanly. -/
def splitBytes (haystack sep : ByteArray) (pos : Nat)
    (acc : List ByteArray) : List ByteArray :=
  if sep.size = 0 then (haystack.extract pos haystack.size :: acc).reverse
  else
    match _hfind : findBytesAt haystack sep pos with
    | none => (haystack.extract pos haystack.size :: acc).reverse
    | some idx =>
      if pos < idx + sep.size ∧ idx + sep.size ≤ haystack.size then
        splitBytes haystack sep (idx + sep.size) (haystack.extract pos idx :: acc)
      else
        (haystack.extract pos haystack.size :: acc).reverse
termination_by haystack.size - pos
decreasing_by
  have _ := findBytesAt_ge haystack sep pos idx _hfind
  omega

/-- Check whether `needle` occurs anywhere inside `haystack`. -/
def bytesContain (haystack needle : ByteArray) : Bool :=
  (findBytesAt haystack needle 0).isSome

end MultipartInternal

/-- Check whether a candidate boundary byte string is absent from every part of `form`. -/
def isBoundaryFree (form : MultipartForm) (candidate : String) : Bool :=
  let needle := ("--" ++ candidate).toUTF8
  form.parts.all fun p ↦
    !MultipartInternal.bytesContain p.body needle &&
    !MultipartInternal.bytesContain (escapeHttpQuotedString p.name).toUTF8 needle &&
    (p.filename.all fun f ↦
      !MultipartInternal.bytesContain (escapeHttpQuotedString f).toUTF8 needle) &&
    (p.contentType.all fun c ↦ !MultipartInternal.bytesContain c.toUTF8 needle)

/-- Pick a short RFC 2046-compliant boundary (always ≤ 70 chars) absent from all part payloads
and metadata. Scans deterministic candidates before falling back to a bounded prefix. -/
def pickMultipartBoundary (form : MultipartForm) : String :=
  go 0
where
  /-- Search short deterministic candidate boundaries `pf-b<n>` up to 1024 attempts. -/
  go (n : Nat) : String :=
    let cand := if n == 0 then "pf-bound" else s!"pf-b{n}"
    if n ≥ 1024 then cand
    else if isBoundaryFree form cand then cand
    else go (n + 1)
  termination_by 1024 - n
  decreasing_by omega

/-- Encode a `MultipartForm` into `(contentTypeHeader, bodyBytes)`. Part names and filenames are
escaped as HTTP quoted strings (stripping CR/LF/NUL and escaping `\` and `"`), and CR/LF/NUL bytes
are stripped from per-part `Content-Type` headers to prevent header injection. -/
def encodeMultipart (form : MultipartForm) : String × ByteArray :=
  let boundary := pickMultipartBoundary form
  let ct := "multipart/form-data; boundary=" ++ boundary
  let delim := ("--" ++ boundary).toUTF8
  let crlf := "\r\n".toUTF8
  let sep := "\r\n\r\n".toUTF8
  let body := form.parts.foldl (init := ByteArray.empty) fun acc p ↦
    let disp :=
      "Content-Disposition: form-data; name=\"" ++ escapeHttpQuotedString p.name ++ "\"" ++
      match p.filename with
      | some f => "; filename=\"" ++ escapeHttpQuotedString f ++ "\""
      | none => ""
    let hdr :=
      match p.contentType with
      | some pct =>
        let safeCt := String.ofList
          (pct.toList.filter fun c ↦ c != '\r' && c != '\n' && c != '\x00')
        disp ++ "\r\nContent-Type: " ++ safeCt
      | none => disp
    acc ++ delim ++ crlf ++ hdr.toUTF8 ++ sep ++ p.body ++ crlf
  (ct, body ++ delim ++ "--\r\n".toUTF8)

/-- Parse a single raw multipart section (`headers\r\n\r\nbody`). Unquotes `Content-Disposition`
`name` and `filename` values using `unquoteHttpString?` (preserving literal `%` sequences). -/
def parseMultipartSection (raw : ByteArray) : Except DecodeError MultipartPart := do
  let sep := "\r\n\r\n".toUTF8
  let some idx := MultipartInternal.findBytesAt raw sep 0
    | .error (.parse "multipart headers separator" "missing CRLFCRLF")
  let hdrBytes := raw.extract 0 idx
  let body := raw.extract (idx + sep.size) raw.size
  let some hdrText := String.fromUTF8? hdrBytes
    | .error (.parse "UTF-8 multipart headers" "invalid UTF-8")
  let mut name? : Option String := none
  let mut filename? : Option String := none
  let mut ct? : Option String := none
  for line in hdrText.splitOn "\r\n" do
    match splitFirstChar ':' line.toList with
    | none => pure ()
    | some (k, v) =>
      let hk := asciiToLower (trimAsciiWs (String.ofList k))
      let hv := trimAsciiWs (String.ofList v)
      if hk == "content-disposition" then
        for param in splitOnSemiQuoted hv do
          if let some n := parseQuotedParam? param "name" then name? := some n
          else if let some f := parseQuotedParam? param "filename" then filename? := some f
      else if hk == "content-type" then
        if !isValidMultipartHeaderValue hv then
          .error (.invalidValue "invalid Content-Type header in multipart part")
        ct? := some hv
  match name? with
  | none => .error (.missingField "multipart Content-Disposition name")
  | some name => pure { name := name, filename := filename?, contentType := ct?, body := body }

/-- Parse CRLF-framed multipart sections until the closing `--<boundary>--` delimiter. -/
def parseMultipartSections (dashDash crlf : ByteArray) :
    List ByteArray → List MultipartPart → Except DecodeError (List MultipartPart)
  | [], _ => .error (.parse "multipart body" "missing closing boundary")
  | sec :: more, acc => do
    if sec.size ≥ 2 && MultipartInternal.bytesEqualAt sec dashDash 0 then pure acc.reverse
    else if sec.size < 4 || !MultipartInternal.bytesEqualAt sec crlf 0 ||
        !MultipartInternal.bytesEqualAt sec crlf (sec.size - 2) then
      .error (.parse "multipart framing" "part missing CRLF boundary framing")
    else
      let part ← parseMultipartSection (sec.extract 2 (sec.size - 2))
      parseMultipartSections dashDash crlf more (part :: acc)

/-- Decode a `multipart/form-data` body given its `Content-Type` header. Requires a closing
`--<boundary>--` delimiter, ignores any epilogue after it, and enforces CRLF framing around each
non-closing part section. -/
def decodeMultipart (contentType : String) (bytes : ByteArray) :
    Except DecodeError MultipartForm := do
  let some boundary := extractMultipartBoundary contentType
    | .error (.parse "multipart/form-data boundary" contentType)
  let sections := MultipartInternal.splitBytes bytes ("--" ++ boundary).toUTF8 0 []
  match sections with
  | [] | [_] => .error (.parse "multipart body" "missing opening boundary")
  | _preamble :: rest =>
    (parseMultipartSections "--".toUTF8 "\r\n".toUTF8 rest []).map MultipartForm.mk

/-- `BodyCodec` instance for `multipart/form-data` bodies. -/
instance (priority := high) instBodyCodecMultipart : BodyCodec MultipartForm where
  encodeBody form := let (ct, bs) := encodeMultipart form; .raw ct bs
  decodeBody
    | .raw actualCt bs => decodeMultipart actualCt bs
    | _ => .error (.parse "multipart/form-data body" "non-raw")
  partMeta := { body? := some { contentType := "multipart/form-data" } }

end PolyFunServer.Api
