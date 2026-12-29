module

public import Lean.Data.Json
public import Std.Net.Addr
public import Std.Http.Data.Method
public import Std.Http.Data.Status
public import Std.Http.Internal.Char
public import PolyFunServer.Core
public import PolyFunServer.Schema.Soundness

/-!
# Pure HTTP wire model

This module defines the transport-independent HTTP request/response types and the
polynomial functor `HttpWire` on which routing, error handling, authentication, and
rate-limiting middleware operate.

Using structured `HttpBody` (rather than raw JSON text) keeps all codec and routing
round-trip theorems verified purely in the Lean kernel without assuming unproved
axioms about JSON text parsing.

## Main definitions

* `HttpBody`: empty, JSON, or raw typed bytes.
* `HttpRequest`, `HttpResponse`: pure HTTP messages reusing `Std.Http.Method` and
  `Std.Http.Status`, parameterized over their body representation with `mapBody`.
* `HttpWire`: the polynomial functor `HttpRequest Body → HttpResponse Body`.
* `validHttpToken`, `validHeaderName`: RFC 9110 `tchar` token validators.
* `normalizeHeaderName`, `lookupHeader`, `lookupHeaderAll`, `extractHeader`, `lookupQuery`,
  `lookupQueryAll`, `hasQueryFlag`, `mediaTypeEssence`: header, query, and media-type helpers.
* `parseIpAddr`, `hasValidPortDigits`, `stripAddressPort`: canonical IP/port parsing via
  `Std.Net.IPAddr`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PFunctor

/-- Structured HTTP message body representation. -/
inductive HttpBody : Type where
  /-- No body payload (e.g. `GET`, `DELETE`, `204 No Content`). -/
  | empty
  /-- Parsed JSON payload (`application/json`). -/
  | json (value : Lean.Json)
  /-- Raw opaque bytes with an explicit `Content-Type`. -/
  | raw (contentType : String) (bytes : ByteArray)
  deriving BEq

instance : Repr HttpBody where
  reprPrec
    | .empty, _ => "HttpBody.empty"
    | .json value, p => Repr.addAppParen ("HttpBody.json " ++ repr value.compress) p
    | .raw ct bytes, p =>
      Repr.addAppParen ("HttpBody.raw " ++ repr ct ++ " " ++ repr bytes.data) p

instance : EmptyCollection HttpBody := ⟨.empty⟩

/-- Pure HTTP request message parameterized by its body representation. -/
structure HttpRequest (Body : Type := HttpBody) where
  /-- HTTP verb. -/
  method : Std.Http.Method
  /-- Decoded path segments (`/` is `[]`, `/a/b` is `["a", "b"]`). -/
  path : List String := []
  /-- Decoded query parameters (`?flag` is `("flag", none)`, `?k=v` is `("k", some "v")`). -/
  query : List (String × Option String) := []
  /-- Request headers; names are compared ASCII case-insensitively. -/
  headers : List (String × String) := []
  /-- Request body payload. -/
  body : Body
  /-- Optional peer address populated by the transport layer. -/
  remoteAddr : Option String := none
  deriving Repr

/-- Transform the body of an `HttpRequest`, leaving all metadata intact. -/
def HttpRequest.mapBody {A B : Type} (f : A → B) (r : HttpRequest A) : HttpRequest B :=
  { method := r.method
    path := r.path
    query := r.query
    headers := r.headers
    body := f r.body
    remoteAddr := r.remoteAddr }

/-- Pure HTTP response message parameterized by its body representation. -/
structure HttpResponse (Body : Type := HttpBody) where
  /-- HTTP status code. -/
  status : Std.Http.Status
  /-- Response headers; names are compared ASCII case-insensitively. -/
  headers : List (String × String) := []
  /-- Response body payload. -/
  body : Body
  deriving Repr

/-- Transform the body of an `HttpResponse`, leaving status and headers intact. -/
def HttpResponse.mapBody {A B : Type} (f : A → B) (r : HttpResponse A) : HttpResponse B :=
  { status := r.status, headers := r.headers, body := f r.body }

/-- Polynomial functor of stateless HTTP request/response exchanges. -/
abbrev HttpWire (Body : Type := HttpBody) : PFunctor.{0, 0} where
  A := HttpRequest Body
  B _ := HttpResponse Body

/-- Validate a non-empty RFC 9110 HTTP token (`tchar+`). -/
def validHttpToken (s : String) : Bool :=
  !s.isEmpty && s.toList.all Std.Http.Internal.Char.tchar

/-- Validate an HTTP header field name (`tchar+`). -/
abbrev validHeaderName (name : String) : Bool :=
  validHttpToken name

/-- Exposed 2xx success predicate on `Std.Http.Status` (kernel-reducible, matching
`Std.Http.Status.isSuccess`). -/
def isSuccessStatus : Std.Http.Status → Bool
  | .ok | .created | .accepted | .nonAuthoritativeInformation | .noContent
  | .resetContent | .partialContent | .multiStatus | .alreadyReported | .imUsed => true
  | .other c => decide (200 ≤ c.code ∧ c.code < 300)
  | _ => false

/-- Exposed 4xx/5xx error status predicate on `Std.Http.Status` (kernel-reducible). -/
def isErrorStatus : Std.Http.Status → Bool
  | .continue | .switchingProtocols | .processing | .earlyHints
  | .ok | .created | .accepted | .nonAuthoritativeInformation | .noContent
  | .resetContent | .partialContent | .multiStatus | .alreadyReported | .imUsed
  | .multipleChoices | .movedPermanently | .found | .seeOther | .notModified
  | .useProxy | .unused | .temporaryRedirect | .permanentRedirect => false
  | .other c => decide (400 ≤ c.code ∧ c.code < 600)
  | _ => true

/-- Every 4xx/5xx error status is not a 2xx success status. -/
theorem isSuccessStatus_eq_false_of_isErrorStatus {s : Std.Http.Status}
    (h : isErrorStatus s = true) : isSuccessStatus s = false := by
  cases s with
  | other c =>
    simp only [isErrorStatus, decide_eq_true_eq, UInt16.le_iff_toNat_le] at h
    simp only [isSuccessStatus, decide_eq_false_iff_not, UInt16.lt_iff_toNat_lt]
    intro ⟨_, hlt⟩
    exact Nat.not_lt_of_ge h.1 (Nat.lt_trans hlt (by decide))
  | _ => first | rfl | cases h

/-- Compare two `Std.Http.Status` values by their RFC 9110 numeric status code. -/
def statusCodeEq (a b : Std.Http.Status) : Bool :=
  a.toCode == b.toCode

/-- `statusCodeEq` is reflexive. -/
@[simp] theorem statusCodeEq_self (s : Std.Http.Status) : statusCodeEq s s = true := by
  simp [statusCodeEq]

/-- ASCII lowercase folding for strings (used for case-insensitive header names,
media types, and boolean query flag values). Uses `List.map Char.toLower` so it
reduces in the kernel for `decide` proofs. -/
def asciiToLower (s : String) : String :=
  String.ofList (s.toList.map Char.toLower)

/-- Normalize an HTTP header name to ASCII lowercase. -/
abbrev normalizeHeaderName (name : String) : String :=
  asciiToLower name

/-- `asciiToLower` is idempotent. -/
@[simp] theorem asciiToLower_idem (s : String) :
    asciiToLower (asciiToLower s) = asciiToLower s := by
  simp [asciiToLower, List.map_map, Function.comp_def]

/-- Look up the first header whose normalized name matches `normalizeHeaderName name`. -/
def lookupHeader (headers : List (String × String)) (name : String) : Option String :=
  let target := normalizeHeaderName name
  (headers.find? fun h ↦ normalizeHeaderName h.1 == target).map Prod.snd

/-- Extract and remove the first header matching `normalizeHeaderName name`. -/
def extractHeader (headers : List (String × String)) (name : String) :
    Option (String × List (String × String)) :=
  go (normalizeHeaderName name) headers
where
  /-- Walk `headers` once comparing against the already-normalized `target`. -/
  go (target : String) : List (String × String) → Option (String × List (String × String))
    | [] => none
    | (k, v) :: rest =>
      if normalizeHeaderName k == target then some (v, rest)
      else (go target rest).map fun (found, tail) ↦ (found, (k, v) :: tail)

/-- Looking up a header finds a matching normalized entry at the head. -/
@[simp] theorem lookupHeader_cons_self (name v : String) (rest : List (String × String)) :
    lookupHeader ((normalizeHeaderName name, v) :: rest) name = some v := by
  simp [lookupHeader]

/-- Looking up a header skips a head entry with a different normalized name. -/
theorem lookupHeader_cons_of_ne {k name : String} (v : String) (rest : List (String × String))
    (hne : normalizeHeaderName k ≠ normalizeHeaderName name) :
    lookupHeader ((k, v) :: rest) name = lookupHeader rest name := by
  simp [lookupHeader, beq_eq_false_iff_ne.mpr hne]

/-- Extracting a header removes and returns a matching normalized entry at the head. -/
@[simp] theorem extractHeader_cons_self (name v : String) (rest : List (String × String)) :
    extractHeader ((normalizeHeaderName name, v) :: rest) name = some (v, rest) := by
  simp [extractHeader, extractHeader.go]

/-- Look up the first query parameter with exact name `name`. -/
def lookupQuery (query : List (String × Option String)) (name : String) :
    Option (Option String) :=
  (query.find? fun q ↦ q.1 == name).map Prod.snd

/-- Looking up a query parameter finds a matching entry at the head. -/
@[simp] theorem lookupQuery_cons_self (name : String) (v : Option String)
    (rest : List (String × Option String)) :
    lookupQuery ((name, v) :: rest) name = some v := by
  simp [lookupQuery]

/-- Looking up a query parameter skips a head entry with a different name. -/
theorem lookupQuery_cons_of_ne {k name : String} (v : Option String)
    (rest : List (String × Option String)) (hne : k ≠ name) :
    lookupQuery ((k, v) :: rest) name = lookupQuery rest name := by
  simp [lookupQuery, beq_eq_false_iff_ne.mpr hne]

/-- True for ASCII whitespace characters trimmed around HTTP header/media-type tokens. -/
def isAsciiWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- Kernel-reducible ASCII whitespace trimmer operating directly on `List Char`. -/
def trimAsciiWs (s : String) : String :=
  String.ofList (((s.toList.dropWhile isAsciiWs).reverse.dropWhile isAsciiWs).reverse)

/-- Extract the lowercase media type essence before any `;` parameters (kernel-reducible). -/
def mediaTypeEssence (contentType : String) : String :=
  let head := (PolyFunServer.Schema.splitOnChar ';' contentType.toList).headD []
  asciiToLower (trimAsciiWs (String.ofList head))

/-- Return all values for headers whose normalized name matches `normalizeHeaderName name`,
preserving wire order. -/
def lookupHeaderAll (headers : List (String × String)) (name : String) : List String :=
  let target := normalizeHeaderName name
  headers.filterMap fun h ↦
    if normalizeHeaderName h.1 == target then some h.2 else none

/-- `lookupHeaderAll` on an empty header list returns `[]`. -/
@[simp] theorem lookupHeaderAll_nil (name : String) :
    lookupHeaderAll [] name = [] := rfl

/-- `lookupHeaderAll` prepends the value of a matching normalized head entry. -/
@[simp] theorem lookupHeaderAll_cons_self (name v : String) (rest : List (String × String)) :
    lookupHeaderAll ((normalizeHeaderName name, v) :: rest) name =
      v :: lookupHeaderAll rest name := by
  simp [lookupHeaderAll]

/-- `lookupHeaderAll` skips a head entry with a different normalized name. -/
theorem lookupHeaderAll_cons_of_ne {k name : String} (v : String) (rest : List (String × String))
    (hne : normalizeHeaderName k ≠ normalizeHeaderName name) :
    lookupHeaderAll ((k, v) :: rest) name = lookupHeaderAll rest name := by
  simp [lookupHeaderAll, hne]

/-- `lookupHeaderAll` distributes over list append. -/
theorem lookupHeaderAll_append (xs ys : List (String × String)) (name : String) :
    lookupHeaderAll (xs ++ ys) name = lookupHeaderAll xs name ++ lookupHeaderAll ys name := by
  simp [lookupHeaderAll, List.filterMap_append]

/-- `lookupHeader` agrees with the head of `lookupHeaderAll`. -/
theorem lookupHeader_eq_head?_lookupHeaderAll (headers : List (String × String)) (name : String) :
    lookupHeader headers name = (lookupHeaderAll headers name).head? := by
  induction headers with
  | nil => rfl
  | cons h rest ih =>
    by_cases heq : normalizeHeaderName h.1 = normalizeHeaderName name
    · simp [lookupHeader, lookupHeaderAll, heq]
    · simp only [lookupHeader, lookupHeaderAll, List.find?_cons, List.filterMap_cons,
        beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih

/-- Return all values for query parameters with exact name `name`, preserving wire order. -/
def lookupQueryAll (query : List (String × Option String)) (name : String) :
    List (Option String) :=
  query.filterMap fun q ↦ if q.1 == name then some q.2 else none

/-- `lookupQueryAll` on an empty query list returns `[]`. -/
@[simp] theorem lookupQueryAll_nil (name : String) :
    lookupQueryAll [] name = [] := rfl

/-- `lookupQueryAll` prepends the value of a matching head entry. -/
@[simp] theorem lookupQueryAll_cons_self (name : String) (v : Option String)
    (rest : List (String × Option String)) :
    lookupQueryAll ((name, v) :: rest) name = v :: lookupQueryAll rest name := by
  simp [lookupQueryAll]

/-- `lookupQueryAll` skips a head entry with a different name. -/
theorem lookupQueryAll_cons_of_ne {k name : String} (v : Option String)
    (rest : List (String × Option String)) (hne : k ≠ name) :
    lookupQueryAll ((k, v) :: rest) name = lookupQueryAll rest name := by
  simp [lookupQueryAll, hne]

/-- `lookupQueryAll` distributes over list append. -/
theorem lookupQueryAll_append (xs ys : List (String × Option String)) (name : String) :
    lookupQueryAll (xs ++ ys) name = lookupQueryAll xs name ++ lookupQueryAll ys name := by
  simp [lookupQueryAll, List.filterMap_append]

/-- `lookupQuery` agrees with the head of `lookupQueryAll`. -/
theorem lookupQuery_eq_head?_lookupQueryAll (query : List (String × Option String))
    (name : String) :
    lookupQuery query name = (lookupQueryAll query name).head? := by
  induction query with
  | nil => rfl
  | cons q rest ih =>
    by_cases heq : q.1 = name
    · simp [lookupQuery, lookupQueryAll, heq]
    · simp only [lookupQuery, lookupQueryAll, List.find?_cons, List.filterMap_cons,
        beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih

/-- Return `true` iff a query flag named `name` is present (`?flag`, `?flag=`,
`?flag=true` case-insensitively, or `?flag=1`). -/
def hasQueryFlag (query : List (String × Option String)) (name : String) : Bool :=
  match lookupQuery query name with
  | none => false
  | some none => true
  | some (some v) => v == "" || asciiToLower v == "true" || v == "1"

/-- Parse an IPv4 or IPv6 literal using `Std.Net.IPAddr`. -/
def parseIpAddr (s : String) : Option Std.Net.IPAddr :=
  match Std.Net.IPv4Addr.ofString s with
  | some v4 => some (.v4 v4)
  | none => (Std.Net.IPv6Addr.ofString s).map .v6

/-- Return `true` iff `port` is a non-empty ASCII decimal port number `≤ 65535`. -/
def hasValidPortDigits (port : String) : Bool :=
  !port.isEmpty && port.toList.all Char.isDigit &&
    match port.toNat? with
    | some n => n ≤ 65535
    | none => false

/-- Strip an optional valid numeric `:port` suffix (`≤ 65535`) from an IPv4 or bracketed IPv6
address and canonicalize the resulting host via `Std.Net.IPAddr`. Returns `none` on empty or
malformed IPs (including IPv4 addresses wrapped in brackets). -/
def stripAddressPort (addr : String) : Option String :=
  let s := addr.trimAscii.toString
  if s.isEmpty then none
  else if s.startsWith "[" then
    match (s.drop 1).toString.splitOn "]" with
    | [ip, suffix] =>
      let portOk :=
        suffix.isEmpty || (suffix.startsWith ":" && hasValidPortDigits (suffix.drop 1).toString)
      if ip.isEmpty || !portOk then none
      else match parseIpAddr ip with
        | some (.v6 v6) => some (toString v6)
        | _ => none
    | _ => none
  else
    let host? := match s.splitOn ":" with
      | [ip, port] => if ip.isEmpty || !hasValidPortDigits port then none else some ip
      | _ => some s
    host?.bind fun h ↦ (parseIpAddr h).map toString

/-! ## Shared delimiter splitting and `Cookie` request-header lookup -/

/-- Split a character list at the first occurrence of `sep`. -/
def splitFirstChar (sep : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c == sep then some ([], cs)
    else (splitFirstChar sep cs).map fun (l, r) ↦ (c :: l, r)

/-- Splitting `xs ++ sep :: ys` at the first `sep` yields `(xs, ys)` when `sep ∉ xs`. -/
theorem splitFirstChar_append_sep (sep : Char) :
    ∀ (xs ys : List Char), sep ∉ xs → splitFirstChar sep (xs ++ sep :: ys) = some (xs, ys)
  | [], _, _ => by simp [splitFirstChar]
  | c :: cs, ys, h => by
    simp only [List.mem_cons, not_or] at h
    have hne : (c == sep) = false := beq_eq_false_iff_ne.mpr (Ne.symm h.1)
    simp [splitFirstChar, hne, splitFirstChar_append_sep sep cs ys h.2]

/-- Splitting `xs` on `sep` returns `none` when `sep ∉ xs`. -/
theorem splitFirstChar_eq_none_of_not_mem (sep : Char) :
    ∀ (xs : List Char), sep ∉ xs → splitFirstChar sep xs = none
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.mem_cons, not_or] at h
    have hne : (c == sep) = false := beq_eq_false_iff_ne.mpr (Ne.symm h.1)
    simp [splitFirstChar, hne, splitFirstChar_eq_none_of_not_mem sep cs h.2]

/-- Validate a cookie name: non-empty and consisting solely of RFC 9110 `tchar` characters. -/
abbrev validCookieName : String → Bool :=
  validHttpToken

/-- Validated non-empty RFC 9110 `tchar` cookie name. Synthesizes lawful `HasAtom` and
`HasSchema` instances automatically via the generic subtype instances. -/
abbrev CookieName : Type :=
  { s : String // validCookieName s = true }

/-- Parse a single `name=value` cookie pair, trimming surrounding ASCII whitespace and enforcing
`validCookieName name`. -/
def parseCookiePair? (raw : String) : Option (String × String) :=
  match splitFirstChar '=' (trimAsciiWs raw).toList with
  | none => none
  | some (k, v) =>
    let name := trimAsciiWs (String.ofList k)
    if validCookieName name then some (name, trimAsciiWs (String.ofList v))
    else none

/-- Parse a `Cookie` request header into `(name, rawValue)` pairs. -/
def parseCookieHeader (raw : String) : List (String × String) :=
  (PolyFunServer.Schema.splitOnChar ';' raw.toList).filterMap fun seg ↦
    parseCookiePair? (String.ofList seg)

/-- Look up the first cookie named `name` across all `Cookie` request headers. -/
def lookupCookie (headers : List (String × String)) (name : String) : Option String :=
  (lookupHeaderAll headers "cookie").findSome? fun raw ↦
    ((parseCookieHeader raw).find? fun p ↦ p.1 == name).map Prod.snd

/-- `"cookie"` is already a normalized lowercase header name. -/
theorem norm_cookie : normalizeHeaderName "cookie" = "cookie" := by decide

/-- Looking up a cookie skips any non-`cookie` header. -/
theorem lookupCookie_cons_nonCookie {k name : String} (v : String)
    (rest : List (String × String)) (hne : normalizeHeaderName k ≠ "cookie") :
    lookupCookie ((k, v) :: rest) name = lookupCookie rest name := by
  have hne' : normalizeHeaderName k ≠ normalizeHeaderName "cookie" := by
    simpa [norm_cookie] using hne
  simp [lookupCookie, lookupHeaderAll_cons_of_ne v rest hne']

/-- Any non-unreserved ASCII character other than `'%'` and uppercase hex digits never occurs in
`percentEncode s`. -/
theorem char_not_mem_percentEncode (c : Char)
    (h : decide (c.toNat < 128) && decide (c ≠ '%') &&
      !(c.isDigit || ('A' ≤ c && c ≤ 'F')) &&
      !PolyFunServer.Schema.isUnreserved (UInt8.ofNat c.toNat))
    (s : String) :
    c ∉ (PolyFunServer.Schema.percentEncode s).toList := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hnotUnres : ∀ b : UInt8,
      PolyFunServer.Schema.isUnreserved b = true → Char.ofNat b.toNat ≠ c := by
    intro b hb heq
    have hlt : b.toNat < 128 := (PolyFunServer.Schema.isUnreserved_spec b hb).1
    have hnat : b.toNat = c.toNat := by
      have hvalid : b.toNat.isValidChar := Or.inl (by omega)
      simpa [Char.ofNat, hvalid] using congrArg Char.toNat heq
    have hbeq : b = UInt8.ofNat c.toNat := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp [UInt8.toNat_ofNat', hnat, Nat.mod_eq_of_lt (show c.toNat < 256 by omega)]
    rw [hbeq, h.2] at hb; cases hb
  simpa [PolyFunServer.Schema.percentEncode] using
    PolyFunServer.Schema.char_not_mem_percentEncodeBytes c h.1.1.2 h.1.2 hnotUnres
      s.toUTF8.data.toList

end PolyFunServer.Api
