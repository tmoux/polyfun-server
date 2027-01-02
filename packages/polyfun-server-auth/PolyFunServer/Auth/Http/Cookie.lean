module

public import PolyFunServer.Auth.Http.Bearer

/-!
# Session-cookie HTTP transport middleware (`PolyFunServer.Auth.Http.Cookie`)

Transport-level counterpart to `PolyFunServer.Auth.Http.Bearer`, mapping
`AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError` onto RFC 6265
`Cookie` / `Set-Cookie` headers while reusing `HttpTokenTransport`, `AuthErrorConfig`, and
`decodeAuthErrorHeader`.
-/

@[expose] public section

namespace PolyFunServer.Auth

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Api

/-- Validate a cookie name: non-empty and consisting solely of RFC 9110 `tchar` characters. -/
abbrev validCookieName : String → Bool := isValidHttpToken

/-- RFC 6265bis `SameSite` cookie attribute. -/
inductive SameSite : Type where
  /-- Sent only in same-site contexts (`SameSite=Strict`). -/
  | strict
  /-- Sent on top-level cross-site navigations (`SameSite=Lax`). -/
  | lax
  /-- Sent in all contexts (`SameSite=None`). -/
  | none
  deriving DecidableEq, BEq, Repr

/-- Format a `SameSite` value as its wire attribute string. -/
def SameSite.toAttrString : SameSite → String
  | .strict => "Strict"
  | .lax => "Lax"
  | .none => "None"

/-- Attributes attached to a `Set-Cookie` response header. -/
structure CookieAttrs where
  /-- Optional `Path` attribute (defaults to `"/"`). -/
  path : Option String := some "/"
  /-- Optional `Domain` attribute. -/
  domain : Option String := none
  /-- Optional `Max-Age` attribute in seconds. -/
  maxAge : Option Int := none
  /-- Emit `HttpOnly` flag (defaults to `true`). -/
  httpOnly : Bool := true
  /-- Emit `Secure` flag (defaults to `true`). -/
  secure : Bool := true
  /-- Optional `SameSite` attribute (defaults to `some .lax`). -/
  sameSite : Option SameSite := some .lax
  deriving DecidableEq, BEq, Repr

/-- Structured `Set-Cookie` response header value. -/
structure SetCookie where
  /-- Cookie name (must satisfy `validCookieName`). -/
  name : String
  /-- Unencoded cookie value (percent-encoded on the wire). -/
  value : String
  /-- Cookie attributes. -/
  attrs : CookieAttrs := {}
  deriving DecidableEq, BEq, Repr

/-- Percent-decode a cookie value, bounding raw input to `3 * m` and decoded output to `m`.
Emits static error messages without echoing raw cookie bytes. -/
def decodeCookieValue (maxTokenBytes? : Option Nat) (encVal : String) : Except String String :=
  if maxTokenBytes?.any (encVal.utf8ByteSize > 3 * ·) then
    .error "session cookie exceeds maximum size"
  else
    match percentDecode encVal with
    | .error (.parse "percent-escape" _) =>
      .error "malformed percent-escape in session cookie"
    | .error (.parse "utf8" _) =>
      .error "invalid UTF-8 in session cookie"
    | .error _ => .error "malformed session cookie encoding"
    | .ok val =>
      if maxTokenBytes?.any (val.utf8ByteSize > ·) then
        .error "session cookie exceeds maximum size"
      else .ok val

namespace CookieInternal

/-- Strip non-printable ASCII, non-ASCII, and `;`, then trim surrounding ASCII whitespace to
prevent header injection in total `Set-Cookie` encoders. -/
def sanitizeCookieAttrValue (s : String) : String :=
  trimAsciiWs <| String.ofList (s.toList.filter fun c ↦
    let n := c.toNat
    n ≥ 0x20 && n < 0x7F && c != ';')

/-- Parse a `name=value` cookie pair from characters, trimming each side and validating `name`. -/
def parseCookiePairChars? (cs : List Char) : Option (String × String) :=
  match splitFirstChar '=' cs with
  | none => none
  | some (k, v) =>
    let name := trimAsciiWs (String.ofList k)
    if validCookieName name then some (name, trimAsciiWs (String.ofList v))
    else none

/-- Scan `;`-separated cookie segments, extracting a unique `cookieName` value while keeping
non-target non-empty trimmed segments in order. -/
def stripCookieSegs (cookieName : String) (maxB : Option Nat) :
    List (List Char) → Option String → Bool → List String →
    Except String (Option String × Bool × List String)
  | [], found, matched, kept => .ok (found, matched, kept.reverse)
  | segChars :: rest, found, matched, kept =>
    let seg := String.ofList segChars
    let keepSeg :=
      let t := trimAsciiWs seg
      if t.isEmpty then kept else t :: kept
    match parseCookiePairChars? segChars with
    | some (name, encVal) =>
      if name == cookieName then
        if found.isSome then .error "duplicate session cookie"
        else match decodeCookieValue maxB encVal with
          | .error msg => .error msg
          | .ok val => stripCookieSegs cookieName maxB rest (some val) true kept
      else stripCookieSegs cookieName maxB rest found matched keepSeg
    | none => stripCookieSegs cookieName maxB rest found matched keepSeg

/-- Strip `cookieName` from one `Cookie` header value, preserving `raw` verbatim when absent and
returning `none` when no other non-empty segments remain. -/
def stripCookieFromHeader (cookieName : String) (maxB : Option Nat)
    (prev : Option String) (raw : String) : Except String (Option String × Option String) := do
  let (found, matched, kept) ←
    stripCookieSegs cookieName maxB (splitCharsOn ';' raw.toList) prev false []
  if !matched then return (found, some raw)
  else return (found, if kept.isEmpty then none else some (String.intercalate "; " kept))

end CookieInternal

/-- Format trailing `Set-Cookie` attribute segments with sanitized `Path` and `Domain`. -/
def CookieAttrs.toAttrSegs (attrs : CookieAttrs) : List String :=
  (attrs.path.map (fun p ↦ "Path=" ++ CookieInternal.sanitizeCookieAttrValue p) |>.toList) ++
  (attrs.domain.map (fun d ↦ "Domain=" ++ CookieInternal.sanitizeCookieAttrValue d) |>.toList) ++
  (attrs.maxAge.map (fun a ↦ "Max-Age=" ++ Int.repr a) |>.toList) ++
  (if attrs.httpOnly then ["HttpOnly"] else []) ++
  (if attrs.secure then ["Secure"] else []) ++
  (attrs.sameSite.map (fun s ↦ "SameSite=" ++ s.toAttrString) |>.toList)

/-- Render a `Set-Cookie` header value with a percent-encoded value and sanitized attributes.
Callers constructing headers from untrusted names must check `validCookieName sc.name`. -/
def SetCookie.encodeHeader (sc : SetCookie) : String :=
  let base := sc.name ++ "=" ++ percentEncode sc.value
  match sc.attrs.toAttrSegs with
  | [] => base
  | segs => base ++ "; " ++ String.intercalate "; " segs

/-- HTTP session-cookie transport configuration. -/
structure CookieConfig where
  /-- Cookie name carrying the session token (must satisfy `validCookieName`). -/
  cookieName : String := "session"
  /-- `Set-Cookie` attributes applied when emitting successor session tokens. -/
  attrs : CookieAttrs := {}
  /-- Response header tagging protocol-level authentication errors. -/
  authErrorHeader : String := "x-auth-error"
  /-- Optional upper bound on decoded session token byte length (raw input capped at `3 * m`). -/
  maxTokenBytes? : Option Nat := some 4096
  deriving DecidableEq, Repr

/-- Validate that `cfg.cookieName` is an RFC 9110 token and `cfg.authErrorHeader` is a valid
header name distinct from `cookie`, `set-cookie`, `allow`, and `www-authenticate`. -/
def CookieConfig.isValid (cfg : CookieConfig) : Bool :=
  let errH := normalizeHeaderName cfg.authErrorHeader
  validCookieName cfg.cookieName && isValidHeaderName cfg.authErrorHeader &&
    errH != "set-cookie" && errH != "cookie" && errH != "allow" && errH != "www-authenticate"

/-- Project a `CookieConfig` onto its shared `AuthErrorConfig` (omitting `WWW-Authenticate`). -/
def CookieConfig.toErrorConfig (cfg : CookieConfig) : AuthErrorConfig :=
  { authErrorHeader := cfg.authErrorHeader, challengeScheme? := none }

/-- Parse a single `name=value` cookie pair, trimming ASCII whitespace and validating `name`. -/
def parseCookiePair? (raw : String) : Option (String × String) :=
  CookieInternal.parseCookiePairChars? raw.toList

/-- Parse the leading raw `name=value` pair from a `Set-Cookie` header value. -/
def SetCookie.parseHead? (raw : String) : Option (String × String) :=
  let headChars := match splitFirstChar ';' raw.toList with
    | some (h, _) => h
    | none => raw.toList
  CookieInternal.parseCookiePairChars? headChars

/-- Parse and percent-decode the leading `name=value` pair from a `Set-Cookie` header, bounding
raw `encVal` length to `3 * m` before decoding when `maxTokenBytes? = some m` (default `4096`). -/
def SetCookie.decodeNameValue (raw : String) (maxTokenBytes? : Option Nat := some 4096) :
    Except String (String × String) :=
  match SetCookie.parseHead? raw with
  | none => .error "malformed Set-Cookie name=value"
  | some (name, encVal) => (decodeCookieValue maxTokenBytes? encVal).map (name, ·)

/-- Extract and remove a unique `Set-Cookie` header named `cookieName`, rejecting duplicates
and applying `maxTokenBytes?` (default `4096`) only to the matching cookie. -/
def extractMatchingSetCookie (headers : List (String × String)) (cookieName : String)
    (maxTokenBytes? : Option Nat := some 4096) :
    Except String (Option String × List (String × String)) :=
  go cookieName maxTokenBytes? headers none []
where
  /-- Tail-recursive scan enforcing uniqueness across all `Set-Cookie` headers. -/
  go (cookieName : String) (maxB : Option Nat) : List (String × String) →
      Option String → List (String × String) →
      Except String (Option String × List (String × String))
    | [], found, acc => .ok (found, acc.reverse)
    | (k, v) :: rest, found, acc =>
      if normalizeHeaderName k == "set-cookie" then
        match SetCookie.parseHead? v with
        | some (scName, encVal) =>
          if scName == cookieName then
            if found.isSome then .error "duplicate Set-Cookie header"
            else match decodeCookieValue maxB encVal with
              | .error msg => .error msg
              | .ok val => go cookieName maxB rest (some val) acc
          else go cookieName maxB rest found ((k, v) :: acc)
        | none => go cookieName maxB rest found ((k, v) :: acc)
      else go cookieName maxB rest found ((k, v) :: acc)

/-- Scan all `Cookie` request headers for `cookieName`, rejecting duplicate occurrences and
bounding raw value length to `3 * m` before `percentDecode` (`m` after, default `4096`). Non-target
segments are preserved; a `Cookie` header containing only `cookieName` is dropped completely. -/
def extractSessionCookie (headers : List (String × String)) (cookieName : String)
    (maxTokenBytes? : Option Nat := some 4096) :
    Except String (Option String × List (String × String)) :=
  go cookieName maxTokenBytes? headers none []
where
  /-- Tail-recursive scan over all request headers. -/
  go (cookieName : String) (maxB : Option Nat) : List (String × String) →
      Option String → List (String × String) →
      Except String (Option String × List (String × String))
    | [], found, acc => .ok (found, acc.reverse)
    | (k, v) :: rest, found, acc =>
      if normalizeHeaderName k == "cookie" then
        match CookieInternal.stripCookieFromHeader cookieName maxB found v with
        | .error msg => .error msg
        | .ok (found', none) => go cookieName maxB rest found' acc
        | .ok (found', some v') => go cookieName maxB rest found' ((k, v') :: acc)
      else go cookieName maxB rest found ((k, v) :: acc)

/-- Parse and strip the session cookie named `cfg.cookieName` from an incoming `HttpRequest`.
Empty cookie values (e.g. `session=`) fail closed as malformed tokens rather than absent. -/
def parseCookieRequest {Tok : Type} (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    (req : HttpRequest HttpBody) : Except String (TokenEnvelope Tok (HttpRequest HttpBody)) := do
  if !cfg.isValid then
    .error "invalid session cookie configuration"
  let (tok?, stripped) ← extractSessionCookie req.headers cfg.cookieName cfg.maxTokenBytes?
  match tok? with
  | none => .ok ⟨none, { req with headers := stripped }⟩
  | some rawTok =>
    match tokCodec.ofText rawTok with
    | .error msg => .error s!"malformed session token: {msg}"
    | .ok tok => .ok ⟨some tok, { req with headers := stripped }⟩

/-- Inject an outbound session cookie named `cfg.cookieName` onto an `HttpRequest`. Leaves `body`
unchanged if `cfg.isValid` is `false`. -/
def encodeCookieRequest {Tok : Type} (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    (env : TokenEnvelope Tok (HttpRequest HttpBody)) : HttpRequest HttpBody :=
  match env.token with
  | none => env.body
  | some tok =>
    if !cfg.isValid then env.body
    else
      let val := cfg.cookieName ++ "=" ++ percentEncode (tokCodec.toText tok)
      { env.body with headers := ("cookie", val) :: env.body.headers }

/-- Attach a newly minted successor session token as a `Set-Cookie` response header. Leaves `body`
unchanged if `cfg.isValid` is `false`. -/
def attachCookieToken {Tok : Type} (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    (acc : TokenReply Tok (HttpResponse HttpBody)) : HttpResponse HttpBody :=
  match acc.newToken with
  | none => acc.body
  | some tok =>
    if !cfg.isValid then acc.body
    else
      let sc : SetCookie :=
        { name := cfg.cookieName, value := tokCodec.toText tok, attrs := cfg.attrs }
      { acc.body with headers := ("set-cookie", sc.encodeHeader) :: acc.body.headers }

/-- Extract and decode a successor session cookie from a non-error `HttpResponse`. Empty cookie
values (e.g. `session=; Max-Age=0`) fail closed as malformed tokens. -/
def extractCookieToken {Tok : Type} (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    (resp : HttpResponse HttpBody) :
    Except (AuthError String RouteError) (TokenReply Tok (HttpResponse HttpBody)) :=
  if !cfg.isValid then
    .error (.badToken "invalid session cookie configuration")
  else
    match extractMatchingSetCookie resp.headers cfg.cookieName cfg.maxTokenBytes? with
    | .error msg => .error (.badToken msg)
    | .ok (none, stripped) => .ok ⟨{ resp with headers := stripped }, none⟩
    | .ok (some rawTok, stripped) =>
      match tokCodec.ofText rawTok with
      | .ok tok => .ok ⟨{ resp with headers := stripped }, some tok⟩
      | .error msg => .error (.badToken s!"malformed response token: {msg}")

/-- `HttpTokenTransport` for RFC 6265 `Cookie` / `Set-Cookie` session transport.
Callers decoding responses directly should use `decodeCookieResponse` (which rejects invalid
`cfg` before checking `authErrorHeader`), whereas `cookieClientLens` and `cookieClientMiddleware`
already route through `decodeCookieResponse`. -/
def CookieConfig.transport {Tok : Type} (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok) :
    HttpTokenTransport Tok where
  errorCfg := cfg.toErrorConfig
  parseRequest := parseCookieRequest cfg tokCodec
  encodeRequest := encodeCookieRequest cfg tokCodec
  attachToken := attachCookieToken cfg tokCodec
  extractToken := extractCookieToken cfg tokCodec

/-- Decode a wire `HttpResponse` using shared `authErrorHeader` decoding and `Set-Cookie`,
rejecting invalid `CookieConfig` before inspecting `authErrorHeader`. -/
def decodeCookieResponse {Tok : Type} (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    (resp : HttpResponse HttpBody) :
    Except (AuthError String RouteError) (TokenReply Tok (HttpResponse HttpBody)) :=
  if !cfg.isValid then .error (.badToken "invalid session cookie configuration")
  else (cfg.transport tokCodec).decodeResponse resp

/-- Server-side HTTP session-cookie middleware bridging `HttpWire HttpBody` onto `AuthWire`. -/
def cookieServerMiddleware {S Tok TokErr : Type}
    (api : ApiSpec S S) (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok) :
    Middleware (HttpWire HttpBody)
      (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) TokErr RouteError) :=
  (cfg.transport tokCodec).serverMiddleware api

/-- Polynomial lens embedding client `TokenEnvelope` requests onto session cookies. -/
def cookieClientLens {Tok : Type} (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok) :
    Lens (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)
      (HttpWire HttpBody) where
  toFunA := encodeCookieRequest cfg tokCodec
  toFunB _ resp := decodeCookieResponse cfg tokCodec resp

/-- Client-side HTTP session-cookie middleware bridging `AuthWire` onto `HttpWire HttpBody`. -/
def cookieClientMiddleware {Tok : Type} (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok) :
    Middleware (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody) String RouteError)
      (HttpWire HttpBody) :=
  Middleware.ofLens (cookieClientLens cfg tokCodec)

/-! ## Percent-encoding bound, soundness, and charge-bound theorems -/

private theorem hexDigit_toNat_lt_128 (n : Nat) : (hexDigit n).toNat < 128 := by
  unfold hexDigit
  split_ifs with h1 h2
  · have hv : (48 + n).isValidChar := Or.inl (by omega)
    simp only [Char.ofNat, hv, ↓reduceDIte, Char.toNat, Char.ofNatAux]
    simp; omega
  · have hv : (55 + n).isValidChar := Or.inl (by omega)
    simp only [Char.ofNat, hv, ↓reduceDIte, Char.toNat, Char.ofNatAux]
    simp; omega
  · decide

private theorem percentEncodeBytes_ascii :
    ∀ (bs : List UInt8) (c : Char), c ∈ percentEncodeBytes bs → c.toNat < 128
  | [], _, h => by simp [percentEncodeBytes] at h
  | b :: bs, c, h => by
    simp only [percentEncodeBytes] at h
    by_cases hu : isUnreserved b = true
    · simp only [hu, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · have hlt : b.toNat < 128 := (isUnreserved_spec b hu).1
        have hv : b.toNat.isValidChar := Or.inl (by omega)
        simpa [Char.ofNat, hv] using hlt
      · exact percentEncodeBytes_ascii bs c h
    · simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | rfl | rfl | h
      · decide
      · exact hexDigit_toNat_lt_128 (b.toNat / 16)
      · exact hexDigit_toNat_lt_128 (b.toNat % 16)
      · exact percentEncodeBytes_ascii bs c h

private theorem percentEncodeBytes_length_le :
    ∀ bs : List UInt8, (percentEncodeBytes bs).length ≤ 3 * bs.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    have ih := percentEncodeBytes_length_le bs
    simp only [percentEncodeBytes, List.length_cons]
    split <;> simp <;> omega

private theorem utf8ByteSize_ofList_le_length :
    ∀ (cs : List Char), (∀ c ∈ cs, c.toNat < 128) →
      (String.ofList cs).utf8ByteSize ≤ cs.length
  | [], _ => by simp
  | c :: cs, h => by
    have hlt := h c List.mem_cons_self
    have hc : c.utf8Size = 1 := by
      have hle : c.val ≤ UInt32.ofNatLT 127 (by decide) :=
        UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt_succ hlt)
      unfold Char.utf8Size; dsimp only; exact ite_eq_left hle
    have ih := utf8ByteSize_ofList_le_length cs (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, hc,
      List.length_cons]
    omega

/-- Percent-encoding expands UTF-8 byte length by at most a factor of `3`. -/
theorem percentEncode_utf8ByteSize_le (s : String) :
    (percentEncode s).utf8ByteSize ≤ 3 * s.utf8ByteSize := by
  have h1 := utf8ByteSize_ofList_le_length (percentEncodeBytes s.toUTF8.data.toList)
    (percentEncodeBytes_ascii s.toUTF8.data.toList)
  have h2 := percentEncodeBytes_length_le s.toUTF8.data.toList
  have h3 : s.toUTF8.data.toList.length = s.utf8ByteSize := by
    rw [Array.length_toList, ← ByteArray.size, String.toUTF8_eq_toByteArray,
      String.size_toByteArray]
  unfold percentEncode; omega

private theorem trimAsciiWs_eq_self (s : String)
    (h : ∀ c ∈ s.toList, isAsciiWs c = false) : trimAsciiWs s = s := by
  have hd : ∀ xs : List Char, (∀ c ∈ xs, isAsciiWs c = false) → xs.dropWhile isAsciiWs = xs
    | [], _ => rfl
    | c :: _, hx => by simp [List.dropWhile, hx c List.mem_cons_self]
  simp [trimAsciiWs, hd _ h, hd _ fun c hc ↦ h c (List.mem_reverse.mp hc)]

private theorem no_ws_percentEncode (s : String) :
    ∀ c ∈ (percentEncode s).toList, isAsciiWs c = false := by
  intro c hc; by_contra h
  have hws : isAsciiWs c = true := Bool.eq_true_of_not_eq_false h
  simp only [isAsciiWs, Bool.or_eq_true, beq_iff_eq] at hws
  rcases hws with ((rfl | rfl) | rfl) | rfl
  · exact char_not_mem_percentEncode ' ' (by decide) s hc
  · exact char_not_mem_percentEncode '\t' (by decide) s hc
  · exact char_not_mem_percentEncode '\r' (by decide) s hc
  · exact char_not_mem_percentEncode '\n' (by decide) s hc

private theorem validCookieName_props {name : String} (h : validCookieName name = true) :
    ∀ c ∈ name.toList, c ≠ '=' ∧ c ≠ ';' ∧ c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  simp only [validCookieName, isValidHttpToken, Bool.and_eq_true, List.all_eq_true] at h
  intro c hc; have hch := h.2 c hc
  have hne : ∀ x : Char, Std.Http.Internal.Char.tchar x = false → c ≠ x :=
    fun x hx heq ↦ by subst heq; simp [hx] at hch
  exact ⟨hne '=' (by decide), hne ';' (by decide), hne ' ' (by decide),
    hne '\t' (by decide), hne '\r' (by decide), hne '\n' (by decide)⟩

private theorem no_ws_validCookieName {name : String} (hn : validCookieName name = true) :
    ∀ c ∈ name.toList, isAsciiWs c = false := fun c hc ↦ by
  obtain ⟨_, _, hsp, htb, hcr, hlf⟩ := validCookieName_props hn c hc
  simp [isAsciiWs, hsp, htb, hcr, hlf]

private theorem no_semi_in_cookie_line {name val : String} (hn : validCookieName name = true) :
    ';' ∉ (name ++ "=" ++ percentEncode val).toList := by
  simp only [String.toList_append, List.mem_append, not_or]
  exact ⟨⟨fun hm ↦ (validCookieName_props hn ';' hm).2.1 rfl, by decide⟩,
    char_not_mem_percentEncode ';' (by decide) val⟩

private theorem parseCookiePairChars?_cookie_line {name val : String}
    (hn : validCookieName name = true) :
    CookieInternal.parseCookiePairChars? (name ++ "=" ++ percentEncode val).toList =
      some (name, percentEncode val) := by
  have hlist : (name ++ "=" ++ percentEncode val).toList =
      name.toList ++ '=' :: (percentEncode val).toList := by
    simp [String.toList_append, List.append_assoc]
  unfold CookieInternal.parseCookiePairChars?
  rw [hlist, splitFirstChar_append_sep '=' name.toList (percentEncode val).toList
    (fun hm ↦ (validCookieName_props hn '=' hm).1 rfl)]
  simp [String.ofList_toList, trimAsciiWs_eq_self _ (no_ws_validCookieName hn),
    trimAsciiWs_eq_self _ (no_ws_percentEncode val), hn]

private theorem decodeCookieValue_percentEncode (maxB : Option Nat) (v : String)
    (hSize : maxB.any (v.utf8ByteSize > ·) = false) :
    decodeCookieValue maxB (percentEncode v) = .ok v := by
  have hEnc : maxB.any ((percentEncode v).utf8ByteSize > 3 * ·) = false := by
    cases maxB with
    | none => rfl
    | some m =>
      simp only [Option.any_some, decide_eq_false_iff_not, Nat.not_lt] at hSize ⊢
      exact Nat.le_trans (percentEncode_utf8ByteSize_le v) (Nat.mul_le_mul_left 3 hSize)
  simp [decodeCookieValue, hEnc, percentDecode_percentEncode, hSize]

private theorem cookieConfig_isValid_name {cfg : CookieConfig} (h : cfg.isValid = true) :
    validCookieName cfg.cookieName = true := by
  simp only [CookieConfig.isValid, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

private theorem cookieConfig_isValid_ne_setCookie {cfg : CookieConfig} (h : cfg.isValid = true) :
    normalizeHeaderName cfg.authErrorHeader ≠ "set-cookie" := by
  simp only [CookieConfig.isValid, Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.1.1.2

private theorem extractSessionCookie_go_of_none (cookieName : String) (maxB : Option Nat) :
    ∀ (hs acc : List (String × String)) (found : Option String),
      lookupHeader hs "cookie" = none →
      extractSessionCookie.go cookieName maxB hs found acc = .ok (found, acc.reverse ++ hs)
  | [], acc, found, _ => by simp [extractSessionCookie.go]
  | (k, v) :: rest, acc, found, h => by
    have hnorm : normalizeHeaderName "cookie" = "cookie" := by decide
    have hne : normalizeHeaderName k ≠ "cookie" := fun heq ↦ by
      simp [lookupHeader, heq, hnorm] at h
    have hrest : lookupHeader rest "cookie" = none := by
      rw [lookupHeader_cons_of_ne v rest (by simpa [hnorm] using hne)] at h; exact h
    simp [extractSessionCookie.go, hne,
      extractSessionCookie_go_of_none cookieName maxB rest ((k, v) :: acc) found hrest]

private theorem extractMatchingSetCookie_go_of_none (cookieName : String) (maxB : Option Nat) :
    ∀ (hs acc : List (String × String)) (found : Option String),
      lookupHeader hs "set-cookie" = none →
      extractMatchingSetCookie.go cookieName maxB hs found acc = .ok (found, acc.reverse ++ hs)
  | [], acc, found, _ => by simp [extractMatchingSetCookie.go]
  | (k, v) :: rest, acc, found, h => by
    have hnorm : normalizeHeaderName "set-cookie" = "set-cookie" := by decide
    have hne : normalizeHeaderName k ≠ "set-cookie" := fun heq ↦ by
      simp [lookupHeader, heq, hnorm] at h
    have hrest : lookupHeader rest "set-cookie" = none := by
      rw [lookupHeader_cons_of_ne v rest (by simpa [hnorm] using hne)] at h; exact h
    simp [extractMatchingSetCookie.go, hne,
      extractMatchingSetCookie_go_of_none cookieName maxB rest ((k, v) :: acc) found hrest]

section Laws

variable {S Tok TokErr : Type} {Valid : Tok → Prop}

/-- `cookieServerMiddleware` invokes `AuthWire` at most once per HTTP request. -/
theorem cookieServerMiddleware_withinCharge
    (api : ApiSpec S S) (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok) :
    (cookieServerMiddleware (TokErr := TokErr) api cfg tokCodec).WithinCharge
      (fun _ ↦ 1) (fun _ ↦ 1) :=
  (cfg.transport tokCodec).serverMiddleware_withinCharge api

/-- `cookieClientMiddleware` issues exactly one `HttpWire` request per envelope. -/
theorem cookieClientMiddleware_withinCharge (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok) :
    (cookieClientMiddleware cfg tokCodec).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) :=
  Handler.withinCharge_ofLens (cookieClientLens cfg tokCodec) (fun _ ↦ 1)

/-- Round-trip: parsing an encoded session-cookie request recovers `env` for any
`BoundedLawful` token codec (`SealedToken`, `KeyedToken`, etc.). -/
theorem parseCookieRequest_encodeCookieRequest (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    [tokCodec.BoundedLawful Valid] (hCfg : cfg.isValid = true)
    (env : TokenEnvelope Tok (HttpRequest HttpBody))
    (hValid : ∀ t, env.token = some t → Valid t)
    (hNoCookie : lookupHeader env.body.headers "cookie" = none)
    (hTokSize : ∀ t, env.token = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false) :
    parseCookieRequest cfg tokCodec (encodeCookieRequest cfg tokCodec env) = .ok env := by
  have hName := cookieConfig_isValid_name hCfg
  rcases env with ⟨_ | tok, body⟩
  · have he := extractSessionCookie_go_of_none cfg.cookieName cfg.maxTokenBytes?
      body.headers [] none hNoCookie
    simp [encodeCookieRequest, parseCookieRequest, extractSessionCookie, hCfg, he,
      bind, Except.bind]
  · have hnorm : normalizeHeaderName "cookie" = "cookie" := by decide
    have hsplit : splitCharsOn ';'
        (cfg.cookieName ++ "=" ++ percentEncode (tokCodec.toText tok)).toList =
        [(cfg.cookieName ++ "=" ++ percentEncode (tokCodec.toText tok)).toList] :=
      splitCharsOn_of_not_mem ';' _ (no_semi_in_cookie_line hName)
    have hstrip : CookieInternal.stripCookieFromHeader cfg.cookieName cfg.maxTokenBytes? none
        (cfg.cookieName ++ "=" ++ percentEncode (tokCodec.toText tok)) =
        .ok (some (tokCodec.toText tok), none) := by
      unfold CookieInternal.stripCookieFromHeader
      rw [hsplit, CookieInternal.stripCookieSegs]
      dsimp only
      rw [parseCookiePairChars?_cookie_line hName]
      simp [CookieInternal.stripCookieSegs,
        decodeCookieValue_percentEncode cfg.maxTokenBytes? _ (hTokSize tok rfl),
        bind, Except.bind, pure, Except.pure]
    have he := extractSessionCookie_go_of_none cfg.cookieName cfg.maxTokenBytes?
      body.headers [] (some (tokCodec.toText tok)) hNoCookie
    have hof := PolyFunServer.Seal.TokenTextCodec.BoundedLawful.ofText_toText
      (codec := tokCodec) tok (hValid tok rfl)
    simp [encodeCookieRequest, parseCookieRequest, extractSessionCookie,
      extractSessionCookie.go, hCfg, hnorm, hstrip, he, hof, bind, Except.bind]

private theorem parseHead?_encodeHeader (sc : SetCookie) (hName : validCookieName sc.name = true) :
    SetCookie.parseHead? sc.encodeHeader = some (sc.name, percentEncode sc.value) := by
  unfold SetCookie.parseHead? SetCookie.encodeHeader
  cases hsegs : sc.attrs.toAttrSegs with
  | nil =>
    have hsplit := splitFirstChar_eq_none_of_not_mem ';'
      (sc.name ++ "=" ++ percentEncode sc.value).toList (no_semi_in_cookie_line hName)
    dsimp only; rw [hsplit, parseCookiePairChars?_cookie_line hName]
  | cons s ss =>
    dsimp only
    have hlist : (sc.name ++ "=" ++ percentEncode sc.value ++ "; " ++
        String.intercalate "; " (s :: ss)).toList =
        (sc.name ++ "=" ++ percentEncode sc.value).toList ++
          ';' :: (' ' :: (String.intercalate "; " (s :: ss)).toList) := by
      simp [String.toList_append, List.append_assoc]
    rw [hlist, splitFirstChar_append_sep ';' _ _ (no_semi_in_cookie_line hName),
      parseCookiePairChars?_cookie_line hName]

/-- Round-trip: decoding an accepted HTTP response attached by `attachCookieToken` recovers
`acc` for any `BoundedLawful` token codec (`SealedToken`, `KeyedToken`, etc.). -/
theorem decodeCookieResponse_attachCookieToken (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    [tokCodec.BoundedLawful Valid] (hCfg : cfg.isValid = true)
    (acc : TokenReply Tok (HttpResponse HttpBody))
    (hValid : ∀ t, acc.newToken = some t → Valid t)
    (hNoErr : lookupHeader acc.body.headers cfg.authErrorHeader = none)
    (hNoSC : lookupHeader acc.body.headers "set-cookie" = none)
    (hNewTokSize : ∀ t, acc.newToken = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false) :
    decodeCookieResponse cfg tokCodec (attachCookieToken cfg tokCodec acc) = .ok acc := by
  have hName := cookieConfig_isValid_name hCfg
  have hDistinct := cookieConfig_isValid_ne_setCookie hCfg
  rcases acc with ⟨body, _ | tok⟩
  · have hm := extractMatchingSetCookie_go_of_none cfg.cookieName cfg.maxTokenBytes?
      body.headers [] none hNoSC
    simp [decodeCookieResponse, HttpTokenTransport.decodeResponse, decodeAuthErrorHeader,
      attachCookieToken, CookieConfig.transport, extractCookieToken,
      CookieConfig.toErrorConfig, hCfg, hNoErr, extractMatchingSetCookie, hm]
  · have hnormSC : normalizeHeaderName "set-cookie" = "set-cookie" := by decide
    have hErrNone : lookupHeader
        (("set-cookie", SetCookie.encodeHeader
          { name := cfg.cookieName, value := tokCodec.toText tok, attrs := cfg.attrs }) ::
          body.headers) cfg.authErrorHeader = none := by
      rw [lookupHeader_cons_of_ne _ _ (by simpa [hnormSC] using Ne.symm hDistinct)]; exact hNoErr
    have hhead := parseHead?_encodeHeader
      { name := cfg.cookieName, value := tokCodec.toText tok, attrs := cfg.attrs } hName
    have hm := extractMatchingSetCookie_go_of_none cfg.cookieName cfg.maxTokenBytes?
      body.headers [] (some (tokCodec.toText tok)) hNoSC
    have hof := PolyFunServer.Seal.TokenTextCodec.BoundedLawful.ofText_toText
      (codec := tokCodec) tok (hValid tok rfl)
    simp [decodeCookieResponse, HttpTokenTransport.decodeResponse, decodeAuthErrorHeader,
      attachCookieToken, CookieConfig.transport, extractCookieToken,
      CookieConfig.toErrorConfig, hCfg, hErrNone, extractMatchingSetCookie,
      extractMatchingSetCookie.go, hnormSC, hhead,
      decodeCookieValue_percentEncode cfg.maxTokenBytes? _ (hNewTokSize tok rfl), hm, hof]

private theorem cookieClientMiddleware_eq_wire (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    (hCfg : cfg.isValid = true) :
    cookieClientMiddleware cfg tokCodec = (cfg.transport tokCodec).clientMiddleware := by
  have hDec : (fun (_ : TokenEnvelope Tok (HttpRequest HttpBody)) r ↦
      decodeCookieResponse cfg tokCodec r) =
      (fun _ r ↦ (cfg.transport tokCodec).decodeResponse r) := by
    funext _ r; simp [decodeCookieResponse, hCfg]
  simp only [cookieClientMiddleware, cookieClientLens, HttpTokenTransport.clientMiddleware,
    HttpTokenTransport.clientLens, hDec, CookieConfig.transport]

/-- General one-step evaluation law for `cookieClientMiddleware` composed over
`cookieServerMiddleware` in any lawful monad `m`. -/
theorem cookieClient_wrap_cookieServer_wrap {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec S S) (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    [tokCodec.BoundedLawful Valid] (hCfg : cfg.isValid = true)
    (srv : Handler m (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    (env : TokenEnvelope Tok (HttpRequest HttpBody))
    (hValid : ∀ t, env.token = some t → Valid t)
    (hNoCookie : lookupHeader env.body.headers "cookie" = none)
    (hTokSize : ∀ t, env.token = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false) :
    ((cookieClientMiddleware cfg tokCodec).andThen
      (cookieServerMiddleware api cfg tokCodec)).wrap srv env =
      (srv env) >>= fun
        | .error err =>
          pure (decodeCookieResponse cfg tokCodec
            (authErrorToHttpResponseWithHint (RouteTrie.compile api).routeHintIgnoringGuards
              cfg.toErrorConfig env.token.isSome env.body err))
        | .ok acc =>
          pure (decodeCookieResponse cfg tokCodec (attachCookieToken cfg tokCodec acc)) := by
  rw [cookieClientMiddleware_eq_wire cfg tokCodec hCfg]
  have hEq : ∀ r, (cfg.transport tokCodec).decodeResponse r =
      decodeCookieResponse cfg tokCodec r := fun r ↦ by simp [decodeCookieResponse, hCfg]
  have h := (cfg.transport tokCodec).client_wrap_server_wrap api srv env
    (parseCookieRequest_encodeCookieRequest cfg tokCodec hCfg env hValid hNoCookie hTokSize)
  simp only [hEq] at h; exact h

/-- **End-to-end session-cookie HTTP round-trip on accepted responses.** -/
theorem cookieClient_wrap_cookieServer_ok {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec S S) (cfg : CookieConfig) (tokCodec : TokenTextCodec Tok)
    [tokCodec.BoundedLawful Valid] (hCfg : cfg.isValid = true)
    (srv : Handler m (AuthWire Tok (HttpRequest HttpBody) (HttpResponse HttpBody)
      TokErr RouteError))
    (env : TokenEnvelope Tok (HttpRequest HttpBody))
    (acc : TokenReply Tok (HttpResponse HttpBody))
    (hValid : ∀ t, env.token = some t → Valid t)
    (hNewValid : ∀ t, acc.newToken = some t → Valid t)
    (hNoCookie : lookupHeader env.body.headers "cookie" = none)
    (hNoErr : lookupHeader acc.body.headers cfg.authErrorHeader = none)
    (hNoSC : lookupHeader acc.body.headers "set-cookie" = none)
    (hTokSize : ∀ t, env.token = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false)
    (hNewTokSize : ∀ t, acc.newToken = some t →
      cfg.maxTokenBytes?.any ((tokCodec.toText t).utf8ByteSize > ·) = false)
    (hok : srv env = pure (.ok acc)) :
    ((cookieClientMiddleware cfg tokCodec).andThen
      (cookieServerMiddleware api cfg tokCodec)).wrap srv env = pure (.ok acc) := by
  rw [cookieClientMiddleware_eq_wire cfg tokCodec hCfg]
  have hDec : (cfg.transport tokCodec).decodeResponse (attachCookieToken cfg tokCodec acc) =
      .ok acc := by
    have h := decodeCookieResponse_attachCookieToken cfg tokCodec hCfg acc hNewValid hNoErr hNoSC
      hNewTokSize
    simpa [decodeCookieResponse, hCfg] using h
  exact (cfg.transport tokCodec).client_wrap_server_ok api srv env acc
    (parseCookieRequest_encodeCookieRequest cfg tokCodec hCfg env hValid hNoCookie hTokSize)
    hDec hok

end Laws

end PolyFunServer.Auth
