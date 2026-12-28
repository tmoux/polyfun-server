module

public import PolyFunServer.Api.Error
public import PolyFunServer.Schema.Soundness

/-!
# HTTP cookies (`Cookie` and `Set-Cookie`)

Defines RFC 6265 cookie types (`SameSite`, `CookieAttrs`, `SetCookie`), RFC 9110 `tchar`-validated
cookie names (`CookieName`), `Cookie` header parsing and lookup across multiple `Cookie` header
lines, `Set-Cookie` encoding/decoding with percent-encoded values (reusing
`PolyFunServer.Schema.UrlCodec`), and kernel-verified lookup round-trip lemmas.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-- RFC 6265bis `SameSite` cookie attribute. -/
inductive SameSite : Type where
  /-- Sent only in same-site contexts (`SameSite=Strict`). -/
  | strict
  /-- Sent on top-level cross-site navigations (`SameSite=Lax`). -/
  | lax
  /-- Sent in all contexts (`SameSite=None`). -/
  | none
  deriving DecidableEq, BEq, Repr

namespace SameSite

/-- Format a `SameSite` value as its wire attribute string. -/
def toAttrString : SameSite → String
  | .strict => "Strict"
  | .lax => "Lax"
  | .none => "None"

/-- Parse a `SameSite` attribute value ASCII case-insensitively. -/
def ofAttrString? (s : String) : Option SameSite :=
  match asciiToLower (trimAsciiWs s) with
  | "strict" => some .strict
  | "lax" => some .lax
  | "none" => some .none
  | _ => Option.none

/-- Parsing a formatted `SameSite` attribute recovers the original value. -/
@[simp] theorem ofAttrString_toAttrString (s : SameSite) :
    ofAttrString? s.toAttrString = some s := by
  cases s <;> decide

end SameSite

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

/-- Validate a cookie name: non-empty and consisting solely of RFC 9110 `tchar` characters. -/
abbrev validCookieName : String → Bool :=
  validHttpToken

/-- Validated non-empty RFC 9110 `tchar` cookie name. Synthesizes lawful `HasAtom` and
`HasSchema` instances automatically via the generic subtype instances. -/
abbrev CookieName : Type :=
  { s : String // validCookieName s = true }

/-- Validate a `Set-Cookie` attribute value (`Path` or `Domain`): free of `;`, CR, LF, and CTLs. -/
def validCookieAttrValue (s : String) : Bool :=
  s.toList.all fun c ↦
    let n := c.toNat
    n ≥ 0x20 && n ≠ 0x7F && c != ';'

/-- Strip `;`, CR, LF, and ASCII CTLs from a cookie attribute value to prevent header injection
in total encoders. -/
def sanitizeCookieAttrValue (s : String) : String :=
  String.ofList (s.toList.filter fun c ↦
    let n := c.toNat
    n ≥ 0x20 && n ≠ 0x7F && c != ';')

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
  (splitOnChar ';' raw.toList).filterMap fun seg ↦
    parseCookiePair? (String.ofList seg)

/-- Look up the first cookie named `name` across all `Cookie` request headers. -/
def lookupCookie (headers : List (String × String)) (name : String) : Option String :=
  (lookupHeaderAll headers "cookie").findSome? fun raw ↦
    ((parseCookieHeader raw).find? fun p ↦ p.1 == name).map Prod.snd

/-- Format the trailing `Set-Cookie` attribute segments, sanitizing `path` and `domain` against
`;`, CR, LF, and CTL injection. -/
def CookieAttrs.toAttrSegs (attrs : CookieAttrs) : List String :=
  (attrs.path.map (fun p ↦ "Path=" ++ sanitizeCookieAttrValue p) |>.toList) ++
  (attrs.domain.map (fun d ↦ "Domain=" ++ sanitizeCookieAttrValue d) |>.toList) ++
  (attrs.maxAge.map (fun a ↦ "Max-Age=" ++ Int.repr a) |>.toList) ++
  (if attrs.httpOnly then ["HttpOnly"] else []) ++
  (if attrs.secure then ["Secure"] else []) ++
  (attrs.sameSite.map (fun s ↦ "SameSite=" ++ s.toAttrString) |>.toList)

/-- Render a `Set-Cookie` header value with a percent-encoded value and sanitized attributes. -/
def SetCookie.encodeHeader (sc : SetCookie) : String :=
  let base := sc.name ++ "=" ++ percentEncode sc.value
  String.intercalate "; " (base :: sc.attrs.toAttrSegs)

/-- Strictly validate and render a `Set-Cookie` header value, failing if `name`, `path`, or
`domain` contains forbidden characters. -/
def SetCookie.encodeHeader? (sc : SetCookie) : Except DecodeError String := do
  if !validCookieName sc.name then
    .error (.invalidValue s!"invalid cookie name '{sc.name}'")
  if let some p := sc.attrs.path then
    if !validCookieAttrValue p then
      .error (.invalidValue s!"invalid cookie Path attribute '{p}'")
  if let some d := sc.attrs.domain then
    if !validCookieAttrValue d then
      .error (.invalidValue s!"invalid cookie Domain attribute '{d}'")
  pure sc.encodeHeader

/-- Parse a single `Set-Cookie` attribute segment into `attrs`. -/
def parseCookieAttr (attrs : CookieAttrs) (rawSeg : String) :
    Except DecodeError CookieAttrs :=
  let seg := trimAsciiWs rawSeg
  if seg.isEmpty then .ok attrs
  else
    match splitFirstChar '=' seg.toList with
    | none =>
      match asciiToLower seg with
      | "httponly" => .ok { attrs with httpOnly := true }
      | "secure" => .ok { attrs with secure := true }
      | _ => .ok attrs
    | some (k, v) =>
      let key := asciiToLower (trimAsciiWs (String.ofList k))
      let val := trimAsciiWs (String.ofList v)
      match key with
      | "path" => .ok { attrs with path := some val }
      | "domain" => .ok { attrs with domain := some val }
      | "max-age" => (parseStrictInt val).map fun n ↦ { attrs with maxAge := some n }
      | "samesite" =>
        match SameSite.ofAttrString? val with
        | some ss => .ok { attrs with sameSite := some ss }
        | none => .error (.parseError "SameSite" val)
      | _ => .ok attrs

/-- Parse a `Set-Cookie` header value into a structured `SetCookie`. -/
def SetCookie.decodeHeader (raw : String) : Except DecodeError SetCookie :=
  match splitOnChar ';' raw.toList with
  | [] => .error (.parseError "Set-Cookie" raw)
  | headChars :: attrSegs =>
    match parseCookiePair? (String.ofList headChars) with
    | none => .error (.parseError "Set-Cookie name=value" (String.ofList headChars))
    | some (name, encVal) => do
      let val ← percentDecode encVal
      let initAttrs : CookieAttrs :=
        { path := none, httpOnly := false, secure := false, sameSite := none }
      let attrs ← attrSegs.foldlM (init := initAttrs) fun acc seg ↦
        parseCookieAttr acc (String.ofList seg)
      pure { name := name, value := val, attrs := attrs }

/-- Parse only the leading `name=value` pair from a `Set-Cookie` header value, ignoring
trailing cookie attributes and percent-decoding the value. -/
def SetCookie.decodeNameValue (raw : String) : Except DecodeError (String × String) :=
  let headChars := match splitFirstChar ';' raw.toList with
    | some (h, _) => h
    | none => raw.toList
  match parseCookiePair? (String.ofList headChars) with
  | none => .error (.parseError "Set-Cookie name=value" (String.ofList headChars))
  | some (name, encVal) => (percentDecode encVal).map (name, ·)

/-- Extract and remove the first `Set-Cookie` header whose decoded cookie name equals `name`,
tolerating reordering of `Set-Cookie` headers for distinct cookie names. -/
def extractMatchingSetCookie (headers : List (String × String)) (name : String) :
    Option (String × List (String × String)) :=
  go headers []
where
  /-- Tail-recursive scan stopping at the first matching `Set-Cookie` header. -/
  go : List (String × String) → List (String × String) →
      Option (String × List (String × String))
    | [], _ => none
    | (k, v) :: rest, acc =>
      if normalizeHeaderName k == "set-cookie" then
        match SetCookie.decodeNameValue v with
        | .ok (scName, scVal) =>
          if scName == name then some (scVal, acc.reverse ++ rest)
          else go rest ((k, v) :: acc)
        | .error _ => go rest ((k, v) :: acc)
      else go rest ((k, v) :: acc)

/-! ## Proof helpers for percent-encoded delimiters -/

private theorem char_not_mem_percentEncode (c : Char)
    (h : decide (c.toNat < 128) && decide (c ≠ '%') &&
      !(c.isDigit || ('A' ≤ c && c ≤ 'F')) && !isUnreserved (UInt8.ofNat c.toNat)) (s : String) :
    c ∉ (percentEncode s).toList := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hnotUnres : ∀ b : UInt8, isUnreserved b = true → Char.ofNat b.toNat ≠ c := by
    intro b hb heq
    have hlt : b.toNat < 128 := (isUnreserved_spec b hb).1
    have hnat : b.toNat = c.toNat := by
      have hvalid : b.toNat.isValidChar := Or.inl (by omega)
      simpa [Char.ofNat, hvalid] using congrArg Char.toNat heq
    have hbeq : b = UInt8.ofNat c.toNat := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp [UInt8.toNat_ofNat', hnat, Nat.mod_eq_of_lt (show c.toNat < 256 by omega)]
    rw [hbeq, h.2] at hb; cases hb
  simpa [percentEncode] using
    char_not_mem_percentEncodeBytes c h.1.1.2 h.1.2 hnotUnres s.toUTF8.data.toList

/-- `'='` never occurs in `percentEncode s`. -/
theorem eq_not_mem_percentEncode (s : String) : '=' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '=' (by decide) s

/-- `';'` never occurs in `percentEncode s`. -/
theorem semi_not_mem_percentEncode (s : String) : ';' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode ';' (by decide) s

/-- `'&'` never occurs in `percentEncode s`. -/
theorem amp_not_mem_percentEncode (s : String) : '&' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '&' (by decide) s

/-- `'+'` never occurs in `percentEncode s`. -/
theorem plus_not_mem_percentEncode (s : String) : '+' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '+' (by decide) s

/-- `' '` never occurs in `percentEncode s`. -/
theorem space_not_mem_percentEncode (s : String) : ' ' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode ' ' (by decide) s

/-- `'\t'` never occurs in `percentEncode s`. -/
theorem tab_not_mem_percentEncode (s : String) : '\t' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '\t' (by decide) s

/-- `'\r'` never occurs in `percentEncode s`. -/
theorem cr_not_mem_percentEncode (s : String) : '\r' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '\r' (by decide) s

/-- `'\n'` never occurs in `percentEncode s`. -/
theorem lf_not_mem_percentEncode (s : String) : '\n' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '\n' (by decide) s

/-! ## `Cookie` header parsing and lookup soundness -/

private theorem trimAsciiWs_eq_self (s : String)
    (h : ∀ c ∈ s.toList, isAsciiWs c = false) : trimAsciiWs s = s := by
  unfold trimAsciiWs
  have h1 : s.toList.dropWhile isAsciiWs = s.toList := by
    cases hl : s.toList with
    | nil => rfl
    | cons c cs => simp [List.dropWhile, h c (by simp [hl])]
  have h2 : s.toList.reverse.dropWhile isAsciiWs = s.toList.reverse := by
    cases hr : s.toList.reverse with
    | nil => rfl
    | cons c cs => simp [List.dropWhile, h c (List.mem_reverse.mp (by simp [hr]))]
  simp [h1, h2]

private theorem no_ws_percentEncode (s : String) :
    ∀ c ∈ (percentEncode s).toList, isAsciiWs c = false := by
  intro c hc; by_contra h
  have hws : isAsciiWs c = true := Bool.eq_true_of_not_eq_false h
  simp only [isAsciiWs, Bool.or_eq_true, beq_iff_eq] at hws
  rcases hws with ((rfl | rfl) | rfl) | rfl
  · exact space_not_mem_percentEncode s hc
  · exact tab_not_mem_percentEncode s hc
  · exact cr_not_mem_percentEncode s hc
  · exact lf_not_mem_percentEncode s hc

private theorem validCookieName_props {name : String} (h : validCookieName name = true) :
    ∀ c ∈ name.toList, c ≠ '=' ∧ c ≠ ';' ∧ c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  simp only [validCookieName, validHttpToken, Bool.and_eq_true, List.all_eq_true] at h
  intro c hc
  have hch := h.2 c hc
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
    semi_not_mem_percentEncode val⟩

private theorem parseCookiePair?_cookie_line {name val : String}
    (hn : validCookieName name = true) :
    parseCookiePair? (name ++ "=" ++ percentEncode val) = some (name, percentEncode val) := by
  have hlineWs : ∀ c ∈ (name ++ "=" ++ percentEncode val).toList, isAsciiWs c = false := by
    intro c hc; simp only [String.toList_append, List.mem_append] at hc
    rcases hc with (hm | hm) | hm
    · exact no_ws_validCookieName hn c hm
    · have : c = '=' := by simpa using hm
      subst this; decide
    · exact no_ws_percentEncode val c hm
  have hlist : (name ++ "=" ++ percentEncode val).toList =
      name.toList ++ '=' :: (percentEncode val).toList := by
    simp [String.toList_append, List.append_assoc]
  unfold parseCookiePair?
  rw [trimAsciiWs_eq_self _ hlineWs, hlist,
    splitFirstChar_append_sep '=' name.toList (percentEncode val).toList
      (fun hm ↦ (validCookieName_props hn '=' hm).1 rfl)]
  simp [String.ofList_toList, trimAsciiWs_eq_self _ (no_ws_validCookieName hn),
    trimAsciiWs_eq_self _ (no_ws_percentEncode val), hn]

/-- Parsing a single formatted `name=percentEncode(val)` cookie header recovers `[(name, enc)]`. -/
theorem parseCookieHeader_single {name val : String} (hn : validCookieName name = true) :
    parseCookieHeader (name ++ "=" ++ percentEncode val) = [(name, percentEncode val)] := by
  unfold parseCookieHeader
  rw [splitOnChar_of_not_mem ';' _ (no_semi_in_cookie_line hn)]
  simp only [List.filterMap_cons, List.filterMap_nil,
    String.ofList_toList, parseCookiePair?_cookie_line hn]

/-- `"cookie"` is already a normalized lowercase header name. -/
theorem norm_cookie : normalizeHeaderName "cookie" = "cookie" := by decide

/-- Looking up `name` at the head of a formatted `cookie` header returns its encoded value. -/
theorem lookupCookie_cons_cookie_self {name val : String} (hn : validCookieName name = true)
    (rest : List (String × String)) :
    lookupCookie (("cookie", name ++ "=" ++ percentEncode val) :: rest) name =
      some (percentEncode val) := by
  have h := lookupHeaderAll_cons_self "cookie" (name ++ "=" ++ percentEncode val) rest
  rw [norm_cookie] at h
  simp [lookupCookie, h, parseCookieHeader_single hn]

/-- Looking up `name` skips a leading `cookie` header with a different valid cookie name. -/
theorem lookupCookie_cons_cookie_of_ne {k name val : String} (hk : validCookieName k = true)
    (hne : k ≠ name) (rest : List (String × String)) :
    lookupCookie (("cookie", k ++ "=" ++ percentEncode val) :: rest) name =
      lookupCookie rest name := by
  have h := lookupHeaderAll_cons_self "cookie" (k ++ "=" ++ percentEncode val) rest
  rw [norm_cookie] at h
  simp [lookupCookie, h, parseCookieHeader_single hk, beq_eq_false_iff_ne.mpr hne]

/-- Decoding the leading `name=value` pair from `SetCookie.encodeHeader` recovers `(name, value)`
for any valid cookie name, regardless of attributes. -/
theorem SetCookie.decodeNameValue_encodeHeader {sc : SetCookie}
    (hn : validCookieName sc.name = true) :
    SetCookie.decodeNameValue sc.encodeHeader = .ok (sc.name, sc.value) := by
  have hhead : (match splitFirstChar ';' sc.encodeHeader.toList with
      | some (h, _) => h | none => sc.encodeHeader.toList) =
      (sc.name ++ "=" ++ percentEncode sc.value).toList := by
    have hnoSemi := no_semi_in_cookie_line (val := sc.value) hn
    unfold SetCookie.encodeHeader
    cases hts : sc.attrs.toAttrSegs with
    | nil =>
      have hlist : (String.intercalate "; " [sc.name ++ "=" ++ percentEncode sc.value]).toList =
          (sc.name ++ "=" ++ percentEncode sc.value).toList := by
        rw [String.toList_intercalate]; simp [List.intercalate]
      rw [hlist, splitFirstChar_eq_none_of_not_mem ';' _ hnoSemi]
    | cons t ts =>
      have hlist : (String.intercalate "; "
          ((sc.name ++ "=" ++ percentEncode sc.value) :: t :: ts)).toList =
          (sc.name ++ "=" ++ percentEncode sc.value).toList ++
            ';' :: (' ' :: (String.intercalate "; " (t :: ts)).toList) := by
        rw [String.toList_intercalate]; simp [List.intercalate, List.append_assoc]
      rw [hlist, splitFirstChar_append_sep ';' _ _ hnoSemi]
  simp only [SetCookie.decodeNameValue, hhead, String.ofList_toList,
    parseCookiePair?_cookie_line hn, percentDecode_percentEncode, Except.map]

/-- Extracting a matching `Set-Cookie` header at the head recovers the decoded value and tail. -/
@[simp] theorem extractMatchingSetCookie_cons_self {sc : SetCookie}
    (hn : validCookieName sc.name = true) (rest : List (String × String)) :
    extractMatchingSetCookie (("set-cookie", sc.encodeHeader) :: rest) sc.name =
      some (sc.value, rest) := by
  have hnorm : normalizeHeaderName "set-cookie" = "set-cookie" := by decide
  simp [extractMatchingSetCookie, extractMatchingSetCookie.go, hnorm,
    SetCookie.decodeNameValue_encodeHeader hn]

/-- Looking up a cookie skips any non-`cookie` header. -/
theorem lookupCookie_cons_nonCookie {k name : String} (v : String)
    (rest : List (String × String)) (hne : normalizeHeaderName k ≠ "cookie") :
    lookupCookie ((k, v) :: rest) name = lookupCookie rest name := by
  have hne' : normalizeHeaderName k ≠ normalizeHeaderName "cookie" := by
    simpa [norm_cookie] using hne
  simp [lookupCookie, lookupHeaderAll_cons_of_ne v rest hne']

end PolyFunServer.Api
