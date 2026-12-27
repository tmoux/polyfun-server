module

public import PolyFunServer.Api.Error

/-!
# HTTP cookies (`Cookie` and `Set-Cookie`)

Defines RFC 6265 cookie types (`SameSite`, `CookieAttrs`, `SetCookie`), strict cookie-name
validation, `Cookie` header parsing and lookup across multiple `Cookie` header lines,
`Set-Cookie` encoding/decoding with percent-encoded values (reusing `PolyFunServer.Schema`'s
verified `UrlCodec`), and kernel-verified lookup round-trip lemmas.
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

/-- Character allowed in HTTP cookie names (RFC 9110 `tchar`). -/
def isCookieNameChar (c : Char) : Bool :=
  let n := c.toNat
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) ||
    c == '!' || c == '#' || c == '$' || c == '%' || c == '&' || c == '\'' ||
    c == '*' || c == '+' || c == '-' || c == '.' || c == '^' || c == '_' ||
    c == '`' || c == '|' || c == '~'

/-- Validate a cookie name: non-empty and consisting solely of RFC 9110 `tchar` characters. -/
def validCookieName (name : String) : Bool :=
  !name.isEmpty && name.toList.all isCookieNameChar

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
    if c == sep then
      some ([], cs)
    else
      (splitFirstChar sep cs).map fun (l, r) ↦ (c :: l, r)

/-- Parse a single `name=value` cookie pair, trimming surrounding ASCII whitespace. -/
def parseCookiePair? (raw : String) : Option (String × String) :=
  match splitFirstChar '=' (trimAsciiWs raw).toList with
  | none => none
  | some (k, v) =>
    let name := trimAsciiWs (String.ofList k)
    if name.isEmpty then none
    else some (name, trimAsciiWs (String.ofList v))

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
  (attrs.maxAge.map (fun a ↦ "Max-Age=" ++ encodeIntText a) |>.toList) ++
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
  let seg := rawSeg.trimAscii.toString
  if seg.isEmpty then
    .ok attrs
  else
    match splitFirstChar '=' seg.toList with
    | none =>
      match asciiToLower seg with
      | "httponly" => .ok { attrs with httpOnly := true }
      | "secure" => .ok { attrs with secure := true }
      | _ => .ok attrs
    | some (k, v) =>
      let key := asciiToLower (String.ofList k).trimAscii.toString
      let val := (String.ofList v).trimAscii.toString
      match key with
      | "path" => .ok { attrs with path := some val }
      | "domain" => .ok { attrs with domain := some val }
      | "max-age" =>
        match parseStrictInt val with
        | .ok n => .ok { attrs with maxAge := some n }
        | .error e => .error e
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
      let initAttrs : CookieAttrs := { path := none, httpOnly := false, secure := false,
                                       sameSite := none }
      let attrs ← attrSegs.foldlM (init := initAttrs) fun acc seg ↦
        parseCookieAttr acc (String.ofList seg)
      pure { name := name, value := val, attrs := attrs }

/-! ## Proof helpers for percent-encoded delimiters -/

/-- True if character `c` cannot appear anywhere in `percentEncodeBytes` output. -/
private theorem not_mem_percentEncodeBytes_of_forbidden (c : Char)
    (hPct : c ≠ '%')
    (hNoHex : ∀ n < 16, hexDigit n ≠ c)
    (hNoUnres : ∀ b : UInt8, isUnreserved b = true → Char.ofNat b.toNat ≠ c) :
    ∀ bs : List UInt8, c ∉ percentEncodeBytes bs
  | [] => by simp [percentEncodeBytes]
  | b :: bs => by
    have ih := not_mem_percentEncodeBytes_of_forbidden c hPct hNoHex hNoUnres bs
    simp only [percentEncodeBytes]
    by_cases hu : isUnreserved b = true
    · simp only [hu, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨(hNoUnres b hu).symm, ih⟩
    · have huf : isUnreserved b = false := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨hPct,
        (hNoHex _ (Nat.div_lt_of_lt_mul (show b.toNat < 256 from b.toFin.isLt))).symm,
        (hNoHex _ (Nat.mod_lt b.toNat (by omega))).symm, ih⟩

/-- Prove any ASCII character `c` outside unreserved/hex/`%` never occurs in `percentEncode s`. -/
theorem not_mem_percentEncode_toList_of_code (c : Char)
    (hLt : c.toNat < 128)
    (hPct : c ≠ '%')
    (hNoHex : ∀ n : Fin 16, hexDigit n.val ≠ c)
    (hNoUnres : isUnreserved (UInt8.ofNat c.toNat) = false) (s : String) :
    c ∉ (percentEncode s).toList := by
  have hmem : ∀ b : UInt8, isUnreserved b = true → Char.ofNat b.toNat ≠ c := by
    intro b hb heq
    have hlt : b.toNat < 128 := (isUnreserved_spec b hb).1
    have hnat : b.toNat = c.toNat := by
      have := congrArg Char.toNat heq
      have hvalid : b.toNat.isValidChar := Or.inl (by omega)
      simpa [Char.ofNat, hvalid] using this
    have hbeq : b = UInt8.ofNat c.toNat := by
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      simp [UInt8.toNat_ofNat', hnat, Nat.mod_eq_of_lt (show c.toNat < 256 by omega)]
    rw [hbeq, hNoUnres] at hb
    cases hb
  simpa [percentEncode] using
    not_mem_percentEncodeBytes_of_forbidden c hPct
      (fun n hn ↦ hNoHex ⟨n, hn⟩) hmem s.toUTF8.data.toList

private theorem char_not_mem_percentEncode (c : Char)
    (h : decide (c.toNat < 128) && decide (c ≠ '%') &&
      ((List.finRange 16).all fun n ↦ hexDigit n.val != c) &&
      !isUnreserved (UInt8.ofNat c.toNat)) (s : String) :
    c ∉ (percentEncode s).toList := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    Bool.not_eq_true'] at h
  exact not_mem_percentEncode_toList_of_code c h.1.1.1 h.1.1.2
    (fun n ↦ h.1.2 n (List.mem_finRange n)) h.2 s

theorem eq_not_mem_percentEncode (s : String) : '=' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '=' (by decide) s

theorem semi_not_mem_percentEncode (s : String) : ';' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode ';' (by decide) s

theorem amp_not_mem_percentEncode (s : String) : '&' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '&' (by decide) s

theorem plus_not_mem_percentEncode (s : String) : '+' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '+' (by decide) s

theorem space_not_mem_percentEncode (s : String) : ' ' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode ' ' (by decide) s

theorem tab_not_mem_percentEncode (s : String) : '\t' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '\t' (by decide) s

theorem cr_not_mem_percentEncode (s : String) : '\r' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '\r' (by decide) s

theorem lf_not_mem_percentEncode (s : String) : '\n' ∉ (percentEncode s).toList :=
  char_not_mem_percentEncode '\n' (by decide) s

/-! ## `Cookie` header parsing and lookup soundness -/

private theorem splitFirstChar_append_sep (sep : Char) :
    ∀ (xs ys : List Char), sep ∉ xs → splitFirstChar sep (xs ++ sep :: ys) = some (xs, ys)
  | [], ys, _ => by simp [splitFirstChar]
  | c :: cs, ys, h => by
    simp only [List.mem_cons, not_or] at h
    have hne : (c == sep) = false := beq_eq_false_iff_ne.mpr (Ne.symm h.1)
    simp [splitFirstChar, hne, splitFirstChar_append_sep sep cs ys h.2]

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
    | cons c cs =>
      have hm : c ∈ s.toList := List.mem_reverse.mp (by simp [hr])
      simp [List.dropWhile, h c hm]
  simp [h1, h2]

private theorem no_ws_percentEncode (s : String) :
    ∀ c ∈ (percentEncode s).toList, isAsciiWs c = false := by
  intro c hc
  by_contra h
  have hws : isAsciiWs c = true := Bool.eq_true_of_not_eq_false h
  simp only [isAsciiWs, Bool.or_eq_true, beq_iff_eq] at hws
  rcases hws with ((rfl | rfl) | rfl) | rfl
  · exact space_not_mem_percentEncode s hc
  · exact tab_not_mem_percentEncode s hc
  · exact cr_not_mem_percentEncode s hc
  · exact lf_not_mem_percentEncode s hc

private theorem splitOnChar_of_not_mem (sep : Char) (xs : List Char) (h : sep ∉ xs) :
    splitOnChar sep xs = [xs] := by
  suffices ∀ cur acc, sep ∉ xs → splitOnCharAux sep xs cur acc = acc.reverse ++ [cur.reverse ++ xs]
    by simpa [splitOnChar] using this [] [] h
  intro cur acc
  induction xs generalizing cur acc with
  | nil => intro _; simp [splitOnCharAux, List.reverse_cons]
  | cons c cs ih =>
    intro hne
    simp only [List.mem_cons, not_or] at hne
    have hbc : (c == sep) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne.1)
    rw [splitOnCharAux]
    simp only [hbc, Bool.false_eq_true, ↓reduceIte]
    rw [ih hne.2 (c :: cur) acc hne.2]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem validCookieName_props {name : String} (h : validCookieName name = true) :
    name.isEmpty = false ∧ ∀ c ∈ name.toList,
      c ≠ '=' ∧ c ≠ ';' ∧ c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\r' ∧ c ≠ '\n' := by
  simp only [validCookieName, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  refine ⟨h.1, fun c hc ↦ ?_⟩
  have hch := h.2 c hc
  have hne : ∀ x : Char, isCookieNameChar x = false → c ≠ x := by
    intro x hx heq; subst heq; simp [hx] at hch
  exact ⟨hne '=' (by decide), hne ';' (by decide), hne ' ' (by decide),
    hne '\t' (by decide), hne '\r' (by decide), hne '\n' (by decide)⟩

private theorem no_ws_validCookieName {name : String} (hn : validCookieName name = true) :
    ∀ c ∈ name.toList, isAsciiWs c = false := by
  intro c hc
  obtain ⟨_, _, hsp, htb, hcr, hlf⟩ := (validCookieName_props hn).2 c hc
  simp [isAsciiWs, hsp, htb, hcr, hlf]

private theorem no_semi_in_cookie_line {name val : String} (hn : validCookieName name = true) :
    ';' ∉ (name ++ "=" ++ percentEncode val).toList := by
  simp only [String.toList_append, List.mem_append, not_or]
  refine ⟨⟨fun hm ↦ ((validCookieName_props hn).2 ';' hm).2.1 rfl, by decide⟩,
    semi_not_mem_percentEncode val⟩

/-- Parsing a single formatted `name=percentEncode(val)` cookie header recovers `[(name, enc)]`. -/
theorem parseCookieHeader_single {name val : String} (hn : validCookieName name = true) :
    parseCookieHeader (name ++ "=" ++ percentEncode val) = [(name, percentEncode val)] := by
  unfold parseCookieHeader
  rw [splitOnChar_of_not_mem ';' _ (no_semi_in_cookie_line hn)]
  simp only [List.filterMap_cons, List.filterMap_nil, parseCookiePair?, String.ofList_toList]
  have hlineWs : ∀ c ∈ (name ++ "=" ++ percentEncode val).toList, isAsciiWs c = false := by
    intro c hc
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with (hm | hm) | hm
    · exact no_ws_validCookieName hn c hm
    · have : c = '=' := by simpa using hm
      subst this; decide
    · exact no_ws_percentEncode val c hm
  rw [trimAsciiWs_eq_self _ hlineWs]
  have hlist : (name ++ "=" ++ percentEncode val).toList =
      name.toList ++ '=' :: (percentEncode val).toList := by
    simp [String.toList_append, List.append_assoc]
  rw [hlist, splitFirstChar_append_sep '=' name.toList (percentEncode val).toList
    (fun hm ↦ ((validCookieName_props hn).2 '=' hm).1 rfl)]
  simp [String.ofList_toList, trimAsciiWs_eq_self _ (no_ws_validCookieName hn),
    trimAsciiWs_eq_self _ (no_ws_percentEncode val), (validCookieName_props hn).1]

theorem lookupCookie_cons_cookie_self {name val : String} (hn : validCookieName name = true)
    (rest : List (String × String)) :
    lookupCookie (("cookie", name ++ "=" ++ percentEncode val) :: rest) name =
      some (percentEncode val) := by
  have hhdr : lookupHeaderAll (("cookie", name ++ "=" ++ percentEncode val) :: rest) "cookie" =
      (name ++ "=" ++ percentEncode val) :: lookupHeaderAll rest "cookie" := by
    exact lookupHeaderAll_cons_self "cookie" _ rest
  simp [lookupCookie, hhdr, parseCookieHeader_single hn]

theorem lookupCookie_cons_cookie_of_ne {k name val : String} (hk : validCookieName k = true)
    (hne : k ≠ name) (rest : List (String × String)) :
    lookupCookie (("cookie", k ++ "=" ++ percentEncode val) :: rest) name =
      lookupCookie rest name := by
  have hhdr : lookupHeaderAll (("cookie", k ++ "=" ++ percentEncode val) :: rest) "cookie" =
      (k ++ "=" ++ percentEncode val) :: lookupHeaderAll rest "cookie" := by
    exact lookupHeaderAll_cons_self "cookie" _ rest
  simp [lookupCookie, hhdr, parseCookieHeader_single hk, beq_eq_false_iff_ne.mpr hne]

/-- Parse only the leading `name=value` pair from a `Set-Cookie` header value, ignoring
trailing cookie attributes and percent-decoding the value. -/
def SetCookie.decodeNameValue (raw : String) : Except DecodeError (String × String) :=
  match splitOnChar ';' raw.toList with
  | [] => .error (.parseError "Set-Cookie" raw)
  | headChars :: _ =>
    match parseCookiePair? (String.ofList headChars) with
    | none => .error (.parseError "Set-Cookie name=value" (String.ofList headChars))
    | some (name, encVal) => do
      let val ← percentDecode encVal
      pure (name, val)

/-- Extract and remove the first `Set-Cookie` header whose decoded cookie name equals `name`,
tolerating reordering of `Set-Cookie` headers for distinct cookie names. -/
def extractMatchingSetCookie (headers : List (String × String)) (name : String) :
    Option (String × List (String × String)) :=
  match headers with
  | [] => none
  | (k, v) :: rest =>
    if normalizeHeaderName k == "set-cookie" then
      match SetCookie.decodeNameValue v with
      | .ok (scName, scVal) =>
        if scName == name then some (scVal, rest)
        else (extractMatchingSetCookie rest name).map fun (found, tail) ↦
          (found, (k, v) :: tail)
      | .error _ =>
        (extractMatchingSetCookie rest name).map fun (found, tail) ↦
          (found, (k, v) :: tail)
    else
      (extractMatchingSetCookie rest name).map fun (found, tail) ↦
        (found, (k, v) :: tail)

/-- Decoding just the `name=value` pair from a `Set-Cookie` header emitted by
`SetCookie.encodeHeader` recovers `(sc.name, sc.value)` for any valid cookie name, regardless
of attributes. -/
theorem SetCookie.decodeNameValue_encodeHeader {sc : SetCookie}
    (hn : validCookieName sc.name = true) :
    SetCookie.decodeNameValue sc.encodeHeader = .ok (sc.name, sc.value) := by
  unfold SetCookie.decodeNameValue
  have hhead : ∃ rest, sc.encodeHeader.toList =
      (sc.name ++ "=" ++ percentEncode sc.value).toList ++ rest ∧
      (match rest with | [] => True | c :: _ => c = ';') := by
    unfold SetCookie.encodeHeader
    let tailSegs : List String := sc.attrs.toAttrSegs
    let base := sc.name ++ "=" ++ percentEncode sc.value
    change ∃ rest, (String.intercalate "; " (base :: tailSegs)).toList = _ ∧ _
    cases tailSegs with
    | nil => exact ⟨[], by simp [base, String.toList_append], trivial⟩
    | cons t ts =>
      refine ⟨';' :: (' ' :: (String.intercalate "; " (t :: ts)).toList), ?_, rfl⟩
      rw [String.toList_intercalate]
      simp [base, List.intercalate, String.toList_append, List.append_assoc]
  obtain ⟨rest, hlist, hrest⟩ := hhead
  have hnoSemi := no_semi_in_cookie_line (val := sc.value) hn
  have hsplit : (splitOnChar ';' sc.encodeHeader.toList).head? =
      some (sc.name ++ "=" ++ percentEncode sc.value).toList := by
    rw [hlist]
    cases rest with
    | nil =>
      rw [List.append_nil, splitOnChar_of_not_mem ';' _ hnoSemi]
      rfl
    | cons c cs =>
      subst hrest
      have hsep : ∀ (xs ys cur : List Char) (acc : List (List Char)), ';' ∉ xs →
          splitOnCharAux ';' (xs ++ ';' :: ys) cur acc =
            splitOnCharAux ';' ys [] ((cur.reverse ++ xs) :: acc) := by
        intro xs ys cur acc hx
        induction xs generalizing cur acc with
        | nil => simp [splitOnCharAux]
        | cons x xs' ih =>
          simp only [List.mem_cons, not_or] at hx
          rw [List.cons_append, splitOnCharAux]
          simp only [beq_eq_false_iff_ne.mpr (Ne.symm hx.1), Bool.false_eq_true, ↓reduceIte]
          rw [ih (x :: cur) acc hx.2]
          simp [List.reverse_cons, List.append_assoc]
      have hheadAux : ∀ (zs cur : List Char) (acc : List (List Char)),
          acc ≠ [] → (splitOnCharAux ';' zs cur acc).head? = acc.reverse.head? := by
        intro zs
        induction zs with
        | nil =>
          intro cur acc hne
          cases hr : acc.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
          | cons hd tl => simp [splitOnCharAux, hr]
        | cons z zs' ih =>
          intro cur acc hne
          by_cases hz : z = ';'
          · subst hz
            simp only [splitOnCharAux, beq_self_eq_true, ↓reduceIte]
            rw [ih [] (cur.reverse :: acc) (by simp)]
            cases hr : acc.reverse with
            | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
            | cons hd tl => simp [List.reverse_cons, hr]
          · simp only [splitOnCharAux, beq_eq_false_iff_ne.mpr hz, Bool.false_eq_true, ↓reduceIte]
            exact ih (z :: cur) acc hne
      unfold splitOnChar
      rw [hsep _ cs [] [] hnoSemi, hheadAux cs [] _ (by simp)]
      simp
  cases hsp : splitOnChar ';' sc.encodeHeader.toList with
  | nil => simp [hsp] at hsplit
  | cons hd _ =>
    simp only [hsp, List.head?_cons, Option.some.injEq] at hsplit
    subst hsplit
    have hparse := parseCookieHeader_single (val := sc.value) hn
    unfold parseCookieHeader at hparse
    rw [splitOnChar_of_not_mem ';' _ hnoSemi] at hparse
    simp only [List.filterMap_cons, List.filterMap_nil, String.ofList_toList] at hparse
    cases hp : parseCookiePair? (sc.name ++ "=" ++ percentEncode sc.value) with
    | none => simp [hp] at hparse
    | some pair =>
      simp only [hp] at hparse
      have hpeq : pair = (sc.name, percentEncode sc.value) := by
        simpa using hparse
      subst hpeq
      dsimp only
      rw [String.ofList_toList, hp]
      simp [percentDecode_percentEncode, bind, Except.bind, pure, Except.pure]

@[simp] theorem extractMatchingSetCookie_cons_self {sc : SetCookie}
    (hn : validCookieName sc.name = true) (rest : List (String × String)) :
    extractMatchingSetCookie (("set-cookie", sc.encodeHeader) :: rest) sc.name =
      some (sc.value, rest) := by
  have hnorm : normalizeHeaderName "set-cookie" = "set-cookie" := by decide
  simp [extractMatchingSetCookie, hnorm, SetCookie.decodeNameValue_encodeHeader hn]

theorem lookupCookie_cons_nonCookie {k name : String} (v : String)
    (rest : List (String × String)) (hne : normalizeHeaderName k ≠ "cookie") :
    lookupCookie ((k, v) :: rest) name = lookupCookie rest name := by
  have hne' : normalizeHeaderName k ≠ normalizeHeaderName "cookie" := by
    simpa [show normalizeHeaderName "cookie" = "cookie" by decide] using hne
  simp [lookupCookie, lookupHeaderAll_cons_of_ne v rest hne']

end PolyFunServer.Api
