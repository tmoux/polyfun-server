module

public import PolyFunServer.Api.Request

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

/-- Validate a `Set-Cookie` attribute value (`Path` or `Domain`): free of `;`, CR, LF, CTLs, and
leading or trailing ASCII whitespace so parsing preserves the exact value. -/
def validCookieAttrValue (s : String) : Bool :=
  let cs := s.toList
  cs.all (fun c ↦
    let n := c.toNat
    n ≥ 0x20 && n ≠ 0x7F && c != ';') &&
  (match cs.head? with | none => true | some c => !isAsciiWs c) &&
  (match cs.getLast? with | none => true | some c => !isAsciiWs c)

/-- Strip `;`, CR, LF, and ASCII CTLs from a cookie attribute value to prevent header injection
in total encoders. -/
def sanitizeCookieAttrValue (s : String) : String :=
  String.ofList (s.toList.filter fun c ↦
    let n := c.toNat
    n ≥ 0x20 && n ≠ 0x7F && c != ';')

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

/-! ## `Cookie` header parsing and lookup soundness -/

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
    char_not_mem_percentEncode ';' (by decide) val⟩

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

/-! ## `Set-Cookie` encode/decode round-trip soundness -/

private theorem dropWhile_eq_self_of_head {p : Char → Bool} :
    ∀ {xs : List Char}, (match xs.head? with | none => true | some c => !p c) = true →
      xs.dropWhile p = xs
  | [], _ => rfl
  | c :: _, h => by
    simp only [List.head?_cons, Bool.not_eq_true'] at h
    simp [List.dropWhile, h]

private theorem trimAsciiWs_edges_iff {s : String} :
    trimAsciiWs s = s ↔
      (match s.toList.head? with | none => true | some c => !isAsciiWs c) = true ∧
      (match s.toList.reverse.head? with | none => true | some c => !isAsciiWs c) = true := by
  constructor
  · intro h
    have hlen : ((s.toList.dropWhile isAsciiWs).reverse.dropWhile isAsciiWs).length =
        s.toList.length := by
      simpa [trimAsciiWs, String.toList_ofList, List.length_reverse] using
        congrArg (fun x : String ↦ x.toList.length) h
    have h1 := (List.dropWhile_suffix (l := s.toList) isAsciiWs).length_le
    have h2 := (List.dropWhile_suffix (l := (s.toList.dropWhile isAsciiWs).reverse)
      isAsciiWs).length_le
    simp only [List.length_reverse] at h2
    have hd : s.toList.dropWhile isAsciiWs = s.toList :=
      (List.dropWhile_suffix isAsciiWs).eq_of_length (by omega)
    have hr : s.toList.reverse.dropWhile isAsciiWs = s.toList.reverse := by
      rw [hd] at hlen
      exact (List.dropWhile_suffix isAsciiWs).eq_of_length
        (by simpa [List.length_reverse] using hlen)
    refine ⟨?_, ?_⟩
    · cases hx : s.toList with
      | nil => rfl
      | cons c _ =>
        cases hw : isAsciiWs c with
        | false => simp [hw]
        | true =>
          have hlt : (s.toList.dropWhile isAsciiWs).length < s.toList.length := by
            rw [hx, List.dropWhile_cons_of_pos hw]
            exact Nat.lt_succ_of_le (List.dropWhile_suffix isAsciiWs).length_le
          rw [hd] at hlt; omega
    · cases hx : s.toList.reverse with
      | nil => rfl
      | cons c _ =>
        cases hw : isAsciiWs c with
        | false => simp [hw]
        | true =>
          have hlt : (s.toList.reverse.dropWhile isAsciiWs).length < s.toList.reverse.length := by
            rw [hx, List.dropWhile_cons_of_pos hw]
            exact Nat.lt_succ_of_le (List.dropWhile_suffix isAsciiWs).length_le
          rw [hr] at hlt; omega
  · rintro ⟨hH, hL⟩
    simp [trimAsciiWs, dropWhile_eq_self_of_head hH, dropWhile_eq_self_of_head hL]

private theorem trimAsciiWs_of_validCookieAttrValue {s : String}
    (h : validCookieAttrValue s = true) : trimAsciiWs s = s := by
  simp only [validCookieAttrValue, Bool.and_eq_true] at h
  exact trimAsciiWs_edges_iff.mpr ⟨h.1.2, by simpa [List.head?_reverse] using h.2⟩

private theorem sanitizeCookieAttrValue_of_valid {s : String}
    (h : validCookieAttrValue s = true) : sanitizeCookieAttrValue s = s := by
  unfold validCookieAttrValue at h
  have hall := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1).1
  have hf := List.filter_eq_self.mpr (List.all_eq_true.mp hall)
  unfold sanitizeCookieAttrValue
  rw [hf, String.ofList_toList]

private theorem no_semi_of_validCookieAttrValue {s : String}
    (h : validCookieAttrValue s = true) : ';' ∉ s.toList := by
  simp only [validCookieAttrValue, Bool.and_eq_true, List.all_eq_true] at h
  exact fun hm ↦ by have hc := h.1.1 ';' hm; simp at hc

private theorem intercalate_semi_space_eq :
    ∀ (s : String) (ts : List String),
      List.intercalate [';', ' '] ((s :: ts).map String.toList) =
        List.intercalate [';'] (s.toList :: ts.map fun t ↦ ' ' :: t.toList)
  | s, [] => by simp [List.intercalate]
  | s, t :: ts => by
    have ih := intercalate_semi_space_eq t ts
    simp only [List.map_cons, List.intercalate, List.intersperse_cons_cons, List.flatten_cons,
      List.cons_append, List.nil_append] at ih ⊢
    rw [ih]
    cases ts <;> simp

private theorem splitOnChar_intercalate_semi_space (s : String) (ts : List String)
    (hns : ∀ x ∈ s :: ts, ';' ∉ x.toList) :
    splitOnChar ';' (String.intercalate "; " (s :: ts)).toList =
      s.toList :: ts.map (fun x ↦ ' ' :: x.toList) := by
  have hsp : ';' ≠ ' ' := by decide
  have hno : ∀ xs ∈ s.toList :: ts.map (fun x ↦ ' ' :: x.toList), ';' ∉ xs := by
    intro xs hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact hns s List.mem_cons_self
    · obtain ⟨t, hm, rfl⟩ := List.mem_map.mp ht
      exact fun hc ↦ (List.mem_cons.mp hc).elim hsp (hns t (List.mem_cons_of_mem _ hm))
  rw [String.toList_intercalate, show "; ".toList = [';', ' '] by decide,
    intercalate_semi_space_eq]
  exact PolyFunServer.Schema.splitOnChar_intercalate ';' _ (List.cons_ne_nil _ _) hno

private theorem trimAsciiWs_cons_space {s : String} (h : trimAsciiWs s = s) :
    trimAsciiWs (String.ofList (' ' :: s.toList)) = s := by
  obtain ⟨hH, hL⟩ := trimAsciiWs_edges_iff.mp h
  have hsp : isAsciiWs ' ' = true := by decide
  simp [trimAsciiWs, hsp, dropWhile_eq_self_of_head hH, dropWhile_eq_self_of_head hL]

private theorem intRepr_no_ws_or_semi (n : Int) :
    ∀ c ∈ (Int.repr n).toList, isAsciiWs c = false ∧ (c == ';') = false := by
  have hdig : ∀ c : Char, c ∈ Nat.toDigits 10 n.natAbs →
      isAsciiWs c = false ∧ (c == ';') = false := fun c hc ↦ by
    have hch := List.all_eq_true.mp (toDigits_all_isDigit n.natAbs) c hc
    have hge : 48 ≤ c.toNat := by
      simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hch; exact hch.1
    refine ⟨?_, beq_eq_false_iff_ne.mpr fun e ↦ by subst e; cases hch⟩
    simp only [isAsciiWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨fun e ↦ by subst e; simp at hge, fun e ↦ by subst e; simp at hge⟩,
      fun e ↦ by subst e; simp at hge⟩, fun e ↦ by subst e; simp at hge⟩
  intro c hc; rw [Int.repr_eq_ite] at hc
  split at hc
  · rw [Nat.toList_repr] at hc
    exact hdig c (by rwa [show n.toNat = n.natAbs by omega] at hc)
  · rw [String.toList_append, Nat.toList_repr] at hc
    rcases List.mem_append.mp hc with hm | hm
    · have : c = '-' := by simpa using hm
      subst this; decide
    · exact hdig c (by rwa [show (-n).toNat = n.natAbs by omega] at hm)

private theorem parseCookieAttr_kv (attrs : CookieAttrs) (k v : String)
    (hnoEq : '=' ∉ k.toList) (htrK : trimAsciiWs k = k) (htrV : trimAsciiWs v = v) :
    parseCookieAttr attrs (String.ofList (' ' :: (k ++ "=" ++ v).toList)) =
      match asciiToLower k with
      | "path" => .ok { attrs with path := some v }
      | "domain" => .ok { attrs with domain := some v }
      | "max-age" => (parseStrictInt v).map fun n ↦ { attrs with maxAge := some n }
      | "samesite" =>
        match SameSite.ofAttrString? v with
        | some ss => .ok { attrs with sameSite := some ss }
        | none => .error (.parseError "SameSite" v)
      | _ => .ok attrs := by
  obtain ⟨hkH, _⟩ := trimAsciiWs_edges_iff.mp htrK
  obtain ⟨_, hvL⟩ := trimAsciiWs_edges_iff.mp htrV
  have hEqWs : isAsciiWs '=' = false := by decide
  have htrKv : trimAsciiWs (k ++ "=" ++ v) = k ++ "=" ++ v := trimAsciiWs_edges_iff.mpr
    ⟨by cases hk : k.toList with
        | nil => simp [String.toList_append, hk, hEqWs]
        | cons _ _ => simpa [String.toList_append, hk] using hkH,
     by simp only [String.toList_append, List.append_assoc, List.reverse_append]
        cases hv : v.toList.reverse with
        | nil => simp [hEqWs]
        | cons _ _ => simpa [hv] using hvL⟩
  have hlist : (k ++ "=" ++ v).toList = k.toList ++ '=' :: v.toList := by
    simp [String.toList_append, List.append_assoc]
  have hne : (k ++ "=" ++ v).isEmpty = false := by
    have : (k ++ "=" ++ v).toList ≠ [] := by rw [hlist]; simp
    exact Bool.eq_false_iff.mpr fun he ↦ by simp [String.isEmpty_iff] at he
  unfold parseCookieAttr
  rw [trimAsciiWs_cons_space htrKv]
  dsimp only
  rw [hlist, splitFirstChar_append_sep '=' k.toList v.toList hnoEq]
  simp [hne, String.ofList_toList, htrK, htrV]

private abbrev parseCookieAttrSeg (acc : CookieAttrs) (seg : String) :=
  parseCookieAttr acc (String.ofList (' ' :: seg.toList))

private theorem foldlM_path_opt (d : Option String) (acc : CookieAttrs) (hnone : acc.path = none)
    (hv : ∀ p, d = some p → validCookieAttrValue p = true) :
    (d.map (fun p ↦ "Path=" ++ sanitizeCookieAttrValue p) |>.toList).foldlM
      parseCookieAttrSeg acc = .ok { acc with path := d } := by
  cases d with
  | none => cases acc; simp_all [List.foldlM_nil, pure, Except.pure]
  | some p =>
    have hp := hv p rfl
    simp only [Option.map_some, Option.toList_some, List.foldlM_cons, List.foldlM_nil,
      sanitizeCookieAttrValue_of_valid hp, parseCookieAttrSeg]
    rw [show "Path=" ++ p = "Path" ++ "=" ++ p from rfl,
      parseCookieAttr_kv acc "Path" p (by decide) (by decide)
        (trimAsciiWs_of_validCookieAttrValue hp)]
    simp [show asciiToLower "Path" = "path" by decide]

private theorem foldlM_domain_opt (d : Option String) (acc : CookieAttrs)
    (hnone : acc.domain = none) (hv : ∀ x, d = some x → validCookieAttrValue x = true) :
    (d.map (fun x ↦ "Domain=" ++ sanitizeCookieAttrValue x) |>.toList).foldlM
      parseCookieAttrSeg acc = .ok { acc with domain := d } := by
  cases d with
  | none => cases acc; simp_all [List.foldlM_nil, pure, Except.pure]
  | some x =>
    have hx := hv x rfl
    simp only [Option.map_some, Option.toList_some, List.foldlM_cons, List.foldlM_nil,
      sanitizeCookieAttrValue_of_valid hx, parseCookieAttrSeg]
    rw [show "Domain=" ++ x = "Domain" ++ "=" ++ x from rfl,
      parseCookieAttr_kv acc "Domain" x (by decide) (by decide)
        (trimAsciiWs_of_validCookieAttrValue hx)]
    simp [show asciiToLower "Domain" = "domain" by decide]

private theorem foldlM_maxAge_opt (m : Option Int) (acc : CookieAttrs) (hnone : acc.maxAge = none) :
    (m.map (fun a ↦ "Max-Age=" ++ Int.repr a) |>.toList).foldlM
      parseCookieAttrSeg acc = .ok { acc with maxAge := m } := by
  cases m with
  | none => cases acc; simp_all [List.foldlM_nil, pure, Except.pure]
  | some n =>
    have hws := trimAsciiWs_eq_self _ (fun c hc ↦ (intRepr_no_ws_or_semi n c hc).1)
    simp only [Option.map_some, Option.toList_some, List.foldlM_cons, List.foldlM_nil,
      parseCookieAttrSeg]
    rw [show "Max-Age=" ++ Int.repr n = "Max-Age" ++ "=" ++ Int.repr n from rfl,
      parseCookieAttr_kv acc "Max-Age" (Int.repr n) (by decide) (by decide) hws]
    simp [show asciiToLower "Max-Age" = "max-age" by decide, parseStrictInt_repr, Except.map]

private theorem foldlM_sameSite_opt (s : Option SameSite) (acc : CookieAttrs)
    (hnone : acc.sameSite = none) :
    (s.map (fun x ↦ "SameSite=" ++ x.toAttrString) |>.toList).foldlM
      parseCookieAttrSeg acc = .ok { acc with sameSite := s } := by
  cases s with
  | none => cases acc; simp_all [List.foldlM_nil, pure, Except.pure]
  | some ss =>
    simp only [Option.map_some, Option.toList_some, List.foldlM_cons, List.foldlM_nil,
      parseCookieAttrSeg]
    rw [show "SameSite=" ++ ss.toAttrString = "SameSite" ++ "=" ++ ss.toAttrString from rfl,
      parseCookieAttr_kv acc "SameSite" ss.toAttrString (by decide) (by decide)
        (by cases ss <;> decide)]
    simp [show asciiToLower "SameSite" = "samesite" by decide, SameSite.ofAttrString_toAttrString]

private theorem attrSegs_foldl_eq (attrs : CookieAttrs)
    (hPath : ∀ p, attrs.path = some p → validCookieAttrValue p = true)
    (hDom : ∀ d, attrs.domain = some d → validCookieAttrValue d = true) :
    attrs.toAttrSegs.foldlM
      (init := ({ path := none, httpOnly := false, secure := false, sameSite := none } :
        CookieAttrs))
      parseCookieAttrSeg = .ok attrs := by
  cases attrs with
  | mk p d m ho se ss =>
    have hHo : ∀ acc : CookieAttrs, acc.httpOnly = false →
        (if ho then ["HttpOnly"] else []).foldlM parseCookieAttrSeg acc =
          .ok { acc with httpOnly := ho } := fun acc h ↦ by
      cases ho <;> cases acc <;> simp_all [parseCookieAttrSeg, parseCookieAttr, List.foldlM_nil,
        List.foldlM_cons, bind, Except.bind, pure, Except.pure, trimAsciiWs, isAsciiWs,
        splitFirstChar, asciiToLower]
    have hSe : ∀ acc : CookieAttrs, acc.secure = false →
        (if se then ["Secure"] else []).foldlM parseCookieAttrSeg acc =
          .ok { acc with secure := se } := fun acc h ↦ by
      cases se <;> cases acc <;> simp_all [parseCookieAttrSeg, parseCookieAttr, List.foldlM_nil,
        List.foldlM_cons, bind, Except.bind, pure, Except.pure, trimAsciiWs, isAsciiWs,
        splitFirstChar, asciiToLower]
    simp only [CookieAttrs.toAttrSegs, List.foldlM_append, bind, Except.bind]
    rw [foldlM_path_opt p _ rfl hPath]; dsimp only
    rw [foldlM_domain_opt d _ rfl hDom]; dsimp only
    rw [foldlM_maxAge_opt m _ rfl]; dsimp only
    rw [hHo _ rfl]; dsimp only
    rw [hSe _ rfl]; dsimp only
    exact foldlM_sameSite_opt ss _ rfl

private theorem no_semi_in_toAttrSegs (attrs : CookieAttrs)
    (hPath : ∀ p, attrs.path = some p → validCookieAttrValue p = true)
    (hDom : ∀ d, attrs.domain = some d → validCookieAttrValue d = true) :
    ∀ s ∈ attrs.toAttrSegs, ';' ∉ s.toList := by
  intro s hs; simp only [CookieAttrs.toAttrSegs, List.mem_append] at hs
  rcases hs with ((((h1 | h2) | h3) | h4) | h5) | h6
  · cases hp : attrs.path with
    | none => simp [hp] at h1
    | some p =>
      simp only [hp, Option.map_some, Option.toList_some, List.mem_singleton] at h1; subst h1
      rw [sanitizeCookieAttrValue_of_valid (hPath p hp), String.toList_append]
      exact fun hm ↦ (List.mem_append.mp hm).elim (by decide)
        (no_semi_of_validCookieAttrValue (hPath p hp))
  · cases hd : attrs.domain with
    | none => simp [hd] at h2
    | some d =>
      simp only [hd, Option.map_some, Option.toList_some, List.mem_singleton] at h2; subst h2
      rw [sanitizeCookieAttrValue_of_valid (hDom d hd), String.toList_append]
      exact fun hm ↦ (List.mem_append.mp hm).elim (by decide)
        (no_semi_of_validCookieAttrValue (hDom d hd))
  · cases ha : attrs.maxAge with
    | none => simp [ha] at h3
    | some n =>
      simp only [ha, Option.map_some, Option.toList_some, List.mem_singleton] at h3; subst h3
      rw [String.toList_append]
      exact fun hm ↦ (List.mem_append.mp hm).elim (by decide) fun hn ↦ by
        have := (intRepr_no_ws_or_semi n ';' hn).2; simp at this
  · cases hho : attrs.httpOnly <;> simp only [hho, ↓reduceIte, Bool.false_eq_true,
      List.not_mem_nil, List.mem_singleton] at h4
    subst h4; decide
  · cases hs' : attrs.secure <;> simp only [hs', ↓reduceIte, Bool.false_eq_true,
      List.not_mem_nil, List.mem_singleton] at h5
    subst h5; decide
  · cases hs' : attrs.sameSite with
    | none => simp [hs'] at h6
    | some ss =>
      simp only [hs', Option.map_some, Option.toList_some, List.mem_singleton] at h6
      subst h6; cases ss <;> decide

/-- Round-trip soundness: decoding any header accepted by `SetCookie.encodeHeader?` recovers the
exact original `SetCookie`. -/
theorem SetCookie.decodeHeader_encodeHeader? {sc : SetCookie} {hdr : String}
    (h : sc.encodeHeader? = .ok hdr) : SetCookie.decodeHeader hdr = .ok sc := by
  unfold SetCookie.encodeHeader? at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  by_cases hn : validCookieName sc.name = true
  · have hPath : ∀ p, sc.attrs.path = some p → validCookieAttrValue p = true := by
      intro p hp; by_contra hb; simp [hn, hp, Bool.eq_false_iff.mpr hb] at h
    have hDom : ∀ d, sc.attrs.domain = some d → validCookieAttrValue d = true := by
      intro d hd; by_contra hb
      cases hp : sc.attrs.path with
      | none => simp [hn, hp, hd, Bool.eq_false_iff.mpr hb] at h
      | some p => simp [hn, hp, hPath p hp, hd, Bool.eq_false_iff.mpr hb] at h
    have hhdr : hdr = sc.encodeHeader := by
      cases hp : sc.attrs.path <;> cases hd : sc.attrs.domain
      · simp [hn, hp, hd] at h; exact h.symm
      · simp [hn, hp, hd, hDom _ hd] at h; exact h.symm
      · simp [hn, hp, hPath _ hp, hd] at h; exact h.symm
      · simp [hn, hp, hPath _ hp, hd, hDom _ hd] at h; exact h.symm
    subst hhdr
    have hnoSemi : ∀ s ∈ (sc.name ++ "=" ++ percentEncode sc.value) :: sc.attrs.toAttrSegs,
        ';' ∉ s.toList := fun s hs ↦
      (List.mem_cons.mp hs).elim (fun e ↦ e ▸ no_semi_in_cookie_line hn)
        (no_semi_in_toAttrSegs sc.attrs hPath hDom s)
    unfold SetCookie.decodeHeader SetCookie.encodeHeader
    rw [splitOnChar_intercalate_semi_space _ _ hnoSemi]
    simp only [String.ofList_toList, parseCookiePair?_cookie_line hn, percentDecode_percentEncode,
      List.foldlM_map, bind, Except.bind, pure, Except.pure, attrSegs_foldl_eq sc.attrs hPath hDom]
  · simp [Bool.eq_false_iff.mpr hn] at h

/-! ## `WithSetCookie` response wrapper and `Cookie` request extractor -/

/-- Wrapper attaching a typed `Set-Cookie` header to an inner response `resp`. -/
structure WithSetCookie (name : String) (α : Type) [HasAtom α]
    (attrs : CookieAttrs := {}) (resp : Type) where
  /-- Typed cookie value (percent-encoded on the wire). -/
  cookieVal : α
  /-- Underlying response payload. -/
  body : resp
  deriving DecidableEq, BEq, Repr

/-- Proof witness that a cookie name satisfies `validCookieName`. -/
class ValidCookieName (name : String) : Prop where
  /-- `validCookieName name` evaluates to `true`. -/
  valid : validCookieName name = true

instance (name : String) [Decidable (validCookieName name = true)] :
    Decidable (ValidCookieName name) :=
  if h : validCookieName name = true then isTrue ⟨h⟩ else isFalse (fun ⟨hv⟩ ↦ h hv)

/-- Response codec attaching a typed `Set-Cookie` header `name` on top of an inner codec. -/
instance instHttpResponseCodecWithSetCookie (status : Std.Http.Status)
    (name : String) (α : Type) [ia : HasAtom α] (attrs : CookieAttrs) (resp : Type)
    [ir : HttpResponseCodec status resp] :
    HttpResponseCodec status (WithSetCookie name α attrs resp) where
  encodeResp w :=
    let inner := ir.encodeResp w.body
    let sc : SetCookie := { name := name, value := HasAtom.encodeText w.cookieVal, attrs := attrs }
    { inner with headers := ("set-cookie", sc.encodeHeader) :: inner.headers }
  decodeResp resp :=
    match extractMatchingSetCookie resp.headers name with
    | none => .error (.missingField s!"set-cookie:{name}")
    | some (scVal, remaining) => do
      let cv ← HasAtom.decodeText (α := α) scVal
      let inner ← ir.decodeResp { resp with headers := remaining }
      pure ⟨cv, inner⟩
  describe := .withSetCookie name ia.scalar ir.describe ia.constraints

instance instLawfulHttpResponseCodecWithSetCookie (status : Std.Http.Status)
    (name : String) [hn : ValidCookieName name]
    (α : Type) [ia : HasAtom α] [LawfulHasAtom α] (attrs : CookieAttrs) (resp : Type)
    [ir : HttpResponseCodec status resp] [lr : LawfulHttpResponseCodec status resp] :
    LawfulHttpResponseCodec status (WithSetCookie name α attrs resp) where
  decode_encode w := by
    simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp,
      extractMatchingSetCookie_cons_self
        (sc := { name := name, value := HasAtom.encodeText w.cookieVal, attrs := attrs }) hn.valid,
      LawfulHasAtom.decodeText_encodeText, lr.decode_encode, bind, Except.bind, pure, Except.pure]

instance instPreservesStatusWithSetCookie (status : Std.Http.Status)
    (name : String) (α : Type) [HasAtom α] (attrs : CookieAttrs) (resp : Type)
    [ir : HttpResponseCodec status resp] [ps : PreservesStatus status resp] :
    PreservesStatus status (WithSetCookie name α attrs resp) where
  status_eq w := ps.status_eq w.body

@[nolint unusedArguments]
instance (priority := high) instUnwrapStatusWithSetCookie (name : String) (β : Type)
    [HasAtom β] (attrs : CookieAttrs) (T : Type) (st : Std.Http.Status) (Out : Type)
    [UnwrapStatus T st Out] :
    UnwrapStatus (WithSetCookie name β attrs T) st (WithSetCookie name β attrs Out) := ⟨⟩

@[nolint unusedArguments]
instance (priority := high) instUnwrapStatusFamilyWithSetCookie (S : Type) (name : String)
    (β : Type) [HasAtom β] (attrs : CookieAttrs) (G : S → Type) (st : Std.Http.Status)
    (Out : S → Type) [UnwrapStatusFamily S G st Out] :
    UnwrapStatusFamily S (fun s ↦ WithSetCookie name β attrs (G s)) st
      (fun s ↦ WithSetCookie name β attrs (Out s)) := ⟨⟩

instance (priority := high) instHasResponseSchemaWithSetCookie (st : Std.Http.Status)
    (name : String) (α : Type) [ia : HasAtom α] (attrs : CookieAttrs) (resp : Type)
    [ir : HasResponseSchema st resp] :
    HasResponseSchema st (WithSetCookie name α attrs resp) :=
  ⟨.withSetCookie name ia.scalar ir.responseSchema ia.constraints⟩

instance (priority := high) instHasResponseSchemaFamilyWithSetCookie (S : Type)
    (st : Std.Http.Status) (name : String) (α : Type) [ia : HasAtom α] (attrs : CookieAttrs)
    (G : S → Type) [ig : HasResponseSchemaFamily S st G] :
    HasResponseSchemaFamily S st (fun s ↦ WithSetCookie name α attrs (G s)) :=
  ⟨.withSetCookie name ia.scalar ig.responseSchema ia.constraints⟩

@[reducible] instance (priority := high) instRefineTargetWithSetCookie
    (name : String) (α : Type) [HasAtom α] (attrs : CookieAttrs) (R Payload : Type)
    [rt : RefineTarget R Payload] :
    RefineTarget (WithSetCookie name α attrs R) Payload where
  Refined Q := WithSetCookie name α attrs (rt.Refined Q)
  toRaw w := ⟨w.cookieVal, rt.toRaw w.body⟩
  ofRaw Q _ w := (rt.ofRaw Q w.body).map (WithSetCookie.mk w.cookieVal)
  ofRaw_toRaw Q _ w := by simp [rt.ofRaw_toRaw, Except.map]

/-- Prepend a percent-encoded `Cookie` header entry `(n, v)` onto `req`. -/
def putCookie (n v : String) (req : HttpRequest HttpBody) : HttpRequest HttpBody :=
  { req with headers := ("cookie", n ++ "=" ++ percentEncode v) :: req.headers }

/-- Look up and percent-decode cookie `n` from `req`'s `Cookie` headers. -/
def getCookie? (n : String) (req : HttpRequest HttpBody) :
    Except DecodeError (Option String) :=
  match lookupCookie req.headers n with
  | none => .ok none
  | some e => (percentDecode e).map some

/-- `putCookie` leaves normalized request slots disjoint from `.cookie n` unchanged. -/
theorem putCookie_frame (n v : String) {s : ReqSlot} {req : HttpRequest HttpBody}
    (hwf : validCookieName n = true) (hsn : s.isNorm = true)
    (hd : (ReqSlot.cookie n).disjoint s = true) :
    HttpRequest.SameAt s (putCookie n v req) req := by
  cases s with
  | query _ | body => rfl
  | header q =>
    simp only [ReqSlot.disjoint, bne_iff_ne] at hd
    have hqn : normalizeHeaderName q = q := by simpa [ReqSlot.isNorm] using hsn
    exact lookupHeaderAll_cons_of_ne _ req.headers (by simpa [norm_cookie, hqn] using hd.symm)
  | cookie q =>
    simp only [ReqSlot.disjoint, bne_iff_ne, ne_eq, ReqSlot.cookie.injEq] at hd
    exact lookupCookie_cons_cookie_of_ne hwf hd _

/-- Type-driven codec for `Cookie` request extractors (`Option α` and required `α`). -/
class FromCookie (α : Type) where
  /-- Encode the typed cookie value onto `req`. -/
  encodeCookie : String → α → HttpRequest HttpBody → HttpRequest HttpBody
  /-- Decode the typed cookie value from `req`. -/
  decodeCookie : String → HttpRequest HttpBody → Except DecodeError α
  /-- Introspection descriptor builder for cookie name `n`. -/
  mkDoc : String → PartMeta

/-- Separation-framing and round-trip lawfulness for `FromCookie α`. -/
class LawfulFromCookie (α : Type) [inst : FromCookie α] : Prop where
  /-- Encoding leaves `method` unchanged. -/
  encode_method : ∀ name v req, (inst.encodeCookie name v req).method = req.method
  /-- Encoding leaves `path` unchanged. -/
  encode_path : ∀ name v req, (inst.encodeCookie name v req).path = req.path
  /-- Encoding preserves all normalized slots disjoint from `.cookie name`. -/
  encode_frame : ∀ name s v req, validCookieName name = true → s.isNorm = true →
    (ReqSlot.cookie name).disjoint s = true →
      HttpRequest.SameAt s (inst.encodeCookie name v req) req
  /-- Decoding recovers `v` when `.cookie name` agrees and is empty in `reqRest`. -/
  decode_encode : ∀ name v reqRest req, validCookieName name = true →
    HttpRequest.SameAt (.cookie name) req (inst.encodeCookie name v reqRest) →
    HttpRequest.EmptyAt (.cookie name) reqRest → inst.decodeCookie name req = .ok v

/-- Type-driven request cookie combinator (`Option α` or required `α`). -/
@[reducible] def Cookie (name : String) (α : Type := String)
    [fc : FromCookie α] : RoutePart where
  Param := α
  hasParam := true
  unitParam := nofun
  slot? := some (.cookie name)
  wf := validCookieName name
  encode := fc.encodeCookie name
  decode rem req := (fc.decodeCookie name req).map (·, rem)
  doc := fc.mkDoc name

instance instLawfulCookie (name : String) (α : Type)
    [fc : FromCookie α] [hl : LawfulFromCookie α] : (Cookie name α).Lawful where
  slot_norm _ h := by cases h; rfl
  encode_method v req := hl.encode_method name v req
  encode_path v req := hl.encode_path name v req
  encode_frame hwf s v req hsn hd := hl.encode_frame name s v req hwf hsn (hd _ rfl)
  decode_encode hwf v reqRest req _ hs he := by
    simp only [Cookie, Except.map] at hs ⊢
    rw [hl.encode_path name v reqRest,
      hl.decode_encode name v reqRest req hwf (hs _ rfl) (he _ rfl)]

instance (priority := high) instFromCookieOption (α : Type) [c : HasAtom α] :
    FromCookie (Option α) where
  encodeCookie n v req := match v with | some a => putCookie n (c.encodeText a) req | none => req
  decodeCookie n req := do
    match ← getCookie? n req with
    | none => pure none
    | some raw => (c.decodeText raw).map some
  mkDoc n :=
    { param? := some { loc := .cookie, name := n, required := false,
                       atom := c.scalar, constraints := c.constraints } }

instance (priority := high) instLawfulFromCookieOption (α : Type)
    [c : HasAtom α] [hl : LawfulHasAtom α] : LawfulFromCookie (Option α) where
  encode_method _ v _ := by cases v <;> rfl
  encode_path _ v _ := by cases v <;> rfl
  encode_frame n _ v _ hwf hsn hd := by cases v <;> [rfl; exact putCookie_frame n _ hwf hsn hd]
  decode_encode n v rr req hwf hs he := by
    have hg : getCookie? n req = getCookie? n (FromCookie.encodeCookie n v rr) := by
      simp [getCookie?, show lookupCookie req.headers n = _ from hs]
    simp only [FromCookie.decodeCookie, hg]
    cases v <;> simp [FromCookie.encodeCookie, getCookie?, putCookie,
      show lookupCookie rr.headers n = none from he,
      lookupCookie_cons_cookie_self hwf, percentDecode_percentEncode,
      hl.decodeText_encodeText, bind, Except.bind, Except.map, pure, Except.pure]

instance (priority := low) instFromCookieReq (α : Type) [c : HasAtom α] : FromCookie α where
  encodeCookie n a req := putCookie n (c.encodeText a) req
  decodeCookie n req := do
    match ← getCookie? n req with
    | none => .error (.missingField n)
    | some raw => c.decodeText raw
  mkDoc n :=
    { param? := some { loc := .cookie, name := n, required := true,
                       atom := c.scalar, constraints := c.constraints } }

instance (priority := low) instLawfulFromCookieReq (α : Type)
    [c : HasAtom α] [hl : LawfulHasAtom α] : LawfulFromCookie α where
  encode_method _ _ _ := rfl
  encode_path _ _ _ := rfl
  encode_frame n _ _ _ hwf hsn hd := putCookie_frame n _ hwf hsn hd
  decode_encode n v rr req hwf hs _ := by
    have hg : getCookie? n req = getCookie? n (FromCookie.encodeCookie n v rr) := by
      simp [getCookie?, show lookupCookie req.headers n = _ from hs]
    simp only [FromCookie.decodeCookie, hg]
    simp [FromCookie.encodeCookie, getCookie?, putCookie,
      lookupCookie_cons_cookie_self hwf, percentDecode_percentEncode,
      hl.decodeText_encodeText, bind, Except.bind, Except.map]

end PolyFunServer.Api
