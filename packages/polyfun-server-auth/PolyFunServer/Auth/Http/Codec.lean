module

public import PolyFunServer.Api
public import PolyFunServer.Auth.Client
public import PolyFunServer.Auth.Reference

/-!
# HTTP `ProtocolCodec` and wire token text codecs

Bridges stateful `PolyFunServer.Api.ApiSpec S S` specifications and `PolyFunServer.Seal`
tokens (`SealedToken`, `KeyedToken`) onto HTTP wire types:

* `ApiSpec.toProtocolCodec` and `ApiSpec.toProtocolCodec_lawful`.
* `TokenTextCodec` and `TokenTextCodec.Lawful`.
* `TokenTextCodec.sealedToken` and `TokenTextCodec.keyedToken` (both kernel-verified `Lawful`),
  plus bounded wire parser `TokenTextCodec.keyedTokenBounded`.
* `formatAuthScheme`, `stripAuthScheme`, `stripAuthScheme_formatAuthScheme`, and
  `extractHeader_eq_none_of_lookupHeader_none`.
-/

@[expose] public section

namespace PolyFunServer.Api.ApiSpec

open PolyFunServer.Core PolyFunServer.Auth

/-- Compile a stateful `ApiSpec S S` into a `ProtocolCodec` over `HttpRequest HttpBody`
and `HttpResponse HttpBody`, preserving `RouteError` (`400`/`401`/`403`/`404`/`405`). -/
def toProtocolCodec {S : Type} (api : ApiSpec S S) (init : S)
    (hb : api.BorrowStays := by api_borrow_stays) :
    ProtocolCodec (api.toProtocol init hb) (HttpRequest HttpBody) (HttpResponse HttpBody)
      RouteError where
  encodeReq s req := api.encodeRequestAt s req
  decodeReq s req := (api.matchRequestAt s req).toExcept
  encodeResp s req resp := api.encodeResponseAt s req resp
  decodeResp s req resp :=
    (api.decodeResponseAt s req resp).mapError fun e ↦ .badRequest (reprStr e)

/-- `ApiSpec.toProtocolCodec` is lawful whenever `api` is lawful and well-formed at every
protocol state (permitting the same path/method in disjoint states). -/
theorem toProtocolCodec_lawful {S : Type} (api : ApiSpec S S) (init : S)
    (hb : api.BorrowStays := by api_borrow_stays)
    (hl : api.Lawful := by api_lawful)
    (hwf : ∀ s, api.WellFormedAt s = true := by
      intro s
      exact PolyFunServer.Api.ApiSpec.wellFormedAt_of_globallyWellFormed _ (by decide) s) :
    (api.toProtocolCodec init hb).Lawful where
  decodeReq_encodeReq s r := by
    simp [toProtocolCodec, toProtocol,
      ApiSpec.matchRequestAt_encodeRequestAt api hl s (hwf s) r, MatchResult.toExcept]
  decodeResp_encodeResp s r b := by
    simp [toProtocolCodec, toProtocol,
      ApiSpec.decodeResponseAt_encodeResponseAt api hl s r b, Except.mapError]

end PolyFunServer.Api.ApiSpec

namespace PolyFunServer.Auth

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Api

/-- Text serialization codec for carrying tokens in HTTP headers. -/
structure TokenTextCodec (Tok : Type) where
  /-- Serialize a token to an HTTP header value. -/
  toText : Tok → String
  /-- Parse a token from an HTTP header value. -/
  ofText : String → Except String Tok

/-- Lawfulness: `ofText` inverts `toText`. -/
class TokenTextCodec.Lawful {Tok : Type} (codec : TokenTextCodec Tok) : Prop where
  /-- Parsing a serialized token recovers it. -/
  ofText_toText : ∀ t, codec.ofText (codec.toText t) = .ok t

attribute [simp] TokenTextCodec.Lawful.ofText_toText

/-- Canonical text codec for `PolyFunServer.Seal.SealedToken`. -/
def TokenTextCodec.sealedToken : TokenTextCodec SealedToken where
  toText := SealedToken.toText
  ofText s := (SealedToken.ofText s).mapError reprStr

instance : TokenTextCodec.sealedToken.Lawful where
  ofText_toText t := by
    simp [TokenTextCodec.sealedToken, SealedToken.ofText_toText, Except.mapError]

/-- Canonical text codec for key-ID-tagged `PolyFunServer.Seal.KeyedToken`. -/
def TokenTextCodec.keyedToken : TokenTextCodec KeyedToken where
  toText := KeyedToken.toText
  ofText s := (KeyedToken.ofText s).mapError reprStr

instance : TokenTextCodec.keyedToken.Lawful where
  ofText_toText t := by
    simp [TokenTextCodec.keyedToken, KeyedToken.ofText_toText, Except.mapError]

/-- Bounded text codec for untrusted `KeyedToken` headers enforcing raw token and `kid` size
limits before decoding `kid` or verifying the MAC. -/
def TokenTextCodec.keyedTokenBounded (maxKidBytes : Nat := KeyedToken.defaultMaxKidBytes)
    (maxTokenBytes : Nat := KeyedToken.defaultMaxTokenBytes) : TokenTextCodec KeyedToken where
  toText := KeyedToken.toText
  ofText s := (KeyedToken.ofTextBounded s maxKidBytes maxTokenBytes).mapError reprStr

/-- Format an HTTP `Authorization` header value from a scheme name and token string.
When `scheme` is empty, returns `tokText` directly; otherwise returns `scheme ++ " " ++ tokText`. -/
def formatAuthScheme (scheme tokText : String) : String :=
  if scheme.isEmpty then tokText else scheme ++ " " ++ tokText

/-- Strip a case-insensitive authentication scheme and one or more ASCII spaces (`1*SP`)
from `rawVal`. When `scheme` is empty, returns `some rawVal`. -/
def stripAuthScheme (scheme rawVal : String) : Option String :=
  if scheme.isEmpty then
    some rawVal
  else
    let s := (asciiToLower scheme).toList
    let r := rawVal.toList
    if s.isPrefixOf (r.map Char.toLower) then
      match r.drop s.length with
      | ' ' :: rest => some (String.ofList (rest.dropWhile (· == ' ')))
      | _ => none
    else
      none

private theorem isPrefixOf_append_self {α : Type} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) : l₁.isPrefixOf (l₁ ++ l₂) = true := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Round-trip: stripping `scheme` from `formatAuthScheme scheme tok` recovers `tok` whenever
`tok` has no leading ASCII space. -/
theorem stripAuthScheme_formatAuthScheme (scheme tok : String)
    (hNoLeadingSp : tok.toList.head? ≠ some ' ') :
    stripAuthScheme scheme (formatAuthScheme scheme tok) = some tok := by
  by_cases hs : scheme.isEmpty
  · simp [stripAuthScheme, formatAuthScheme, hs]
  · simp only [stripAuthScheme, formatAuthScheme, hs, Bool.false_eq_true, ↓reduceIte,
      asciiToLower, String.toList_append, String.toList_ofList, List.map_append,
      List.append_assoc, List.length_map, isPrefixOf_append_self]
    have hdrop : (scheme.toList ++ (" ".toList ++ tok.toList)).drop scheme.toList.length =
        ' ' :: tok.toList := by
      rw [List.drop_left]
      rfl
    rw [hdrop]
    cases htok : tok.toList with
    | nil =>
      have : tok = "" := by
        simpa [htok] using (String.ofList_toList (s := tok)).symm
      subst this; rfl
    | cons c cs =>
      simp only [htok, List.head?_cons, ne_eq, Option.some.injEq] at hNoLeadingSp
      have hne : (c == ' ') = false := beq_eq_false_iff_ne.mpr hNoLeadingSp
      simp only [List.dropWhile_cons, hne, Bool.false_eq_true, ↓reduceIte]
      rw [← htok]
      simp

/-- If `lookupHeader` finds no matching header, `extractHeader` also returns `none`. -/
theorem extractHeader_eq_none_of_lookupHeader_none (name : String) :
    ∀ (hs : List (String × String)), lookupHeader hs name = none →
      extractHeader hs name = none
  | [], _ => rfl
  | (k, v) :: rest, h => by
    simp only [lookupHeader, List.find?] at h
    cases heq : (normalizeHeaderName k == normalizeHeaderName name) with
    | true => simp [heq] at h
    | false =>
      simp only [heq, Option.map_eq_none_iff] at h
      have hrest := extractHeader_eq_none_of_lookupHeader_none name rest (by
        simp [lookupHeader, h])
      simp only [extractHeader, extractHeader.go, heq] at hrest ⊢
      simp [hrest]

end PolyFunServer.Auth
