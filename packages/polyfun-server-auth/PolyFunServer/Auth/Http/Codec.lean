module

public import PolyFunServer.Api
public import PolyFunServer.Auth.Client
public import PolyFunServer.Auth.Reference

/-!
# HTTP `ProtocolCodec` and wire token text codecs

Bridges stateful `PolyFunServer.Api.ApiSpec S S` specifications and `PolyFunServer.Seal`
tokens (`SealedToken`, `KeyedToken`) onto HTTP wire types:

* Trie-backed `ApiSpec.toProtocolCodec`, `ApiSpec.toProtocolCodec_lawful`,
  `VerifiedService.toProtocolCodec`, and `VerifiedService.instLawfulProtocolCodec`.
* `ApiSpec.toProtocol_allBorrow` connecting `ApiSpec.allBorrow` to `Protocol.AllBorrow`.
* Re-exported `PolyFunServer.Seal.TokenTextCodec` (note: callers using dot-names such as
  `TokenTextCodec.sealedToken` or `TokenTextCodec.keyedToken` must also `open PolyFunServer.Seal`
  or qualify `PolyFunServer.Seal.TokenTextCodec.*`).
* `formatAuthScheme`, `stripAuthScheme`, `stripAuthScheme_formatAuthScheme`, and
  `extractHeader_eq_none_of_lookupHeader_none`.
-/

@[expose] public section

namespace PolyFunServer.Api.ApiSpec

open PolyFunServer.Core PolyFunServer.Auth

/-- Compile a stateful `ApiSpec S S` into a trie-backed `ProtocolCodec` over
`HttpRequest HttpBody` and `HttpResponse HttpBody`, preserving `RouteError`
(`400`/`401`/`403`/`404`/`405`). -/
def toProtocolCodec {S : Type} (api : ApiSpec S S) (init : S)
    (hb : api.borrowSafe = true := by decide) :
    ProtocolCodec (api.toProtocol init hb) (HttpRequest HttpBody) (HttpResponse HttpBody)
      RouteError :=
  let trie := RouteTrie.compile api
  { encodeReq s req := api.encodeRequestAt s req
    decodeReq s req := (trie.matchRequestAt s req).toExcept
    encodeResp s req resp := api.encodeResponseAt s req resp
    decodeResp s req resp :=
      (api.decodeResponseAt s req resp).mapError fun e ↦ .badRequest (reprStr e) }

/-- `ApiSpec.toProtocolCodec` is lawful whenever `api` is lawful and well-formed at every
protocol state (permitting the same path/method in disjoint states). -/
theorem toProtocolCodec_lawful {S : Type} (api : ApiSpec S S) (init : S)
    (hb : api.borrowSafe = true := by decide)
    (hl : api.Lawful := by api_lawful)
    (hwf : ∀ s, api.WellFormedAt s = true := by
      intro s
      exact PolyFunServer.Api.ApiSpec.wellFormedAt_of_globallyWellFormed _ (by decide) s) :
    (api.toProtocolCodec init hb).Lawful where
  decodeReq_encodeReq s r := by
    simp [toProtocolCodec, toProtocol,
      RouteTrie.matchRequestAt_compile_encodeRequestAt api hl s (hwf s) r, MatchResult.toExcept]
  decodeResp_encodeResp s r b := by
    simp [toProtocolCodec, toProtocol,
      ApiSpec.decodeResponseAt_encodeResponseAt api hl s r b, Except.mapError]

/-- Any `ApiSpec S S` satisfying `api.allBorrow = true` compiles to a `Protocol` satisfying
`Protocol.AllBorrow` (usable directly with `Auth.compileVerifier`). -/
theorem toProtocol_allBorrow {S : Type} (api : ApiSpec S S) (init : S)
    (hall : api.allBorrow = true := by decide)
    (hb : api.borrowSafe = true := by decide) :
    (api.toProtocol init hb).AllBorrow :=
  api.allBorrow_toTransitionSpec hall

end PolyFunServer.Api.ApiSpec

namespace PolyFunServer.Api.VerifiedService

open PolyFunServer.Core PolyFunServer.Auth

/-- Compile the session half of a `VerifiedService` into a trie-backed `ProtocolCodec`. -/
def toProtocolCodec {S : Type} (svc : VerifiedService S) :
    ProtocolCodec svc.protocol (HttpRequest HttpBody) (HttpResponse HttpBody) RouteError :=
  svc.sessionApi.toProtocolCodec svc.init svc.sessionBorrowSafe

/-- Every `VerifiedService` automatically provides a lawful `ProtocolCodec`. -/
instance instLawfulProtocolCodec {S : Type} (svc : VerifiedService S) :
    svc.toProtocolCodec.Lawful :=
  svc.sessionApi.toProtocolCodec_lawful svc.init
    (hb := svc.sessionBorrowSafe) (hl := svc.sessionLawful) (hwf := svc.sessionWF)

end PolyFunServer.Api.VerifiedService

namespace PolyFunServer.Api.VerifiedServiceGroup

open PolyFunServer.Core PolyFunServer.Auth

/-- Compile the session half of a `VerifiedServiceGroup` into a trie-backed `ProtocolCodec`. -/
def toProtocolCodec {S : Type} {G₁ G₂ : Type 1}
    [HasApiSpec G₁ PUnit PUnit] [HasApiSpec G₂ S S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes) :
    ProtocolCodec svc.protocol (HttpRequest HttpBody) (HttpResponse HttpBody) RouteError :=
  svc.toVerifiedService.toProtocolCodec

/-- Every `VerifiedServiceGroup` automatically provides a lawful `ProtocolCodec`. -/
instance instLawfulProtocolCodec {S : Type} {G₁ G₂ : Type 1}
    [HasApiSpec G₁ PUnit PUnit] [HasApiSpec G₂ S S] {pubRoutes : G₁} {sessRoutes : G₂}
    (svc : VerifiedServiceGroup S pubRoutes sessRoutes) :
    svc.toProtocolCodec.Lawful :=
  svc.toVerifiedService.instLawfulProtocolCodec

end PolyFunServer.Api.VerifiedServiceGroup

namespace PolyFunServer.Auth

open PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Api

export PolyFunServer.Seal (TokenTextCodec)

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
      rw [List.drop_left]; rfl
    rw [hdrop]
    cases htok : tok.toList with
    | nil =>
      have : tok = "" := by simpa [htok] using (String.ofList_toList (s := tok)).symm
      subst this; rfl
    | cons c cs =>
      simp only [htok, List.head?_cons, ne_eq, Option.some.injEq] at hNoLeadingSp
      have hne : (c == ' ') = false := beq_eq_false_iff_ne.mpr hNoLeadingSp
      simp only [List.dropWhile_cons, hne, Bool.false_eq_true, ↓reduceIte]
      rw [← htok]; simp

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
