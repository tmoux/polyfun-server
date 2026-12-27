module

public import PolyFunServer.Api.Guard
public import PolyFunServer.Api.Form

/-!
# Request parts and parameter telescopes

Defines `RoutePart`, smart constructors (`Capture`, `CaptureAll`, `QueryParam`, `QueryParamReq`,
`QueryParams`, `QueryFlag`, `Header`, `HeaderReq`, `Headers`, `Cookie`, `CookieReq`, `ReqBody`,
`RawBody`, `FormBody`, `MultipartBody`), static `PathSeg` patterns, and the right-nested
`RequestSpec.Params` telescope plus decidable structural well-formedness (`RequestSpec.partsWF`).
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-- A single component of an HTTP request specification. -/
inductive RoutePart : Type 1 where
  /-- Static path segment (e.g. `"entries"`). -/
  | lit (segment : String)
  /-- Typed dynamic path segment captured as `α`. -/
  | capture (name : String) (α : Type) (codec : HasAtom α)
  /-- Trailing catch-all path segments decoded as `List α` (must be the final path segment). -/
  | captureAll (name : String) (α : Type) (codec : HasAtom α)
  /-- Optional typed query parameter `?name=<α>`. -/
  | queryParam (name : String) (α : Type) (codec : HasAtom α)
  /-- Required typed query parameter `?name=<α>`. -/
  | queryParamReq (name : String) (α : Type) (codec : HasAtom α)
  /-- Multi-value typed query parameter `?name=<α>&name=<α>` decoded as `List α`. -/
  | queryParams (name : String) (α : Type) (codec : HasAtom α)
  /-- Boolean query flag (`?name`, `?name=true`, or `?name=1`). -/
  | queryFlag (name : String)
  /-- Optional typed request header. -/
  | header (name : String) (α : Type) (codec : HasAtom α)
  /-- Required typed request header. -/
  | headerReq (name : String) (α : Type) (codec : HasAtom α)
  /-- Multi-value typed request header decoded as `List α`. -/
  | headers (name : String) (α : Type) (codec : HasAtom α)
  /-- Optional typed cookie extracted from `Cookie` headers (percent-decoded). -/
  | cookie (name : String) (α : Type) (codec : HasAtom α)
  /-- Required typed cookie extracted from `Cookie` headers (percent-decoded). -/
  | cookieReq (name : String) (α : Type) (codec : HasAtom α)
  /-- JSON request body decoded via `HasSchema α`. -/
  | jsonBody (α : Type) (codec : HasSchema α)
  /-- Raw binary request body with expected media type. -/
  | rawBody (contentType : String)
  /-- URL-encoded form body (`application/x-www-form-urlencoded`). -/
  | formBody
  /-- Multipart form-data body (`multipart/form-data`). -/
  | multipartBody

instance : Coe String RoutePart := ⟨RoutePart.lit⟩

/-- Smart constructor for a typed path capture segment. -/
abbrev Capture (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.capture name α codec

/-- Smart constructor for a trailing catch-all path capture (`List α`). -/
abbrev CaptureAll (name : String) (α : Type := String) [codec : HasAtom α] : RoutePart :=
  RoutePart.captureAll name α codec

/-- Smart constructor for an optional typed query parameter. -/
abbrev QueryParam (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.queryParam name α codec

/-- Smart constructor for a required typed query parameter. -/
abbrev QueryParamReq (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.queryParamReq name α codec

/-- Smart constructor for a multi-value typed query parameter (`List α`). -/
abbrev QueryParams (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.queryParams name α codec

/-- Smart constructor for a boolean query flag. -/
abbrev QueryFlag (name : String) : RoutePart :=
  RoutePart.queryFlag name

/-- Smart constructor for an optional typed request header. -/
abbrev Header (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.header name α codec

/-- Smart constructor for a required typed request header. -/
abbrev HeaderReq (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.headerReq name α codec

/-- Smart constructor for a multi-value typed request header (`List α`). -/
abbrev Headers (name : String) (α : Type) [codec : HasAtom α] : RoutePart :=
  RoutePart.headers name α codec

/-- Smart constructor for an optional typed cookie. -/
abbrev Cookie (name : String) (α : Type := String) [codec : HasAtom α] : RoutePart :=
  RoutePart.cookie name α codec

/-- Smart constructor for a required typed cookie. -/
abbrev CookieReq (name : String) (α : Type := String) [codec : HasAtom α] : RoutePart :=
  RoutePart.cookieReq name α codec

/-- Smart constructor for a typed JSON request body. -/
abbrev ReqBody (α : Type) [codec : HasSchema α] : RoutePart :=
  RoutePart.jsonBody α codec

/-- Smart constructor for a raw request body with a content type. -/
abbrev RawBody (contentType : String) : RoutePart :=
  RoutePart.rawBody contentType

/-- Smart constructor for an `application/x-www-form-urlencoded` request body. -/
abbrev FormBody : RoutePart :=
  RoutePart.formBody

/-- Smart constructor for a `multipart/form-data` request body. -/
abbrev MultipartBody : RoutePart :=
  RoutePart.multipartBody

namespace RoutePart

/-- Whether a `RoutePart` contributes a parameter value to the endpoint's handler input. -/
@[reducible] def hasParam : RoutePart → Bool
  | .lit _ => false
  | _ => true

/-- Parameter type contributed by a single `RoutePart`. -/
@[reducible] def Param : RoutePart → Type
  | .lit _ => PUnit
  | .capture _ α _ => α
  | .captureAll _ α _ => List α
  | .queryParam _ α _ => Option α
  | .queryParamReq _ α _ => α
  | .queryParams _ α _ => List α
  | .queryFlag _ => Bool
  | .header _ α _ => Option α
  | .headerReq _ α _ => α
  | .headers _ α _ => List α
  | .cookie _ α _ => Option α
  | .cookieReq _ α _ => α
  | .jsonBody α _ => α
  | .rawBody _ => ByteArray
  | .formBody => UrlEncodedForm
  | .multipartBody => MultipartForm

end RoutePart

/-- Static path segment pattern extracted from a list of `RoutePart`s. -/
inductive PathSeg : Type where
  /-- Exact literal segment. -/
  | lit (segment : String)
  /-- Wildcard typed capture segment. -/
  | capture (name : String)
  /-- Trailing catch-all capture matching zero or more remaining segments. -/
  | captureAll (name : String)
  deriving DecidableEq, BEq, Repr

namespace RequestSpec

/-- Whether a route part list carries at least one non-literal parameter. -/
@[reducible] def hasAnyParam : List RoutePart → Bool
  | [] => false
  | p :: rest =>
    match p.hasParam with
    | true => true
    | false => hasAnyParam rest

/-- Right-nested parameter product computed from `parts`, omitting literal segments
so routes without dynamic inputs have parameter type `PUnit` and single-input routes
have parameter type `α` directly. -/
@[reducible] def Params : List RoutePart → Type
  | [] => PUnit
  | p :: rest =>
    match p.hasParam with
    | true =>
      match hasAnyParam rest with
      | true => p.Param × Params rest
      | false => p.Param
    | false => Params rest

/-- Canonical `PUnit` value for a parameter-free `RoutePart`. -/
def defaultParamOfNoParam : (part : RoutePart) → part.hasParam = false → part.Param
  | .lit _, _ => PUnit.unit
  | .capture _ _ _, h | .captureAll _ _ _, h | .queryParam _ _ _, h
  | .queryParamReq _ _ _, h | .queryParams _ _ _, h | .queryFlag _, h
  | .header _ _ _, h | .headerReq _ _ _, h | .headers _ _ _, h
  | .cookie _ _ _, h | .cookieReq _ _ _, h | .jsonBody _ _, h
  | .rawBody _, h | .formBody, h | .multipartBody, h => by simp [RoutePart.hasParam] at h

/-- Canonical `PUnit` value for a parameter-free route part list. -/
def defaultOfNoParams :
    (parts : List RoutePart) → hasAnyParam parts = false → Params parts
  | [], _ => PUnit.unit
  | p :: rest, h => by
    cases hp : p.hasParam
    · simp only [hasAnyParam, hp] at h
      simp only [Params, hp]
      exact defaultOfNoParams rest h
    · simp only [hasAnyParam, hp] at h
      exact absurd h (by decide)

/-- Project `Params (p :: rest)` to `Params rest` when prepending a route part. -/
def tailParams (p : RoutePart) (rest : List RoutePart) (x : Params (p :: rest)) : Params rest :=
  if hp : p.hasParam then
    if hrest : hasAnyParam rest then
      (cast (by simp [Params, hp, hrest]) x : p.Param × Params rest).2
    else
      defaultOfNoParams rest (Bool.eq_false_iff.mpr hrest)
  else
    cast (by simp [Params, hp]) x

/-- Extract the static path pattern from `parts`. -/
def pathPattern : List RoutePart → List PathSeg
  | [] => []
  | .lit s :: rest => .lit s :: pathPattern rest
  | .capture name _ _ :: rest => .capture name :: pathPattern rest
  | .captureAll name _ _ :: rest => .captureAll name :: pathPattern rest
  | _ :: rest => pathPattern rest

/-- A path pattern is well-formed iff any `.captureAll` segment appears only in final position. -/
def pathPatternWF : List PathSeg → Bool
  | [] => true
  | [.captureAll _] => true
  | .captureAll _ :: _ :: _ => false
  | _ :: rest => pathPatternWF rest

/-- Extract declared query parameter names in order. -/
def queryNames : List RoutePart → List String
  | [] => []
  | .queryParam name _ _ :: rest | .queryParamReq name _ _ :: rest
  | .queryParams name _ _ :: rest | .queryFlag name :: rest =>
    name :: queryNames rest
  | _ :: rest => queryNames rest

/-- Extract declared normalized header names in order. -/
def headerNames : List RoutePart → List String
  | [] => []
  | .header name _ _ :: rest | .headerReq name _ _ :: rest | .headers name _ _ :: rest =>
    normalizeHeaderName name :: headerNames rest
  | _ :: rest => headerNames rest

/-- Extract declared cookie names in order. -/
def cookieNames : List RoutePart → List String
  | [] => []
  | .cookie name _ _ :: rest | .cookieReq name _ _ :: rest =>
    name :: cookieNames rest
  | _ :: rest => cookieNames rest

/-- Count how many body extractors appear in `parts`. -/
def bodyCount : List RoutePart → Nat
  | [] => 0
  | .jsonBody _ _ :: rest | .rawBody _ :: rest
  | .formBody :: rest | .multipartBody :: rest => 1 + bodyCount rest
  | _ :: rest => bodyCount rest

/-- Decidable structural well-formedness for a single endpoint's `RoutePart` list:
well-formed path pattern (`.captureAll` only last), distinct query names, distinct normalized
header names, distinct valid cookie names (disjoint from an explicit `cookie` header), and at
most one body extractor. -/
def partsWF (parts : List RoutePart) : Bool :=
  pathPatternWF (pathPattern parts) &&
  decide ((queryNames parts).Pairwise (· ≠ ·)) &&
  decide ((headerNames parts).Pairwise (· ≠ ·)) &&
  decide ((cookieNames parts).Pairwise (· ≠ ·)) &&
  (cookieNames parts).all validCookieName &&
  ((cookieNames parts).isEmpty || decide ("cookie" ∉ headerNames parts)) &&
  (bodyCount parts ≤ 1)

end RequestSpec

end PolyFunServer.Api
