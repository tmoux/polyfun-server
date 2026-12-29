module

public import PolyFunServer.Api.Response

/-!
# Content negotiation (`Accept` parsing and negotiated responses)

Provides RFC 9110 `Accept` header parsing (`MediaRange`, `parseAccept`), deterministic media-type
selection (`negotiateMediaType`), and a lawful `JsonOrText α` response wrapper dispatching
between JSON (`application/json`) and UTF-8 plain text (`text/plain; charset=utf-8`).
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-- Parsed RFC 9110 media range entry from an `Accept` header. Quality is stored in permille
(`0..1000`, corresponding to `q=0.000..1.000`). -/
structure MediaRange where
  /-- Lowercase primary media type (or `"*"`). -/
  mainType : String
  /-- Lowercase subtype (or `"*"`). -/
  subType : String
  /-- Quality weight in permille (`0..1000`, default `1000` for `q=1`). -/
  quality : Nat := 1000
  deriving DecidableEq, BEq, Repr

/-- Parse a strict RFC 9110 `qvalue` (`0`, `1`, `0.d`, `0.dd`, `0.ddd`, `1.0`, `1.00`, `1.000`)
into permille `0..1000`. Rejects trailing bare dots (`1.`, `0.`), >3 fractional digits, and
values above `1`. -/
def parseQuality? (raw : String) : Option Nat :=
  let s := raw.trimAscii.toString
  match s.splitOn "." with
  | ["1"] => some 1000
  | ["0"] => some 0
  | ["1", frac] =>
    if !frac.isEmpty && frac.length ≤ 3 && frac.toList.all (· == '0') then some 1000 else none
  | ["0", frac] =>
    let ds := frac.toList
    if ds.isEmpty || ds.length > 3 || !ds.all Char.isDigit then
      none
    else
      let d0 := (ds.getD 0 '0').toNat - 48
      let d1 := (ds.getD 1 '0').toNat - 48
      let d2 := (ds.getD 2 '0').toNat - 48
      some (d0 * 100 + d1 * 10 + d2)
  | _ => none

/-- Parse a single comma-separated `Accept` entry into a `MediaRange`. Rejects malformed media
ranges (including `*/subtype`), whitespace inside `type/subtype`, and invalid `q=` weights. -/
def parseMediaRange? (raw : String) : Option MediaRange :=
  match raw.splitOn ";" with
  | [] => none
  | essence :: params =>
    let media := asciiToLower essence.trimAscii.toString
    match media.splitOn "/" with
    | [main, sub] =>
      if main.isEmpty || sub.isEmpty ||
          main.toList.any isAsciiWs || sub.toList.any isAsciiWs ||
          (main == "*" && sub != "*") then
        none
      else
        let qParam? := params.findSome? fun p ↦
          match p.splitOn "=" with
          | [k, v] =>
            if asciiToLower k.trimAscii.toString == "q" then some v else none
          | _ => none
        match qParam? with
        | none => some { mainType := main, subType := sub, quality := 1000 }
        | some qStr =>
          (parseQuality? qStr).map fun q ↦
            { mainType := main, subType := sub, quality := q }
    | _ => none

/-- Parse an HTTP `Accept` header into media ranges, ignoring malformed entries. -/
def parseAccept (raw : String) : List MediaRange :=
  (raw.splitOn ",").filterMap parseMediaRange?

/-- Specificity score if `range` matches `offered` (`3` exact, `2` `type/*`, `1` `*/*`,
`0` no match). -/
def matchSpecificity (range : MediaRange) (offeredMain offeredSub : String) : Nat :=
  if range.mainType == "*" && range.subType == "*" then 1
  else if range.mainType == offeredMain && range.subType == "*" then 2
  else if range.mainType == offeredMain && range.subType == offeredSub then 3
  else 0

/-- Negotiate the best media type from `offered` given an optional `Accept` header.
When `accept? = none`, selects `offered.head?`. Otherwise selects the offered type with the
highest matching `(quality, specificity)` where `quality > 0`, breaking ties by `offered` order. -/
def negotiateMediaType (accept? : Option String) (offered : List String) : Option String :=
  match accept? with
  | none => offered.head?
  | some raw =>
    let ranges := parseAccept raw
    let score (mt : String) : Option (Nat × Nat) :=
      match (mediaTypeEssence mt).splitOn "/" with
      | [m, s] =>
        let best := ranges.foldl (init := (0, 0)) fun (bSpec, bQual) r ↦
          let sp := matchSpecificity r m s
          if sp > 0 && (sp > bSpec || (sp == bSpec && r.quality > bQual)) then (sp, r.quality)
          else (bSpec, bQual)
        if best.1 > 0 && best.2 > 0 then some (best.2, best.1) else none
      | _ => none
    let chosen := offered.foldl (init := (none : Option (String × Nat × Nat))) fun acc mt ↦
      match score mt, acc with
      | none, _ => acc
      | some (q, sp), none => some (mt, q, sp)
      | some (q, sp), some (_, bq, bsp) =>
        if q > bq || (q == bq && sp > bsp) then some (mt, q, sp) else acc
    chosen.map Prod.fst

/-- Response sum allowing an endpoint to answer with either JSON (`α`) or UTF-8 plain text. -/
inductive JsonOrText (α : Type) : Type where
  /-- JSON response body (`application/json`). -/
  | json (val : α)
  /-- Plain-text response body (`text/plain; charset=utf-8`). -/
  | text (val : String)
  deriving DecidableEq, BEq, Repr

/-- Lawful response codec for `JsonOrText α` at any status. -/
instance instHttpResponseCodecJsonOrText (status : Std.Http.Status) (α : Type)
    [ia : HasSchema α] : HttpResponseCodec status (JsonOrText α) where
  encodeResp
    | .json a => ⟨status, [], .json (HasSchema.encodeJson a)⟩
    | .text s => ⟨status, [], .raw "text/plain; charset=utf-8" s.toUTF8⟩
  decodeResp resp :=
    if statusCodeEq resp.status status then
      match resp.body with
      | .json j => (HasSchema.decodeJson (α := α) j).map JsonOrText.json
      | .raw ct bytes =>
        let normCt := mediaTypeEssence ct
        if normCt == "text/plain" then
          match String.fromUTF8? bytes with
          | some s => .ok (.text s)
          | none => .error (.parseError "valid UTF-8" "invalid bytes")
        else
          .error (.parseError "application/json or text/plain" ct)
      | .empty => .error (.parseError "json or text body" "empty")
    else
      .error (.parseError s!"status {status.toCode}" s!"{resp.status.toCode}")
  describe := .negotiated ia.schema

instance instPreservesStatusJsonOrText (status : Std.Http.Status) (α : Type)
    [HasSchema α] : PreservesStatus status (JsonOrText α) where
  status_eq
    | .json _ => rfl
    | .text _ => rfl

instance instLawfulHttpResponseCodecJsonOrText (status : Std.Http.Status) (α : Type)
    [HasSchema α] [LawfulHasSchema α] : LawfulHttpResponseCodec status (JsonOrText α) where
  decode_encode
    | .json a => by
      simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp,
        LawfulHasSchema.decodeJson_encodeJson, Except.map]
    | .text s => by
      have hct : (mediaTypeEssence "text/plain; charset=utf-8" == "text/plain") = true := by decide
      simp [HttpResponseCodec.encodeResp, HttpResponseCodec.decodeResp, hct,
        String.toUTF8_eq_toByteArray, String.fromUTF8?, s.isValidUTF8]

instance instHasResponseSchemaJsonOrText (status : Std.Http.Status) (α : Type)
    [ia : HasSchema α] : HasResponseSchema status (JsonOrText α) :=
  ⟨.negotiated ia.schema⟩

end PolyFunServer.Api
