module

public import Lean.Data.Json
public import PolyFunServer.Schema.Schema
public import PolyFunServer.Schema.DecodeError
public import PolyFunServer.Schema.TextCodec

/-!
# Configurable canonical JSON codec for closed wire schemas

Encodes and decodes `Scalar` and `Schema` values to and from `Lean.Json` under
configurable `JsonOptions`:

* `.nat` and `.int` use exact `Lean.JsonNumber` values with `exponent := 0`.
* `.bytes` uses unpadded RFC 4648 §5 base64url strings.
* `.unit` encodes as `Lean.Json.null`.
* `OptionStyle.nullable` (default): `none ↦ null`, `some v ↦ v` (wrapping as
  `{"some": v}` only when `inner.canBeNull = true`). `OptionStyle.wrapped`: always
  wraps `some v` as `{"some": v}`.
* `TagStyle`: `.adjacent` (default `"tag"` / `"value"`), `.external` (`{"A": ...}`),
  or `.internal` (`{tagField: "A", ...}`).
* `.record fields` inserts fields right-to-left into `Std.TreeMap.Raw` so lookup
  lemmas follow directly from `isWFFor` and `getElem?_insert`.

`Schema.encodeJson` and `Schema.decodeJson` specialize `encodeJsonWith {}` /
`decodeJsonWith {}`.
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

namespace JsonCodecInternal

/-- Construct the underlying map for a single-entry JSON object `{(k, v)}`. -/
abbrev singleObjMap (k : String) (v : Json) : Std.TreeMap.Raw String Json compare :=
  (Std.TreeMap.Raw.empty : Std.TreeMap.Raw String Json compare).insert k v

/-- Construct the underlying map for a two-entry JSON object `{(k₁, v₁), (k₂, v₂)}`. -/
abbrev pairObjMap (k₁ : String) (v₁ : Json) (k₂ : String) (v₂ : Json) :
    Std.TreeMap.Raw String Json compare :=
  ((Std.TreeMap.Raw.empty : Std.TreeMap.Raw String Json compare).insert k₂ v₂).insert k₁ v₁

/-- Construct a single-entry JSON object `{(k, v)}`. -/
def mkSingleObj (k : String) (v : Json) : Json := Json.obj (singleObjMap k v)

/-- Construct a two-entry JSON object `{(k₁, v₁), (k₂, v₂)}`. -/
def mkPairObj (k₁ : String) (v₁ : Json) (k₂ : String) (v₂ : Json) : Json :=
  Json.obj (pairObjMap k₁ v₁ k₂ v₂)

end JsonCodecInternal

/-- Encode a scalar value as canonical `Lean.Json`. -/
def Scalar.encodeJson : (s : Scalar) → s.Denote → Json
  | .unit, _ => Json.null
  | .bool, b => Json.bool b
  | .nat, n => Json.num { mantissa := Int.ofNat n, exponent := 0 }
  | .int, i => Json.num { mantissa := i, exponent := 0 }
  | .string, s => Json.str s
  | .bytes, bs => Json.str (base64UrlEncode bs)

/-- Decode a `Lean.Json` value into a scalar value. -/
def Scalar.decodeJson : (s : Scalar) → Json → Except DecodeError s.Denote
  | .unit, Json.null => .ok ()
  | .unit, j => .error (.parse "null" j.compress)
  | .bool, Json.bool b => .ok b
  | .bool, j => .error (.parse "bool" j.compress)
  | .nat, Json.num num =>
    if num.exponent == 0 && num.mantissa ≥ 0 then .ok num.mantissa.toNat
    else .error (.parse "nat" num.toString)
  | .nat, j => .error (.parse "nat" j.compress)
  | .int, Json.num num =>
    if num.exponent == 0 then .ok num.mantissa
    else .error (.parse "int" num.toString)
  | .int, j => .error (.parse "int" j.compress)
  | .string, Json.str s => .ok s
  | .string, j => .error (.parse "string" j.compress)
  | .bytes, Json.str s => base64UrlDecode s
  | .bytes, j => .error (.parse "base64url string" j.compress)

mutual
  /-- Encode a structured wire value as `Lean.Json` using `opts`.
  Precondition: `s.isWFFor opts = true`. -/
  def Schema.encodeJsonWith (opts : JsonOptions) : (s : Schema) → s.Denote → Json
    | .scalar s _, v => s.encodeJson v
    | .option _, none => Json.null
    | .option inner, some v =>
      if opts.optionStyle.wraps inner then
        JsonCodecInternal.mkSingleObj "some" (inner.encodeJsonWith opts v)
      else
        inner.encodeJsonWith opts v
    | .array elem, xs => Json.arr (xs.map (elem.encodeJsonWith opts))
    | .dict val, mp => Json.obj (StringMap.toRawTreeMap (mp.map (val.encodeJsonWith opts)))
    | .record fields, v => Json.obj (fields.encodeRecordJsonMapWith opts v)
    | .tagged vars, v => vars.encodeTaggedJsonWith opts v
    | .dynamic _, v => v.toJson
    | .named _ body _, v => body.encodeJsonWith opts v

  /-- Encode a record entry spine right-to-left into a `Std.TreeMap.Raw` using `opts`. -/
  def Entries.encodeRecordJsonMapWith (opts : JsonOptions) :
      (fs : Entries) → fs.RecordDenote → Std.TreeMap.Raw String Json compare
    | .nil, _ => Std.TreeMap.Raw.empty
    | .cons name _ f r, (vf, vr) =>
      (r.encodeRecordJsonMapWith opts vr).insert name (f.encodeJsonWith opts vf)

  /-- Encode a tagged union value using `opts.tagStyle`. -/
  def Entries.encodeTaggedJsonWith (opts : JsonOptions) :
      (vs : Entries) → vs.TaggedDenote → Json
    | .nil, v => nomatch v
    | .cons tag _ p _, .inl vp =>
      let enc := p.encodeJsonWith opts vp
      match opts.tagStyle with
      | .adjacent tf vf => JsonCodecInternal.mkPairObj tf (Json.str tag) vf enc
      | .external => JsonCodecInternal.mkSingleObj tag enc
      | .internal tf =>
        match enc with
        | Json.obj m => Json.obj (m.insert tf (Json.str tag))
        | other => JsonCodecInternal.mkPairObj tf (Json.str tag) "value" other
    | .cons _ _ _ r, .inr vr => r.encodeTaggedJsonWith opts vr
end

mutual
  /-- Decode a `Lean.Json` value according to schema `s` using `opts`. -/
  def Schema.decodeJsonWith (opts : JsonOptions) :
      (s : Schema) → Json → Except DecodeError s.Denote
    | .scalar s _, j => s.decodeJson j
    | .option _, Json.null => .ok none
    | .option inner, j =>
      if opts.optionStyle.wraps inner then
        match j with
        | Json.obj m =>
          match m.get? "some" with
          | some v => (inner.decodeJsonWith opts v).map some
          | none => .error (.missingField "some")
        | _ => .error (.parse "wrapped option object" j.compress)
      else
        (inner.decodeJsonWith opts j).map some
    | .array elem, Json.arr xs => xs.mapM (elem.decodeJsonWith opts)
    | .array _, j => .error (.parse "array" j.compress)
    | .dict val, Json.obj m => StringMap.mapM (val.decodeJsonWith opts) (StringMap.ofRawTreeMap m)
    | .dict _, j => .error (.parse "object map" j.compress)
    | .record fields, Json.obj m => fields.decodeRecordJsonMapWith opts m
    | .record _, j => .error (.parse "object" j.compress)
    | .tagged vars, Json.obj m =>
      match opts.tagStyle with
      | .adjacent tf vf =>
        match m.get? tf, m.get? vf with
        | some (Json.str tag), some val => vars.decodeTaggedJsonWith opts tag val
        | none, _ => .error (.missingField tf)
        | some _, none => .error (.missingField vf)
        | some tj, _ => .error (.parse "string tag" tj.compress)
      | .external =>
        match m.toList with
        | [(tag, val)] => vars.decodeTaggedJsonWith opts tag val
        | _ => .error (.parse "externally tagged object" (Json.obj m).compress)
      | .internal tf =>
        match m.get? tf with
        | some (Json.str tag) => vars.decodeTaggedJsonWith opts tag (Json.obj m)
        | none => .error (.missingField tf)
        | some tj => .error (.parse "string tag" tj.compress)
    | .tagged _, j => .error (.parse "tagged union object" j.compress)
    | .dynamic _, j => WireVal.ofJson j
    | .named _ body _, j => body.decodeJsonWith opts j

  /-- Decode a record entry spine from a JSON object map using `opts`. -/
  def Entries.decodeRecordJsonMapWith (opts : JsonOptions) :
      (fs : Entries) → Std.TreeMap.Raw String Json compare → Except DecodeError fs.RecordDenote
    | .nil, _ => .ok ()
    | .cons name _ f r, m =>
      match m.get? name with
      | none => .error (.missingField name)
      | some vj => do
        let vf ← f.decodeJsonWith opts vj
        let vr ← r.decodeRecordJsonMapWith opts m
        pure (vf, vr)

  /-- Decode a tagged union payload given its string discriminator `tag` using `opts`. -/
  def Entries.decodeTaggedJsonWith (opts : JsonOptions) :
      (vs : Entries) → String → Json → Except DecodeError vs.TaggedDenote
    | .nil, tag, _ => .error (.unknownTag tag)
    | .cons vtag _ p r, tag, j =>
      if tag == vtag then (p.decodeJsonWith opts j).map .inl
      else (r.decodeTaggedJsonWith opts tag j).map .inr
end

/-- Encode a structured wire value using default JSON options (`{}`). -/
abbrev Schema.encodeJson : (s : Schema) → s.Denote → Json := Schema.encodeJsonWith {}

/-- Decode a `Lean.Json` value using default JSON options (`{}`). -/
abbrev Schema.decodeJson : (s : Schema) → Json → Except DecodeError s.Denote :=
  Schema.decodeJsonWith {}

end PolyFunServer.Schema
