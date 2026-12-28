module

public import Lean.Data.Json
public import PolyFunServer.Schema.Schema
public import PolyFunServer.Schema.UrlCodec

/-!
# Configurable canonical JSON codec for closed wire schemas

Encodes and decodes `Scalar` and `Schema` values to and from `Lean.Json` under
configurable `JsonEncodingOptions`:

* `.nat` and `.int` use exact `Lean.JsonNumber` values with `exponent := 0`.
* `.bytes` uses unpadded RFC 4648 §5 base64url strings.
* `.unit` encodes as `Lean.Json.null`.
* `OptionStyle.nullable` (default): `none ↦ null`, `some v ↦ v` (wrapping as
  `{"some": v}` only when `inner.canBeNull = true`). `OptionStyle.wrapped`: always
  wraps `some v` as `{"some": v}`.
* `TagStyle`: `.adjacent` (default `"tag"` / `"value"`), `.external` (`{"A": ...}`),
  or `.internal` (`{tagField: "A", ...}`).
* `.record fields` inserts fields right-to-left into `Std.TreeMap.Raw` so lookup
  lemmas follow directly from `WFFor` and `getElem?_insert`.

`Schema.encodeJson` and `Schema.decodeJson` specialize `encodeJsonWith {}` /
`decodeJsonWith {}`.
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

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
  | .unit, j => .error (.parseError "null" j.compress)
  | .bool, Json.bool b => .ok b
  | .bool, j => .error (.parseError "bool" j.compress)
  | .nat, Json.num num =>
    if num.exponent == 0 && num.mantissa ≥ 0 then .ok num.mantissa.toNat
    else .error (.parseError "nat" num.toString)
  | .nat, j => .error (.parseError "nat" j.compress)
  | .int, Json.num num =>
    if num.exponent == 0 then .ok num.mantissa
    else .error (.parseError "int" num.toString)
  | .int, j => .error (.parseError "int" j.compress)
  | .string, Json.str s => .ok s
  | .string, j => .error (.parseError "string" j.compress)
  | .bytes, Json.str s => base64UrlDecode s
  | .bytes, j => .error (.parseError "base64url string" j.compress)

mutual
  /-- Encode a structured wire value as `Lean.Json` using `opts`.
  Precondition: `s.WFFor opts = true`. -/
  def Schema.encodeJsonWith (opts : JsonEncodingOptions) : (s : Schema) → s.Denote → Json
    | .scalar s, v => s.encodeJson v
    | .option _, none => Json.null
    | .option inner, some v =>
      if opts.optionStyle.wraps inner then
        mkSingleObj "some" (inner.encodeJsonWith opts v)
      else
        inner.encodeJsonWith opts v
    | .array elem, xs => Json.arr (xs.map (elem.encodeJsonWith opts))
    | .dict val, mp => Json.obj (JsonMap.toTreeMap (mp.map (val.encodeJsonWith opts)))
    | .record fields, v => Json.obj (fields.encodeRecordMapWith opts v)
    | .tagged vars, v => vars.encodeTaggedWith opts v
    | .dynamic _, v => v.toJson
    | .named _ _ body, v => body.encodeJsonWith opts v

  /-- Encode a record entry spine right-to-left into a `Std.TreeMap.Raw` using `opts`. -/
  def Entries.encodeRecordMapWith (opts : JsonEncodingOptions) :
      (fs : Entries) → fs.RecordDenote → Std.TreeMap.Raw String Json compare
    | .nil, _ => Std.TreeMap.Raw.empty
    | .cons name _ f r, (vf, vr) =>
      (r.encodeRecordMapWith opts vr).insert name (f.encodeJsonWith opts vf)

  /-- Encode a tagged union value using `opts.tagStyle`. -/
  def Entries.encodeTaggedWith (opts : JsonEncodingOptions) :
      (vs : Entries) → vs.TaggedDenote → Json
    | .nil, v => nomatch v
    | .cons tag _ p _, .inl vp =>
      let enc := p.encodeJsonWith opts vp
      match opts.tagStyle with
      | .adjacent tf vf => mkPairObj tf (Json.str tag) vf enc
      | .external => mkSingleObj tag enc
      | .internal tf =>
        match enc with
        | Json.obj m => Json.obj (m.insert tf (Json.str tag))
        | other => mkPairObj tf (Json.str tag) "value" other
    | .cons _ _ _ r, .inr vr => r.encodeTaggedWith opts vr
end

mutual
  /-- Decode a `Lean.Json` value according to schema `s` using `opts`. -/
  def Schema.decodeJsonWith (opts : JsonEncodingOptions) :
      (s : Schema) → Json → Except DecodeError s.Denote
    | .scalar s, j => s.decodeJson j
    | .option _, Json.null => .ok none
    | .option inner, j =>
      if opts.optionStyle.wraps inner then
        match j with
        | Json.obj m =>
          match m.get? "some" with
          | some v => (inner.decodeJsonWith opts v).map some
          | none => .error (.missingField "some")
        | _ => .error (.parseError "wrapped option object" j.compress)
      else
        (inner.decodeJsonWith opts j).map some
    | .array elem, Json.arr xs => xs.mapM (elem.decodeJsonWith opts)
    | .array _, j => .error (.parseError "array" j.compress)
    | .dict val, Json.obj m => JsonMap.mapM (val.decodeJsonWith opts) (JsonMap.ofTreeMap m)
    | .dict _, j => .error (.parseError "object map" j.compress)
    | .record fields, Json.obj m => fields.decodeRecordMapWith opts m
    | .record _, j => .error (.parseError "object" j.compress)
    | .tagged vars, Json.obj m =>
      match opts.tagStyle with
      | .adjacent tf vf =>
        match m.get? tf, m.get? vf with
        | some (Json.str tag), some val => vars.decodeTaggedWith opts tag val
        | none, _ => .error (.missingField tf)
        | some _, none => .error (.missingField vf)
        | some tj, _ => .error (.parseError "string tag" tj.compress)
      | .external =>
        match m.toList with
        | [(tag, val)] => vars.decodeTaggedWith opts tag val
        | _ => .error (.parseError "externally tagged object" (Json.obj m).compress)
      | .internal tf =>
        match m.get? tf with
        | some (Json.str tag) => vars.decodeTaggedWith opts tag (Json.obj m)
        | none => .error (.missingField tf)
        | some tj => .error (.parseError "string tag" tj.compress)
    | .tagged _, j => .error (.parseError "tagged union object" j.compress)
    | .dynamic _, j => JsonVal.ofJson j
    | .named _ _ body, j => body.decodeJsonWith opts j

  /-- Decode a record entry spine from a JSON object map using `opts`. -/
  def Entries.decodeRecordMapWith (opts : JsonEncodingOptions) :
      (fs : Entries) → Std.TreeMap.Raw String Json compare → Except DecodeError fs.RecordDenote
    | .nil, _ => .ok ()
    | .cons name _ f r, m =>
      match m.get? name with
      | none => .error (.missingField name)
      | some vj => do
        let vf ← f.decodeJsonWith opts vj
        let vr ← r.decodeRecordMapWith opts m
        pure (vf, vr)

  /-- Decode a tagged union payload given its string discriminator `tag` using `opts`. -/
  def Entries.decodeTaggedWith (opts : JsonEncodingOptions) :
      (vs : Entries) → String → Json → Except DecodeError vs.TaggedDenote
    | .nil, tag, _ => .error (.unknownTag tag)
    | .cons vtag _ p r, tag, j =>
      if tag == vtag then (p.decodeJsonWith opts j).map .inl
      else (r.decodeTaggedWith opts tag j).map .inr
end

/-- Encode a structured wire value using default JSON options (`{}`). -/
abbrev Schema.encodeJson : (s : Schema) → s.Denote → Json := Schema.encodeJsonWith {}

/-- Decode a `Lean.Json` value using default JSON options (`{}`). -/
abbrev Schema.decodeJson : (s : Schema) → Json → Except DecodeError s.Denote :=
  Schema.decodeJsonWith {}

/-- Encode a record spine using default JSON options (`{}`). -/
abbrev Entries.encodeRecordMap :
    (fs : Entries) → fs.RecordDenote → Std.TreeMap.Raw String Json compare :=
  Entries.encodeRecordMapWith {}

/-- Decode a record spine using default JSON options (`{}`). -/
abbrev Entries.decodeRecordMap :
    (fs : Entries) → Std.TreeMap.Raw String Json compare → Except DecodeError fs.RecordDenote :=
  Entries.decodeRecordMapWith {}

/-- Encode a tagged union value using default JSON options (`{}`). -/
abbrev Entries.encodeTagged : (vs : Entries) → vs.TaggedDenote → Json :=
  Entries.encodeTaggedWith {}

/-- Decode a tagged union payload using default JSON options (`{}`). -/
abbrev Entries.decodeTagged :
    (vs : Entries) → String → Json → Except DecodeError vs.TaggedDenote :=
  Entries.decodeTaggedWith {}

end PolyFunServer.Schema
