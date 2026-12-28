module

public import Lean.Data.Json
public import PolyFunServer.Schema.Schema
public import PolyFunServer.Schema.UrlCodec

/-!
# Canonical JSON codec for closed wire schemas

This module encodes and decodes `Scalar` and `Schema` values to and from
`Lean.Json`, reusing `Init`'s `Array.map` and `Array.mapM`.

Key encoding invariants:

* `.nat` and `.int` use exact `Lean.JsonNumber` values with `exponent := 0`.
* `.bytes` uses unpadded RFC 4648 §5 base64url strings.
* `.unit` encodes as `Lean.Json.null`.
* `.option inner` encodes `none` as `Lean.Json.null`. When `inner.canBeNull`
  is `false`, `some v` encodes directly as `inner.encodeJson v` (idiomatic
  JSON `T | null`); when `inner.canBeNull` is `true` (e.g. `Option (Option α)`
  or `Option Unit`), `some v` wraps as `{"some": inner.encodeJson v}` so
  `none` and `some none` never collide.
* `.record fields` inserts fields right-to-left into `Std.TreeMap.Raw` so
  lookup lemmas in `Soundness.lean` follow directly from `WF` + `getElem?_insert`.
* `.tagged variants` encodes as `{"tag": "<tag>", "value": <payload>}`.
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
def mkSingleObj (k : String) (v : Json) : Json :=
  Json.obj (singleObjMap k v)

/-- Construct a two-entry JSON object `{(k₁, v₁), (k₂, v₂)}`. -/
def mkPairObj (k₁ : String) (v₁ : Json) (k₂ : String) (v₂ : Json) : Json :=
  Json.obj (pairObjMap k₁ v₁ k₂ v₂)

/-- Encode a scalar value as canonical `Lean.Json`. -/
def Scalar.encodeJson : (s : Scalar) → s.Denote → Json
  | .unit,   _  => Json.null
  | .bool,   b  => Json.bool b
  | .nat,    n  => Json.num { mantissa := Int.ofNat n, exponent := 0 }
  | .int,    i  => Json.num { mantissa := i, exponent := 0 }
  | .string, s  => Json.str s
  | .bytes,  bs => Json.str (base64UrlEncode bs)

/-- Decode a `Lean.Json` value into a scalar value. -/
def Scalar.decodeJson : (s : Scalar) → Json → Except DecodeError s.Denote
  | .unit,   Json.null => .ok ()
  | .unit,   j         => .error (.parseError "null" j.compress)
  | .bool,   Json.bool b => .ok b
  | .bool,   j           => .error (.parseError "bool" j.compress)
  | .nat,    Json.num num =>
      if num.exponent == 0 && num.mantissa ≥ 0 then
        .ok num.mantissa.toNat
      else
        .error (.parseError "nat" num.toString)
  | .nat,    j            => .error (.parseError "nat" j.compress)
  | .int,    Json.num num =>
      if num.exponent == 0 then
        .ok num.mantissa
      else
        .error (.parseError "int" num.toString)
  | .int,    j            => .error (.parseError "int" j.compress)
  | .string, Json.str s => .ok s
  | .string, j          => .error (.parseError "string" j.compress)
  | .bytes,  Json.str s => base64UrlDecode s
  | .bytes,  j          => .error (.parseError "base64url string" j.compress)

mutual
  /-- Encode a structured wire value as canonical `Lean.Json`. -/
  def Schema.encodeJson : (s : Schema) → s.Denote → Json
    | .scalar s,       v       => s.encodeJson v
    | .option _,       none    => Json.null
    | .option inner,   some v  =>
        if inner.canBeNull then
          mkSingleObj "some" (inner.encodeJson v)
        else
          inner.encodeJson v
    | .array elem,     xs      => Json.arr (xs.map elem.encodeJson)
    | .dict val,       mp      => Json.obj (JsonMap.toTreeMap (mp.map val.encodeJson))
    | .record fields,  v       => Json.obj (fields.encodeRecordMap v)
    | .tagged vars,    v       => vars.encodeTagged v
    | .dynamic _,      v       => v.toJson
    | .named _ _ body, v       => body.encodeJson v

  /-- Encode a record entry spine right-to-left into a `Std.TreeMap.Raw`. -/
  def Entries.encodeRecordMap :
      (fs : Entries) → fs.RecordDenote → Std.TreeMap.Raw String Json compare
    | .nil,             _        => Std.TreeMap.Raw.empty
    | .cons name _ f r, (vf, vr) => (r.encodeRecordMap vr).insert name (f.encodeJson vf)

  /-- Encode a tagged union value as `{"tag": <tag>, "value": <payload>}`. -/
  def Entries.encodeTagged : (vs : Entries) → vs.TaggedDenote → Json
    | .nil,             v        => nomatch v
    | .cons tag _ p _,  .inl vp  => mkPairObj "tag" (Json.str tag) "value" (p.encodeJson vp)
    | .cons _ _ _ r,    .inr vr  => r.encodeTagged vr
end

mutual
  /-- Decode a `Lean.Json` value according to schema `s`. -/
  def Schema.decodeJson : (s : Schema) → Json → Except DecodeError s.Denote
    | .scalar s,       j         => s.decodeJson j
    | .option _,       Json.null => .ok none
    | .option inner,   j         =>
        if inner.canBeNull then
          match j with
          | Json.obj m =>
              match m.get? "some" with
              | some v => (inner.decodeJson v).map some
              | none   => .error (.missingField "some")
          | _ => .error (.parseError "wrapped option object" j.compress)
        else
          (inner.decodeJson j).map some
    | .array elem,     Json.arr xs => xs.mapM elem.decodeJson
    | .array _,        j           => .error (.parseError "array" j.compress)
    | .dict val,       Json.obj m  => JsonMap.mapM val.decodeJson (JsonMap.ofTreeMap m)
    | .dict _,         j           => .error (.parseError "object map" j.compress)
    | .record fields,  Json.obj m  => fields.decodeRecordMap m
    | .record _,       j           => .error (.parseError "object" j.compress)
    | .tagged vars,    Json.obj m  =>
        match m.get? "tag", m.get? "value" with
        | some (Json.str tag), some val => vars.decodeTagged tag val
        | none, _                       => .error (.missingField "tag")
        | some _, none                  => .error (.missingField "value")
        | some tj, _                    => .error (.parseError "string tag" tj.compress)
    | .tagged _,       j           => .error (.parseError "tagged union object" j.compress)
    | .dynamic _,      j           => JsonVal.ofJson j
    | .named _ _ body, j           => body.decodeJson j

  /-- Decode a record entry spine from a JSON object map. -/
  def Entries.decodeRecordMap :
      (fs : Entries) → Std.TreeMap.Raw String Json compare → Except DecodeError fs.RecordDenote
    | .nil,             _ => .ok ()
    | .cons name _ f r, m =>
        match m.get? name with
        | none    => .error (.missingField name)
        | some vj => do
            let vf ← f.decodeJson vj
            let vr ← r.decodeRecordMap m
            pure (vf, vr)

  /-- Decode a tagged union payload given its string discriminator `tag`. -/
  def Entries.decodeTagged :
      (vs : Entries) → String → Json → Except DecodeError vs.TaggedDenote
    | .nil,              tag, _ => .error (.unknownTag tag)
    | .cons vtag _ p r,  tag, j =>
        if tag == vtag then
          (p.decodeJson j).map .inl
        else
          (r.decodeTagged tag j).map .inr
end

end PolyFunServer.Schema
