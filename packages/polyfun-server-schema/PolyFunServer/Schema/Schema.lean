module

public import PolyFunServer.Schema.Scalar
public import PolyFunServer.Schema.Map
public import PolyFunServer.Schema.Recursive

/-!
# Closed `Type 0` wire schema universe

This module defines the mutual inductive universe `Schema` / `Entries` for
structured wire payloads (such as JSON bodies and signed token states). Using
an explicit `Entries` spine for both record fields and tagged union variants
keeps `Schema.Denote` structurally recursive so it reduces definitionally in
the Lean kernel without duplicating the spine type.

Nested `.option` schemas (such as `Option (Option String)`) and `Option Unit`
are permitted without restricting `Schema.WF`. `Schema.canBeNull` identifies
schemas whose canonical JSON encoding can emit `null` so `JsonCodec` wraps
`some` values as `{"some": ...}` only when required for round-trip
injectivity.

`Schema.WF` reuses `Init`'s `List.Pairwise (· ≠ ·)` and enforces unique field names
within each record, unique tags within each tagged union, and `r.WF` on `.dynamic r`.
`Schema.WFFor opts` additionally checks tag-style constraints (`tf ≠ vf` for `.adjacent`
and `internalTagVariantOK tf` for `.internal`).
-/

@[expose] public section

namespace PolyFunServer.Schema

/-- Optional JSON Schema validation keywords carried transparently by `Schema.named` and
`HasAtom`. Ignored by wire codecs; emitted by JSON Schema / OpenAPI exporters. -/
structure ScalarConstraints where
  /-- Minimum string length in Unicode code points (`minLength`). -/
  minLength? : Option Nat := none
  /-- Maximum string length in Unicode code points (`maxLength`). -/
  maxLength? : Option Nat := none
  /-- Inclusive numeric minimum (`minimum`). -/
  minimum? : Option Int := none
  /-- Inclusive numeric maximum (`maximum`). -/
  maximum? : Option Int := none
  /-- Regular-expression pattern constraint (`pattern`). -/
  pattern? : Option String := none
  deriving Repr, DecidableEq

instance : Inhabited ScalarConstraints := ⟨{}⟩

/-- Returns `true` when no constraint keywords are set. -/
def ScalarConstraints.isEmpty (c : ScalarConstraints) : Bool :=
  c.minLength?.isNone && c.maxLength?.isNone && c.minimum?.isNone &&
    c.maximum?.isNone && c.pattern?.isNone

mutual
  /-- Closed `Type 0` universe describing structured wire payloads. -/
  inductive Schema : Type where
    /-- An atomic scalar value. -/
    | scalar (s : Scalar)
    /-- An optional value (`Option inner.Denote`). -/
    | option (inner : Schema)
    /-- A variable-length array (`Array elem.Denote`). -/
    | array (elem : Schema)
    /-- A canonical string-keyed map (`JsonMap val.Denote`). -/
    | dict (val : Schema)
    /-- A named-field record (JSON object). -/
    | record (fields : Entries)
    /-- A tagged disjoint union (JSON `{"tag": ..., "value": ...}`). -/
    | tagged (variants : Entries)
    /-- A recursive or dynamic JSON value (`JsonVal`) described by `recSchema`. -/
    | dynamic (recSchema : RecSchema)
    /-- Transparent named/constrained wrapper for reusable component and refined schemas. -/
    | named (name : String) (description : Option String := none) (inner : Schema)
        (constraints : ScalarConstraints := {})
    deriving Repr, DecidableEq

  /-- Structural spine of named entries (record fields or union variants),
  avoiding nested `List` recursion. -/
  inductive Entries : Type where
    /-- End of entries (`Unit` for records, `PEmpty` for tagged unions). -/
    | nil
    /-- A named entry followed by the remaining entries. -/
    | cons (name : String) (doc : Option String := none) (schema : Schema) (rest : Entries)
    deriving Repr, DecidableEq
end

mutual
  /-- Structural denotation of a `Schema` into `Type 0`. -/
  @[reducible] def Schema.Denote : Schema → Type
    | .scalar s         => s.Denote
    | .option inner     => Option inner.Denote
    | .array elem       => Array elem.Denote
    | .dict val         => JsonMap val.Denote
    | .record fields    => fields.RecordDenote
    | .tagged vars      => vars.TaggedDenote
    | .dynamic _        => JsonVal
    | .named _ _ body _ => body.Denote

  /-- Uniform 2-clause structural denotation of record entries into `Type 0`. -/
  @[reducible] def Entries.RecordDenote : Entries → Type
    | .nil            => Unit
    | .cons _ _ f r   => f.Denote × r.RecordDenote

  /-- Uniform 2-clause structural denotation of tagged union entries into `Type 0`. -/
  @[reducible] def Entries.TaggedDenote : Entries → Type
    | .nil            => PEmpty
    | .cons _ _ p r   => Sum p.Denote r.TaggedDenote
end

mutual
  /-- Computable decidable equality on `s.Denote`. -/
  def Schema.decEq : (s : Schema) → DecidableEq s.Denote
    | .scalar s         => s.decEq
    | .option inner     =>
        haveI := inner.decEq
        inferInstanceAs (DecidableEq (Option inner.Denote))
    | .array elem       =>
        haveI := elem.decEq
        inferInstanceAs (DecidableEq (Array elem.Denote))
    | .dict val         =>
        haveI := val.decEq
        inferInstanceAs (DecidableEq (JsonMap val.Denote))
    | .record fields    => fields.recordDecEq
    | .tagged vars      => vars.taggedDecEq
    | .dynamic _        => inferInstanceAs (DecidableEq JsonVal)
    | .named _ _ body _ => body.decEq

  /-- Computable decidable equality on `es.RecordDenote`. -/
  def Entries.recordDecEq : (es : Entries) → DecidableEq es.RecordDenote
    | .nil          => inferInstanceAs (DecidableEq Unit)
    | .cons _ _ f r =>
        haveI := f.decEq
        haveI := r.recordDecEq
        inferInstanceAs (DecidableEq (f.Denote × r.RecordDenote))

  /-- Computable decidable equality on `es.TaggedDenote`. -/
  def Entries.taggedDecEq : (es : Entries) → DecidableEq es.TaggedDenote
    | .nil          => inferInstanceAs (DecidableEq PEmpty)
    | .cons _ _ p r =>
        haveI := p.decEq
        haveI := r.taggedDecEq
        inferInstanceAs (DecidableEq (Sum p.Denote r.TaggedDenote))
end

instance instDecidableEqSchemaDenote (s : Schema) : DecidableEq s.Denote := s.decEq
instance instDecidableEqRecordDenote (es : Entries) : DecidableEq es.RecordDenote := es.recordDecEq
instance instDecidableEqTaggedDenote (es : Entries) : DecidableEq es.TaggedDenote := es.taggedDecEq

/-- Names (field names or variant tags) of an entry spine, in declaration order. -/
def Entries.names : Entries → List String
  | .nil             => []
  | .cons name _ _ r => name :: r.names

/-- Returns `true` iff `s`'s canonical JSON encoding can emit `Lean.Json.null`.
Used by `JsonCodec` so `.option inner` wraps `some` values in `{"some": ...}`
only when `inner.canBeNull = true`, keeping ordinary optional fields as bare
values or `null` while supporting arbitrary nested `Option`s and `Option Unit`. -/
def Schema.canBeNull : Schema → Bool
  | .scalar .unit     => true
  | .scalar _         => false
  | .option _         => true
  | .array _          => false
  | .dict _           => false
  | .record _         => false
  | .tagged _         => false
  | .dynamic _        => true
  | .named _ _ body _ => body.canBeNull

/-- Tagged-union JSON representation style. -/
inductive TagStyle : Type where
  /-- Adjacent tag and payload fields: `{tagField: "<tag>", valueField: <payload>}`. -/
  | adjacent (tagField : String := "tag") (valueField : String := "value")
  /-- Externally tagged single-key object: `{"<tag>": <payload>}`. -/
  | external
  /-- Internally tagged record object: `{tagField: "<tag>", ...<record fields>}`. -/
  | internal (tagField : String := "type")
  deriving DecidableEq, Repr

/-- `Option` JSON representation style. -/
inductive OptionStyle : Type where
  /-- Bare values when `inner.canBeNull = false`; `{"some": ...}` otherwise. -/
  | nullable
  /-- Always wrap `some v` as `{"some": v}` and encode `none` as `null`. -/
  | wrapped
  deriving DecidableEq, Repr

/-- Options controlling JSON wire formatting in `encodeJsonWith` / `decodeJsonWith`. -/
structure JsonEncodingOptions where
  /-- Tagged-union layout. -/
  tagStyle : TagStyle := .adjacent
  /-- Option layout. -/
  optionStyle : OptionStyle := .nullable
  deriving DecidableEq, Repr

instance : Inhabited JsonEncodingOptions := ⟨{}⟩

/-- Whether `.option inner` wraps `some` as `{"some": ...}` under `optStyle`. -/
def OptionStyle.wraps (optStyle : OptionStyle) (inner : Schema) : Bool :=
  match optStyle with
  | .nullable => inner.canBeNull
  | .wrapped => true

/-- Unwrap transparent `.named` wrappers to inspect the underlying schema constructor. -/
def Schema.unwrapNamed : Schema → Schema
  | .named _ _ body _ => body.unwrapNamed
  | s => s

/-- Check that a tagged-union variant schema is compatible with `.internal tagField`
(its unwrapped body is a `.record` that does not already define `tagField`). -/
def Schema.internalTagVariantOK (tagField : String) (s : Schema) : Bool :=
  match s.unwrapNamed with
  | .record fs => !fs.names.contains tagField
  | _ => false

mutual
  /-- Well-formedness condition guaranteeing lossless round-tripping under `opts`
  (including `r.WF` on `.dynamic r`). -/
  def Schema.WFFor (opts : JsonEncodingOptions) : Schema → Bool
    | .scalar _ => true
    | .option inner => inner.WFFor opts
    | .array elem => elem.WFFor opts
    | .dict val => val.WFFor opts
    | .record es => decide (es.names.Pairwise (· ≠ ·)) && es.WFFor opts
    | .tagged es =>
      let tagOK :=
        match opts.tagStyle with
        | .adjacent tf vf => decide (tf ≠ vf)
        | .external => true
        | .internal tf => es.allSchemas (Schema.internalTagVariantOK tf)
      tagOK && decide (es.names.Pairwise (· ≠ ·)) && es.WFFor opts
    | .dynamic r => r.WF
    | .named _ _ body _ => body.WFFor opts

  /-- Well-formedness check for an `Entries` spine under `opts`. -/
  def Entries.WFFor (opts : JsonEncodingOptions) : Entries → Bool
    | .nil => true
    | .cons _ _ f r => f.WFFor opts && r.WFFor opts

  /-- Check a predicate on every direct variant/field schema of an `Entries` spine. -/
  def Entries.allSchemas (pred : Schema → Bool) : Entries → Bool
    | .nil => true
    | .cons _ _ f r => pred f && r.allSchemas pred
end

/-- Decidable well-formedness check for the default JSON wire format (`{}`). -/
abbrev Schema.WF (s : Schema) : Bool := s.WFFor {}

/-- Decidable well-formedness check for an entry spine under the default JSON format (`{}`). -/
abbrev Entries.WF (es : Entries) : Bool := es.WFFor {}

end PolyFunServer.Schema
