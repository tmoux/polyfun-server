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

`Schema.WF` reuses `Init`'s `List.Pairwise (· ≠ ·)` and captures the exact
minimal invariant required for lossless JSON round-tripping: unique field names
within each record and unique tags within each tagged union.
-/

@[expose] public section

namespace PolyFunServer.Schema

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
    /-- Transparent named wrapper for reusable component schemas. -/
    | named (name : String) (description : Option String := none) (inner : Schema)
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
    | .scalar s       => s.Denote
    | .option inner   => Option inner.Denote
    | .array elem     => Array elem.Denote
    | .dict val       => JsonMap val.Denote
    | .record fields  => fields.RecordDenote
    | .tagged vars    => vars.TaggedDenote
    | .dynamic _      => JsonVal
    | .named _ _ body => body.Denote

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
    | .scalar s       => s.decEq
    | .option inner   =>
        haveI := inner.decEq
        inferInstanceAs (DecidableEq (Option inner.Denote))
    | .array elem     =>
        haveI := elem.decEq
        inferInstanceAs (DecidableEq (Array elem.Denote))
    | .dict val       =>
        haveI := val.decEq
        inferInstanceAs (DecidableEq (JsonMap val.Denote))
    | .record fields  => fields.recordDecEq
    | .tagged vars    => vars.taggedDecEq
    | .dynamic _      => inferInstanceAs (DecidableEq JsonVal)
    | .named _ _ body => body.decEq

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
  | .scalar .unit   => true
  | .scalar _       => false
  | .option _       => true
  | .array _        => false
  | .dict _         => false
  | .record _       => false
  | .tagged _       => false
  | .dynamic _      => true
  | .named _ _ body => body.canBeNull

mutual
  /-- Decidable well-formedness check capturing the exact minimal invariant
  needed for lossless JSON round-tripping: pairwise distinct record field names
  and pairwise distinct tagged union discriminators. -/
  def Schema.WF : Schema → Bool
    | .scalar _       => true
    | .option inner   => inner.WF
    | .array elem     => elem.WF
    | .dict val       => val.WF
    | .record es | .tagged es => decide (es.names.Pairwise (· ≠ ·)) && es.WF
    | .dynamic _      => true
    | .named _ _ body => body.WF

  /-- Decidable well-formedness check for an entry spine. -/
  def Entries.WF : Entries → Bool
    | .nil          => true
    | .cons _ _ f r => f.WF && r.WF
end

end PolyFunServer.Schema
