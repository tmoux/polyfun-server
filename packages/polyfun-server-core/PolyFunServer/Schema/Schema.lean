module

public import PolyFunServer.Schema.Scalar

/-!
# Closed `Type 0` wire schema universe

This module defines the mutual inductive universe `Schema` / `Fields` /
`Variants` for structured wire payloads (JSON bodies, signed token states, and
future OpenAPI generation). Using explicit `Fields` and `Variants` spines keeps
`Schema.Denote` structurally recursive so it reduces definitionally in the Lean
kernel.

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
    /-- A named-field record (JSON object). -/
    | record (fields : Fields)
    /-- A tagged disjoint union (JSON `{"tag": ..., "value": ...}`). -/
    | tagged (variants : Variants)
    /-- Transparent named wrapper (for OpenAPI `$ref` component schemas). -/
    | named (name : String) (description : Option String := none) (inner : Schema)
    deriving DecidableEq, Repr

  /-- Structural spine of record fields, avoiding nested `List` recursion. -/
  inductive Fields : Type where
    /-- End of record fields (`Unit`). -/
    | nil
    /-- A named field followed by the remaining fields. -/
    | cons (name : String) (doc : Option String := none) (field : Schema) (rest : Fields)
    deriving DecidableEq, Repr

  /-- Structural spine of tagged union variants. -/
  inductive Variants : Type where
    /-- End of union variants (`PEmpty`). -/
    | nil
    /-- A tagged variant followed by the remaining variants. -/
    | cons (tag : String) (doc : Option String := none) (payload : Schema) (rest : Variants)
    deriving DecidableEq, Repr
end

mutual
  /-- Structural denotation of a `Schema` into `Type 0`. -/
  @[reducible] def Schema.Denote : Schema → Type
    | .scalar s       => s.Denote
    | .option inner   => Option inner.Denote
    | .array elem     => Array elem.Denote
    | .record fields  => fields.Denote
    | .tagged vars    => vars.Denote
    | .named _ _ body => body.Denote

  /-- Uniform 2-clause structural denotation of `Fields` into `Type 0`. -/
  @[reducible] def Fields.Denote : Fields → Type
    | .nil            => Unit
    | .cons _ _ f r   => f.Denote × r.Denote

  /-- Uniform 2-clause structural denotation of `Variants` into `Type 0`. -/
  @[reducible] def Variants.Denote : Variants → Type
    | .nil            => PEmpty
    | .cons _ _ p r   => Sum p.Denote r.Denote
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
    | .record fields  => fields.decEq
    | .tagged vars    => vars.decEq
    | .named _ _ body => body.decEq

  /-- Computable decidable equality on `fs.Denote`. -/
  def Fields.decEq : (fs : Fields) → DecidableEq fs.Denote
    | .nil          => inferInstanceAs (DecidableEq Unit)
    | .cons _ _ f r =>
        haveI := f.decEq
        haveI := r.decEq
        inferInstanceAs (DecidableEq (f.Denote × r.Denote))

  /-- Computable decidable equality on `vs.Denote`. -/
  def Variants.decEq : (vs : Variants) → DecidableEq vs.Denote
    | .nil          => inferInstanceAs (DecidableEq PEmpty)
    | .cons _ _ p r =>
        haveI := p.decEq
        haveI := r.decEq
        inferInstanceAs (DecidableEq (Sum p.Denote r.Denote))
end

instance (s : Schema) : DecidableEq s.Denote := s.decEq
instance (fs : Fields) : DecidableEq fs.Denote := fs.decEq
instance (vs : Variants) : DecidableEq vs.Denote := vs.decEq

/-- Field names of a record spine, in declaration order. -/
def Fields.names : Fields → List String
  | .nil             => []
  | .cons name _ _ r => name :: r.names

/-- Variant tags of a tagged union spine, in declaration order. -/
def Variants.tags : Variants → List String
  | .nil            => []
  | .cons tag _ _ r => tag :: r.tags

/-- Returns `true` iff `s`'s canonical JSON encoding can emit `Lean.Json.null`.
Used by `JsonCodec` so `.option inner` wraps `some` values in `{"some": ...}`
only when `inner.canBeNull = true`, keeping ordinary optional fields as bare
values or `null` while supporting arbitrary nested `Option`s and `Option Unit`. -/
def Schema.canBeNull : Schema → Bool
  | .scalar .unit   => true
  | .scalar _       => false
  | .option _       => true
  | .array _        => false
  | .record _       => false
  | .tagged _       => false
  | .named _ _ body => body.canBeNull

mutual
  /-- Decidable well-formedness check capturing the exact minimal invariant
  needed for lossless JSON round-tripping: pairwise distinct record field names
  and pairwise distinct tagged union discriminators. -/
  def Schema.WF : Schema → Bool
    | .scalar _       => true
    | .option inner   => inner.WF
    | .array elem     => elem.WF
    | .record fields  => decide (fields.names.Pairwise (· ≠ ·)) && fields.WF
    | .tagged vars    => decide (vars.tags.Pairwise (· ≠ ·)) && vars.WF
    | .named _ _ body => body.WF

  /-- Decidable well-formedness check for record field spines. -/
  def Fields.WF : Fields → Bool
    | .nil          => true
    | .cons _ _ f r => f.WF && r.WF

  /-- Decidable well-formedness check for union variant spines. -/
  def Variants.WF : Variants → Bool
    | .nil          => true
    | .cons _ _ p r => p.WF && r.WF
end

end PolyFunServer.Schema
