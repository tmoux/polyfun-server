/-
Copyright (c) 2026 polyfun-server Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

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

## Main definitions

* `PolyFunServer.Schema.Schema`, `Fields`, `Variants`: closed wire universe.
* `PolyFunServer.Schema.Schema.Denote`: structural `Type 0` denotation.
* `PolyFunServer.Schema.Schema.decEq`: computable decidable equality.
* `PolyFunServer.Schema.Schema.canBeNull`: nullability predicate for JSON.
* `PolyFunServer.Schema.Schema.WF`: decidable well-formedness check.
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

/-- Returns `true` iff no element appears more than once in `xs`. -/
def allDistinct : List String → Bool
  | []      => true
  | x :: xs => !(xs.contains x) && allDistinct xs

@[simp] theorem allDistinct_nil : allDistinct [] = true := rfl

theorem allDistinct_cons {x : String} {xs : List String} :
    allDistinct (x :: xs) = true ↔ x ∉ xs ∧ allDistinct xs = true := by
  simp [allDistinct]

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

/-- Returns `true` iff a tagged union spine has no variants. -/
def Variants.isEmpty : Variants → Bool
  | .nil        => true
  | .cons ..    => false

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
  /-- Decidable well-formedness check for wire schemas. Requires non-empty
  unique record field names, non-empty unique variant tags in non-empty tagged
  unions, and non-empty `.named` identifiers. Nested `.option`s are allowed. -/
  def Schema.WF : Schema → Bool
    | .scalar _       => true
    | .option inner   => inner.WF
    | .array elem     => elem.WF
    | .record fields  => allDistinct fields.names && fields.WF
    | .tagged vars    => !vars.isEmpty && allDistinct vars.tags && vars.WF
    | .named name _ b => !name.isEmpty && b.WF

  /-- Decidable well-formedness check for record field spines. -/
  def Fields.WF : Fields → Bool
    | .nil             => true
    | .cons name _ f r => !name.isEmpty && f.WF && r.WF

  /-- Decidable well-formedness check for union variant spines. -/
  def Variants.WF : Variants → Bool
    | .nil            => true
    | .cons tag _ p r => !tag.isEmpty && p.WF && r.WF
end

end PolyFunServer.Schema
