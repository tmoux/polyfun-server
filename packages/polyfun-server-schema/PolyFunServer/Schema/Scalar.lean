module

/-!
# Closed scalar universe for wire data

This module defines `PolyFunServer.Schema.Scalar`, the atomic scalar types
supported in URL path captures, query parameters, headers, and JSON primitives,
together with their `Type 0` denotation `Scalar.Denote`.

## Main definitions

* `PolyFunServer.Schema.Scalar`: atomic wire scalar descriptors.
* `PolyFunServer.Schema.Scalar.Denote`: Lean `Type 0` interpretation.
* `PolyFunServer.Schema.Scalar.decEq`: computable decidable equality.
-/

@[expose] public section

namespace PolyFunServer.Schema

/-- Atomic scalar types that serialize to and from a single URL segment, query
parameter, header string, or JSON primitive. -/
inductive Scalar : Type where
  /-- The unit value (`Unit`). -/
  | unit
  /-- A Boolean value (`Bool`). -/
  | bool
  /-- An arbitrary-precision natural number (`Nat`). -/
  | nat
  /-- An arbitrary-precision integer (`Int`). -/
  | int
  /-- A UTF-8 string (`String`). -/
  | string
  /-- Arbitrary raw bytes (`ByteArray`), base64url-encoded in text and JSON. -/
  | bytes
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Denotation of a `Scalar` descriptor into `Type 0`. -/
@[reducible] def Scalar.Denote : Scalar → Type
  | .unit   => Unit
  | .bool   => Bool
  | .nat    => Nat
  | .int    => Int
  | .string => String
  | .bytes  => ByteArray

/-- Descriptive name of a scalar type for error reporting and documentation. -/
def Scalar.label : Scalar → String
  | .unit   => "unit"
  | .bool   => "bool"
  | .nat    => "nat"
  | .int    => "int"
  | .string => "string"
  | .bytes  => "bytes"

/-- Computable decidable equality on the denotation of any scalar. -/
def Scalar.decEq : (s : Scalar) → DecidableEq s.Denote
  | .unit   => inferInstanceAs (DecidableEq Unit)
  | .bool   => inferInstanceAs (DecidableEq Bool)
  | .nat    => inferInstanceAs (DecidableEq Nat)
  | .int    => inferInstanceAs (DecidableEq Int)
  | .string => inferInstanceAs (DecidableEq String)
  | .bytes  => inferInstanceAs (DecidableEq ByteArray)

instance (s : Scalar) : DecidableEq s.Denote := s.decEq

/-- Optional JSON Schema validation keywords carried transparently by `Schema.scalar`,
`RecursiveSchema.scalar`, and `ScalarCodec`. Ignored by wire codecs; emitted by JSON Schema
exporters. -/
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

end PolyFunServer.Schema
