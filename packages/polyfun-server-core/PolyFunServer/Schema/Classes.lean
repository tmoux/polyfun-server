/-
Copyright (c) 2026 polyfun-server Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PolyFunServer.Schema.JsonCodec

/-!
# Codec typeclasses and built-in instances

This module defines the two-tier codec interface:

* `HasAtom α` / `LawfulHasAtom α` / `AtomCodec α` for single URL path
  segments, query parameters, and headers over `Scalar`.
* `HasSchema α` / `LawfulHasSchema α` / `BodyCodec α` for structured JSON
  bodies and signed token payloads over `Schema`.

Instances are provided for primitives, fixed-width unsigned integers, `Fin k`,
arbitrary decidable subtype refinements `{ x : α // p x }`, `Option`, `Array`,
`List`, `Prod`, `Sum`, and `Except`.

## Main definitions

* `PolyFunServer.Schema.HasAtom`, `LawfulHasAtom`, `AtomCodec`
* `PolyFunServer.Schema.HasSchema`, `LawfulHasSchema`, `BodyCodec`
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

/-! ## Atomic URL/header codecs -/

/-- Bridges a domain type `α` to an atomic `Scalar` wire representation for URL
captures, query parameters, and headers. `ofScalar` is fallible so refined
types reject invalid wire values cleanly. -/
class HasAtom (α : Type) where
  /-- Underlying wire scalar descriptor. -/
  scalar : Scalar
  /-- Encode a domain value to the scalar wire representation. -/
  toScalar : α → scalar.Denote
  /-- Decode (and validate) a domain value from the scalar representation. -/
  ofScalar : scalar.Denote → Except DecodeError α

/-- Lawfulness obligation ensuring `HasAtom.ofScalar` is a left inverse of
`HasAtom.toScalar`. -/
class LawfulHasAtom (α : Type) [inst : HasAtom α] : Prop where
  /-- Decoding an encoded value recovers the original value. -/
  ofScalar_toScalar : ∀ x : α, inst.ofScalar (inst.toScalar x) = .ok x

/-- First-class bundled atomic codec value. -/
structure AtomCodec (α : Type) where
  /-- Underlying wire scalar descriptor. -/
  scalar : Scalar
  /-- Encode a domain value to the scalar wire representation. -/
  toScalar : α → scalar.Denote
  /-- Decode (and validate) a domain value from the scalar representation. -/
  ofScalar : scalar.Denote → Except DecodeError α

/-- Build an `AtomCodec α` from its `[HasAtom α]` instance. -/
def AtomCodec.ofHasAtom (α : Type) [inst : HasAtom α] : AtomCodec α :=
  ⟨inst.scalar, inst.toScalar, inst.ofScalar⟩

/-- Encode a domain value directly to canonical text via `HasAtom`. -/
def HasAtom.encodeText {α : Type} [inst : HasAtom α] (x : α) : String :=
  inst.scalar.encodeText (inst.toScalar x)

/-- Decode canonical text directly into a domain value via `HasAtom`. -/
def HasAtom.decodeText {α : Type} [inst : HasAtom α] (raw : String) : Except DecodeError α :=
  inst.scalar.decodeText raw >>= inst.ofScalar

/-! ## Structured body and token-state codecs -/

/-- Bridges a domain type `α` to the closed `Type 0` `Schema` universe for JSON
bodies, signed token states, and OpenAPI schema generation. -/
class HasSchema (α : Type) where
  /-- Underlying wire schema descriptor. -/
  schema : Schema
  /-- Convert a domain value into the schema's wire representation. -/
  toWire : α → schema.Denote
  /-- Convert (and validate) a wire representation into a domain value. -/
  ofWire : schema.Denote → Except DecodeError α

/-- Lawfulness obligation ensuring `schema.WF = true` and `ofWire` is a left
inverse of `toWire`. -/
class LawfulHasSchema (α : Type) [inst : HasSchema α] : Prop where
  /-- The wire schema is well-formed. -/
  wf : inst.schema.WF = true
  /-- Decoding an encoded wire value recovers the original value. -/
  ofWire_toWire : ∀ x : α, inst.ofWire (inst.toWire x) = .ok x

/-- First-class bundled body codec value. -/
structure BodyCodec (α : Type) where
  /-- HTTP media type header value. -/
  contentType : String := "application/json"
  /-- Underlying wire schema descriptor. -/
  schema : Schema
  /-- Convert a domain value into the schema's wire representation. -/
  toWire : α → schema.Denote
  /-- Convert (and validate) a wire representation into a domain value. -/
  ofWire : schema.Denote → Except DecodeError α

/-- Build a JSON `BodyCodec α` from its `[HasSchema α]` instance. -/
def BodyCodec.json (α : Type) [inst : HasSchema α] : BodyCodec α :=
  { schema := inst.schema, toWire := inst.toWire, ofWire := inst.ofWire }

/-- Encode a domain value directly to canonical `Lean.Json` via `HasSchema`. -/
def HasSchema.encodeJson {α : Type} [inst : HasSchema α] (x : α) : Json :=
  inst.schema.encodeJson (inst.toWire x)

/-- Decode canonical `Lean.Json` directly into a domain value via `HasSchema`. -/
def HasSchema.decodeJson {α : Type} [inst : HasSchema α] (j : Json) : Except DecodeError α :=
  inst.schema.decodeJson j >>= inst.ofWire

/-! ## Primitive `HasAtom` instances -/

instance : HasAtom Unit := ⟨.unit, id, .ok⟩
instance : HasAtom Bool := ⟨.bool, id, .ok⟩
instance : HasAtom Nat := ⟨.nat, id, .ok⟩
instance : HasAtom Int := ⟨.int, id, .ok⟩
instance : HasAtom String := ⟨.string, id, .ok⟩
instance : HasAtom ByteArray := ⟨.bytes, id, .ok⟩

instance : LawfulHasAtom Unit := ⟨fun _ ↦ rfl⟩
instance : LawfulHasAtom Bool := ⟨fun _ ↦ rfl⟩
instance : LawfulHasAtom Nat := ⟨fun _ ↦ rfl⟩
instance : LawfulHasAtom Int := ⟨fun _ ↦ rfl⟩
instance : LawfulHasAtom String := ⟨fun _ ↦ rfl⟩
instance : LawfulHasAtom ByteArray := ⟨fun _ ↦ rfl⟩

/-- `HasAtom` instance for `Fin k` rejecting out-of-range natural numbers. -/
instance (k : Nat) : HasAtom (Fin k) where
  scalar := .nat
  toScalar i := i.val
  ofScalar n :=
    if h : n < k then .ok ⟨n, h⟩
    else .error (.invalidValue s!"expected < {k}, got {n}")

instance (k : Nat) : LawfulHasAtom (Fin k) where
  ofScalar_toScalar i := by
    change (if h : i.val < k then Except.ok (⟨i.val, h⟩ : Fin k)
      else Except.error (DecodeError.invalidValue s!"expected < {k}, got {i.val}")) = Except.ok i
    simp [i.isLt]

/-- Generic `HasAtom` instance for decidable subtype refinements. -/
instance {α : Type} [inst : HasAtom α] (p : α → Prop) [DecidablePred p] :
    HasAtom { x : α // p x } where
  scalar := inst.scalar
  toScalar x := inst.toScalar x.val
  ofScalar w := do
    let v ← inst.ofScalar w
    if h : p v then .ok ⟨v, h⟩
    else .error (.invalidValue "refinement predicate failed")

instance {α : Type} [inst : HasAtom α] [law : LawfulHasAtom α]
    (p : α → Prop) [DecidablePred p] : LawfulHasAtom { x : α // p x } where
  ofScalar_toScalar x := by
    change (inst.ofScalar (inst.toScalar x.val) >>= fun v ↦
      if h : p v then .ok ⟨v, h⟩ else .error (.invalidValue "refinement predicate failed")) =
      .ok x
    rw [law.ofScalar_toScalar]
    simp [bind, Except.bind, x.property]

instance : HasAtom UInt8 where
  scalar := .nat
  toScalar x := x.toNat
  ofScalar n :=
    if n < UInt8.size then .ok (UInt8.ofNat n)
    else .error (.invalidValue s!"expected UInt8, got {n}")

instance : LawfulHasAtom UInt8 where
  ofScalar_toScalar x := by
    change (if x.toNat < UInt8.size then Except.ok (UInt8.ofNat x.toNat)
      else Except.error (DecodeError.invalidValue s!"expected UInt8, got {x.toNat}")) =
      Except.ok x
    simp [UInt8.toNat_lt_size, UInt8.ofNat_toNat]

instance : HasAtom UInt16 where
  scalar := .nat
  toScalar x := x.toNat
  ofScalar n :=
    if n < UInt16.size then .ok (UInt16.ofNat n)
    else .error (.invalidValue s!"expected UInt16, got {n}")

instance : LawfulHasAtom UInt16 where
  ofScalar_toScalar x := by
    change (if x.toNat < UInt16.size then Except.ok (UInt16.ofNat x.toNat)
      else Except.error (DecodeError.invalidValue s!"expected UInt16, got {x.toNat}")) =
      Except.ok x
    simp [UInt16.toNat_lt_size, UInt16.ofNat_toNat]

instance : HasAtom UInt32 where
  scalar := .nat
  toScalar x := x.toNat
  ofScalar n :=
    if n < UInt32.size then .ok (UInt32.ofNat n)
    else .error (.invalidValue s!"expected UInt32, got {n}")

instance : LawfulHasAtom UInt32 where
  ofScalar_toScalar x := by
    change (if x.toNat < UInt32.size then Except.ok (UInt32.ofNat x.toNat)
      else Except.error (DecodeError.invalidValue s!"expected UInt32, got {x.toNat}")) =
      Except.ok x
    simp [UInt32.toNat_lt_size, UInt32.ofNat_toNat]

instance : HasAtom UInt64 where
  scalar := .nat
  toScalar x := x.toNat
  ofScalar n :=
    if n < UInt64.size then .ok (UInt64.ofNat n)
    else .error (.invalidValue s!"expected UInt64, got {n}")

instance : LawfulHasAtom UInt64 where
  ofScalar_toScalar x := by
    change (if x.toNat < UInt64.size then Except.ok (UInt64.ofNat x.toNat)
      else Except.error (DecodeError.invalidValue s!"expected UInt64, got {x.toNat}")) =
      Except.ok x
    simp [UInt64.toNat_lt_size, UInt64.ofNat_toNat]

/-! ## `HasSchema` instances -/

/-- Default low-priority `HasSchema` instance lifted from any `HasAtom`. -/
instance (priority := low) hasSchemaOfHasAtom {α : Type} [inst : HasAtom α] : HasSchema α where
  schema := .scalar inst.scalar
  toWire := inst.toScalar
  ofWire := inst.ofScalar

instance (priority := low) lawfulHasSchemaOfHasAtom
    {α : Type} [HasAtom α] [law : LawfulHasAtom α] : LawfulHasSchema α where
  wf := rfl
  ofWire_toWire := law.ofScalar_toScalar

instance {α : Type} [inst : HasSchema α] : HasSchema (Option α) where
  schema := .option inst.schema
  toWire
    | none   => none
    | some x => some (inst.toWire x)
  ofWire
    | none   => .ok none
    | some w => (inst.ofWire w).map some

instance {α : Type} [inst : HasSchema α] [law : LawfulHasSchema α] :
    LawfulHasSchema (Option α) where
  wf := law.wf
  ofWire_toWire
    | none   => rfl
    | some x => by
        change (inst.ofWire (inst.toWire x)).map some = .ok (some x)
        rw [law.ofWire_toWire]
        rfl

/-- Decode a list of wire values sequentially through `f`. -/
def mapExcept {α β : Type} (f : α → Except DecodeError β) :
    List α → Except DecodeError (List β)
  | []      => .ok []
  | x :: xs => do
      let y ← f x
      let ys ← mapExcept f xs
      pure (y :: ys)

theorem mapExcept_map_of_left_inv {α β : Type}
    (g : α → β) (f : β → Except DecodeError α)
    (h : ∀ x, f (g x) = .ok x) :
    ∀ xs : List α, mapExcept f (xs.map g) = .ok xs
  | []      => rfl
  | x :: xs => by
      simp [mapExcept, h x, mapExcept_map_of_left_inv g f h xs, bind, Except.bind,
        pure, Except.pure]

instance {α : Type} [inst : HasSchema α] : HasSchema (List α) where
  schema := .array inst.schema
  toWire xs := (xs.map inst.toWire).toArray
  ofWire arr := mapExcept inst.ofWire arr.toList

instance {α : Type} [inst : HasSchema α] [law : LawfulHasSchema α] :
    LawfulHasSchema (List α) where
  wf := law.wf
  ofWire_toWire xs := by
    change mapExcept inst.ofWire (xs.map inst.toWire).toArray.toList = .ok xs
    simp [mapExcept_map_of_left_inv inst.toWire inst.ofWire law.ofWire_toWire]

instance {α : Type} [inst : HasSchema α] : HasSchema (Array α) where
  schema := .array inst.schema
  toWire arr := (arr.toList.map inst.toWire).toArray
  ofWire arr := (mapExcept inst.ofWire arr.toList).map List.toArray

instance {α : Type} [inst : HasSchema α] [law : LawfulHasSchema α] :
    LawfulHasSchema (Array α) where
  wf := law.wf
  ofWire_toWire arr := by
    change (mapExcept inst.ofWire (arr.toList.map inst.toWire).toArray.toList).map List.toArray =
      .ok arr
    simp [mapExcept_map_of_left_inv inst.toWire inst.ofWire law.ofWire_toWire, Except.map]

instance {α β : Type} [ia : HasSchema α] [ib : HasSchema β] : HasSchema (α × β) where
  schema := .record (.cons "fst" none ia.schema (.cons "snd" none ib.schema .nil))
  toWire p := (ia.toWire p.1, ib.toWire p.2, ())
  ofWire w := do
    let a ← ia.ofWire w.1
    let b ← ib.ofWire w.2.1
    pure (a, b)

instance {α β : Type} [ia : HasSchema α] [ib : HasSchema β]
    [la : LawfulHasSchema α] [lb : LawfulHasSchema β] : LawfulHasSchema (α × β) where
  wf := by
    simp [HasSchema.schema, Schema.WF, Fields.WF, Fields.names, allDistinct, la.wf, lb.wf]
  ofWire_toWire p := by
    change (ia.ofWire (ia.toWire p.1) >>= fun a ↦
      ib.ofWire (ib.toWire p.2) >>= fun b ↦ pure (a, b)) = .ok p
    rw [la.ofWire_toWire, lb.ofWire_toWire]
    rfl

instance {α β : Type} [ia : HasSchema α] [ib : HasSchema β] : HasSchema (Sum α β) where
  schema := .tagged (.cons "inl" none ia.schema (.cons "inr" none ib.schema .nil))
  toWire
    | .inl a => .inl (ia.toWire a)
    | .inr b => .inr (.inl (ib.toWire b))
  ofWire
    | .inl wa      => (ia.ofWire wa).map .inl
    | .inr (.inl wb) => (ib.ofWire wb).map .inr
    | .inr (.inr e)  => nomatch e

instance {α β : Type} [ia : HasSchema α] [ib : HasSchema β]
    [la : LawfulHasSchema α] [lb : LawfulHasSchema β] : LawfulHasSchema (Sum α β) where
  wf := by
    simp [HasSchema.schema, Schema.WF, Variants.WF, Variants.tags, Variants.isEmpty,
      allDistinct, la.wf, lb.wf]
  ofWire_toWire
    | .inl a => by
        change (ia.ofWire (ia.toWire a)).map Sum.inl = .ok (Sum.inl a)
        rw [la.ofWire_toWire]; rfl
    | .inr b => by
        change (ib.ofWire (ib.toWire b)).map Sum.inr = .ok (Sum.inr b)
        rw [lb.ofWire_toWire]; rfl

instance {ε α : Type} [ie : HasSchema ε] [ia : HasSchema α] : HasSchema (Except ε α) where
  schema := .tagged (.cons "error" none ie.schema (.cons "ok" none ia.schema .nil))
  toWire
    | .error e => .inl (ie.toWire e)
    | .ok a    => .inr (.inl (ia.toWire a))
  ofWire
    | .inl we        => (ie.ofWire we).map .error
    | .inr (.inl wa) => (ia.ofWire wa).map .ok
    | .inr (.inr x)  => nomatch x

instance {ε α : Type} [ie : HasSchema ε] [ia : HasSchema α]
    [le : LawfulHasSchema ε] [la : LawfulHasSchema α] : LawfulHasSchema (Except ε α) where
  wf := by
    simp [HasSchema.schema, Schema.WF, Variants.WF, Variants.tags, Variants.isEmpty,
      allDistinct, le.wf, la.wf]
  ofWire_toWire
    | .error e => by
        change (ie.ofWire (ie.toWire e)).map Except.error = .ok (Except.error e)
        rw [le.ofWire_toWire]; rfl
    | .ok a => by
        change (ia.ofWire (ia.toWire a)).map Except.ok = .ok (Except.ok a)
        rw [la.ofWire_toWire]; rfl

/-- Generic `HasSchema` instance for decidable subtype refinements. -/
instance (priority := default + 1) {α : Type} [inst : HasSchema α]
    (p : α → Prop) [DecidablePred p] : HasSchema { x : α // p x } where
  schema := inst.schema
  toWire x := inst.toWire x.val
  ofWire w := do
    let v ← inst.ofWire w
    if h : p v then .ok ⟨v, h⟩
    else .error (.invalidValue "refinement predicate failed")

instance (priority := default + 1) {α : Type} [inst : HasSchema α] [law : LawfulHasSchema α]
    (p : α → Prop) [DecidablePred p] : LawfulHasSchema { x : α // p x } where
  wf := law.wf
  ofWire_toWire x := by
    change (inst.ofWire (inst.toWire x.val) >>= fun v ↦
      if h : p v then .ok ⟨v, h⟩ else .error (.invalidValue "refinement predicate failed")) =
      .ok x
    rw [law.ofWire_toWire]
    simp [bind, Except.bind, x.property]

end PolyFunServer.Schema
