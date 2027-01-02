module

public import PolyFunServer.Schema.JsonCodec
public import PolyFunServer.Schema.BinaryCodec

/-!
# Codec typeclasses, smart constructors, and built-in instances

This module defines the two-tier codec interface:

* `ScalarCodec α` / `LawfulScalarCodec α` for single URL path segments, query
  parameters, and headers over `Scalar`.
* `WireCodec α` / `LawfulWireCodec α` (and bundled `Wire α`) for structured
  JSON bodies, binary payloads, and signed token payloads over `Schema`.

Smart constructors `ofPrism`, `ofRetraction`, `ofSubtype`, and `ofBoundedNat`
(and their `Lawful*` counterparts) eliminate boilerplate for refined types,
fixed-width integers, and domain newtypes. List and array instances reuse
`Init`'s `List.mapM`, `Array.map`, and `Array.mapM`.
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

/-! ## Atomic URL/header codecs -/

/-- Bridges a domain type `α` to an atomic `Scalar` wire representation for URL
captures, query parameters, and headers. `ofScalar` is fallible so refined
types reject invalid wire values cleanly. -/
class ScalarCodec (α : Type) where
  /-- Underlying wire scalar descriptor. -/
  scalar : Scalar
  /-- Optional JSON Schema validation constraints propagated to OpenAPI and JSON Schema. -/
  constraints : ScalarConstraints := {}
  /-- Encode a domain value to the scalar wire representation. -/
  toScalar : α → scalar.Denote
  /-- Decode (and validate) a domain value from the scalar representation. -/
  ofScalar : scalar.Denote → Except DecodeError α

/-- Lawfulness obligation ensuring `ScalarCodec.ofScalar` is a left inverse of
`ScalarCodec.toScalar`. -/
class LawfulScalarCodec (α : Type) [inst : ScalarCodec α] : Prop where
  /-- Decoding an encoded value recovers the original value. -/
  ofScalar_toScalar : ∀ x : α, inst.ofScalar (inst.toScalar x) = .ok x

/-- Construct `ScalarCodec β` by pulling back `ScalarCodec α` along a partial inverse
(prism) `toBase : β → α` / `ofBase : α → Except DecodeError β`. -/
@[instance_reducible] def ScalarCodec.ofPrism {α β : Type} [inst : ScalarCodec α]
    (toBase : β → α) (ofBase : α → Except DecodeError β)
    (constraints : ScalarConstraints := inst.constraints) : ScalarCodec β where
  scalar := inst.scalar
  constraints := constraints
  toScalar x := inst.toScalar (toBase x)
  ofScalar w := inst.ofScalar w >>= ofBase

/-- Lawfulness of `ScalarCodec.ofPrism` whenever `ofBase` is a left inverse of `toBase`. -/
theorem LawfulScalarCodec.ofPrism {α β : Type} [inst : ScalarCodec α] [law : LawfulScalarCodec α]
    (toBase : β → α) (ofBase : α → Except DecodeError β)
    (hinv : ∀ x, ofBase (toBase x) = .ok x)
    (constraints : ScalarConstraints := inst.constraints) :
    letI := ScalarCodec.ofPrism toBase ofBase constraints
    LawfulScalarCodec β := by
  letI := ScalarCodec.ofPrism toBase ofBase constraints
  exact ⟨fun x ↦ by
    dsimp only [ScalarCodec.ofScalar, ScalarCodec.toScalar, ScalarCodec.ofPrism]
    rw [law.ofScalar_toScalar]
    exact hinv x⟩

/-- Construct `ScalarCodec β` by pulling back `ScalarCodec α` along a retraction
`(toBase : β → α, ofBase : α → β)`. -/
@[instance_reducible] def ScalarCodec.ofRetraction {α β : Type} [ScalarCodec α]
    (toBase : β → α) (ofBase : α → β) : ScalarCodec β :=
  ScalarCodec.ofPrism toBase (fun a ↦ .ok (ofBase a))

/-- Lawfulness of `ScalarCodec.ofRetraction` whenever `ofBase ∘ toBase = id`. -/
theorem LawfulScalarCodec.ofRetraction {α β : Type} [ScalarCodec α] [LawfulScalarCodec α]
    (toBase : β → α) (ofBase : α → β) (hinv : ∀ x, ofBase (toBase x) = x) :
    letI := ScalarCodec.ofRetraction toBase ofBase
    LawfulScalarCodec β :=
  LawfulScalarCodec.ofPrism toBase (fun a ↦ .ok (ofBase a)) (fun x ↦ by simp [hinv])

/-- Encode a domain value directly to canonical text via `ScalarCodec`. -/
def ScalarCodec.encodeText {α : Type} [inst : ScalarCodec α] (x : α) : String :=
  inst.scalar.encodeText (inst.toScalar x)

/-- Decode canonical text directly into a domain value via `ScalarCodec`. -/
def ScalarCodec.decodeText {α : Type} [inst : ScalarCodec α] (raw : String) :
    Except DecodeError α :=
  inst.scalar.decodeText raw >>= inst.ofScalar

/-! ## Structured body and token-state codecs -/

/-- Bridges a domain type `α` to the closed `Type 0` `Schema` universe for JSON
bodies, binary frames, and signed token states. -/
class WireCodec (α : Type) where
  /-- Underlying wire schema descriptor. -/
  schema : Schema
  /-- Convert a domain value into the schema's wire representation. -/
  toWire : α → schema.Denote
  /-- Convert (and validate) a wire representation into a domain value. -/
  ofWire : schema.Denote → Except DecodeError α

/-- Lawfulness obligation ensuring `schema.WF` and `ofWire` is a left inverse of `toWire`. -/
class LawfulWireCodec (α : Type) [inst : WireCodec α] : Prop where
  /-- The wire schema is well-formed. -/
  wf : inst.schema.WF
  /-- Decoding an encoded wire value recovers the original value. -/
  ofWire_toWire : ∀ x : α, inst.ofWire (inst.toWire x) = .ok x

/-- Bundled marker class combining `[WireCodec α]` and `LawfulWireCodec α`; also enables
`deriving Wire` to emit both `WireCodec` and `LawfulWireCodec`. -/
class Wire (α : Type) [WireCodec α] : Prop extends LawfulWireCodec α

instance {α : Type} [WireCodec α] [LawfulWireCodec α] : Wire α := {}

/-- Construct `WireCodec β` by pulling back `WireCodec α` along a partial inverse
(prism) `toBase : β → α` / `ofBase : α → Except DecodeError β`. -/
@[instance_reducible] def WireCodec.ofPrism {α β : Type} [inst : WireCodec α]
    (toBase : β → α) (ofBase : α → Except DecodeError β) : WireCodec β where
  schema := inst.schema
  toWire x := inst.toWire (toBase x)
  ofWire w := inst.ofWire w >>= ofBase

/-- Lawfulness of `WireCodec.ofPrism` whenever `ofBase` is a left inverse of `toBase`. -/
theorem LawfulWireCodec.ofPrism {α β : Type} [inst : WireCodec α] [law : LawfulWireCodec α]
    (toBase : β → α) (ofBase : α → Except DecodeError β)
    (hinv : ∀ x, ofBase (toBase x) = .ok x) :
    letI := WireCodec.ofPrism toBase ofBase
    LawfulWireCodec β := by
  letI := WireCodec.ofPrism toBase ofBase
  exact ⟨law.wf, fun x ↦ by
    dsimp only [WireCodec.ofWire, WireCodec.toWire, WireCodec.ofPrism]
    rw [law.ofWire_toWire]
    exact hinv x⟩

/-- Construct `WireCodec β` by pulling back `WireCodec α` along a retraction
`(toBase : β → α, ofBase : α → β)`. -/
@[instance_reducible] def WireCodec.ofRetraction {α β : Type} [WireCodec α]
    (toBase : β → α) (ofBase : α → β) : WireCodec β :=
  WireCodec.ofPrism toBase (fun a ↦ .ok (ofBase a))

/-- Lawfulness of `WireCodec.ofRetraction` whenever `ofBase ∘ toBase = id`. -/
theorem LawfulWireCodec.ofRetraction {α β : Type} [WireCodec α] [LawfulWireCodec α]
    (toBase : β → α) (ofBase : α → β) (hinv : ∀ x, ofBase (toBase x) = x) :
    letI := WireCodec.ofRetraction toBase ofBase
    LawfulWireCodec β :=
  LawfulWireCodec.ofPrism toBase (fun a ↦ .ok (ofBase a)) (fun x ↦ by simp [hinv])

/-- Encode a domain value directly to `Lean.Json` using `opts`.
Precondition: `(WireCodec.schema (α := α)).isWFFor opts = true`. -/
def WireCodec.encodeJsonWith {α : Type} [inst : WireCodec α]
    (opts : JsonOptions) (x : α) : Json :=
  inst.schema.encodeJsonWith opts (inst.toWire x)

/-- Decode `Lean.Json` directly into a domain value using `opts`. -/
def WireCodec.decodeJsonWith {α : Type} [inst : WireCodec α]
    (opts : JsonOptions) (j : Json) : Except DecodeError α :=
  inst.schema.decodeJsonWith opts j >>= inst.ofWire

/-- Encode a domain value directly to canonical `Lean.Json` via `WireCodec`. -/
abbrev WireCodec.encodeJson {α : Type} [WireCodec α] (x : α) : Json :=
  WireCodec.encodeJsonWith {} x

/-- Decode canonical `Lean.Json` directly into a domain value via `WireCodec`. -/
abbrev WireCodec.decodeJson {α : Type} [WireCodec α] (j : Json) : Except DecodeError α :=
  WireCodec.decodeJsonWith {} j

/-- Encode any `[WireCodec α]` value into canonical binary bytes. -/
def WireCodec.encodeBinary {α : Type} [inst : WireCodec α] (a : α) : ByteArray :=
  inst.schema.encodeBinary (inst.toWire a)

/-- Decode any `[WireCodec α]` value from canonical binary bytes, rejecting trailing bytes. -/
def WireCodec.decodeBinary {α : Type} [inst : WireCodec α] (bs : ByteArray) :
    Except DecodeError α :=
  (inst.schema.decodeBinary bs).bind inst.ofWire

/-- Decode any `[WireCodec α]` value from untrusted binary bytes, enforcing `limits`. -/
def WireCodec.decodeBinaryBounded {α : Type} [inst : WireCodec α] (bs : ByteArray)
    (limits : BinaryLimits := {}) : Except DecodeError α :=
  (inst.schema.decodeBinaryBounded bs limits).bind inst.ofWire

/-! ## Refined string subtypes -/

/-- Non-empty string validated on wire decode. -/
abbrev NonEmptyString : Type := { s : String // s.isEmpty = false }

/-- Length-bounded string (`lo ≤ s.length ≤ hi` in Unicode code points) validated on decode. -/
abbrev BoundedString (lo hi : Nat) : Type := { s : String // lo ≤ s.length ∧ s.length ≤ hi }

/-- String containing no NUL (`'\x00'`) character, validated on wire decode. -/
abbrev NoNulString : Type := { s : String // s.contains '\x00' = false }

/-- Validate `s` as a `NonEmptyString`. -/
def NonEmptyString.ofString? (s : String) : Option NonEmptyString :=
  if h : s.isEmpty = false then some ⟨s, h⟩ else none

/-- Validate `s` as a `BoundedString lo hi`. -/
def BoundedString.ofString? {lo hi : Nat} (s : String) : Option (BoundedString lo hi) :=
  if h : lo ≤ s.length ∧ s.length ≤ hi then some ⟨s, h⟩ else none

/-- Validate `s` as a `NoNulString`. -/
def NoNulString.ofString? (s : String) : Option NoNulString :=
  if h : s.contains '\x00' = false then some ⟨s, h⟩ else none

/-! ## Primitive and refined `ScalarCodec` instances -/

instance : ScalarCodec Unit := ⟨.unit, {}, id, .ok⟩
instance : ScalarCodec Bool := ⟨.bool, {}, id, .ok⟩
instance : ScalarCodec Nat := ⟨.nat, {}, id, .ok⟩
instance : ScalarCodec Int := ⟨.int, {}, id, .ok⟩
instance : ScalarCodec String := ⟨.string, {}, id, .ok⟩
instance : ScalarCodec ByteArray := ⟨.bytes, {}, id, .ok⟩

instance : LawfulScalarCodec Unit := ⟨fun _ ↦ rfl⟩
instance : LawfulScalarCodec Bool := ⟨fun _ ↦ rfl⟩
instance : LawfulScalarCodec Nat := ⟨fun _ ↦ rfl⟩
instance : LawfulScalarCodec Int := ⟨fun _ ↦ rfl⟩
instance : LawfulScalarCodec String := ⟨fun _ ↦ rfl⟩
instance : LawfulScalarCodec ByteArray := ⟨fun _ ↦ rfl⟩

/-- `ScalarCodec` instance for `Fin k` rejecting out-of-range natural numbers and exporting
`minimum: 0`, `maximum: k - 1` when `k > 0`. -/
instance (k : Nat) : ScalarCodec (Fin k) :=
  ScalarCodec.ofPrism Fin.val
    (fun n ↦
      if h : n < k then .ok ⟨n, h⟩
      else .error (.invalidValue s!"expected < {k}, got {n}"))
    (if k > 0 then { minimum? := some 0, maximum? := some (Int.ofNat (k - 1)) } else {})

instance (k : Nat) : LawfulScalarCodec (Fin k) :=
  LawfulScalarCodec.ofPrism Fin.val _ (fun i ↦ by simp [i.isLt]) _

/-- Build a subtype `ScalarCodec` carrying explicit `ScalarConstraints`. -/
@[instance_reducible] def ScalarCodec.ofSubtype {α : Type} [inst : ScalarCodec α]
    (p : α → Prop) [DecidablePred p] (c : ScalarConstraints := inst.constraints) :
    ScalarCodec { x : α // p x } :=
  ScalarCodec.ofPrism Subtype.val
    (fun v ↦ if h : p v then .ok ⟨v, h⟩ else .error (.invalidValue "refinement predicate failed"))
    c

/-- Lawfulness helper matching `ScalarCodec.ofSubtype`. -/
theorem LawfulScalarCodec.ofSubtype {α : Type} [inst : ScalarCodec α] [LawfulScalarCodec α]
    (p : α → Prop) [DecidablePred p] (c : ScalarConstraints := inst.constraints) :
    @LawfulScalarCodec { x : α // p x } (ScalarCodec.ofSubtype p c) :=
  LawfulScalarCodec.ofPrism Subtype.val _ (fun x ↦ by simp [x.property]) c

/-- Generic `ScalarCodec` instance for decidable subtype refinements. -/
instance {α : Type} [ScalarCodec α] (p : α → Prop) [DecidablePred p] :
    ScalarCodec { x : α // p x } :=
  ScalarCodec.ofSubtype p

instance {α : Type} [ScalarCodec α] [LawfulScalarCodec α]
    (p : α → Prop) [DecidablePred p] : LawfulScalarCodec { x : α // p x } :=
  LawfulScalarCodec.ofSubtype p

instance (priority := default + 1) instScalarCodecNonEmptyString : ScalarCodec NonEmptyString :=
  ScalarCodec.ofSubtype (fun s : String ↦ s.isEmpty = false) { minLength? := some 1 }

instance (priority := default + 1) instLawfulScalarCodecNonEmptyString :
    LawfulScalarCodec NonEmptyString :=
  LawfulScalarCodec.ofSubtype (fun s : String ↦ s.isEmpty = false) { minLength? := some 1 }

instance (priority := default + 1) instScalarCodecBoundedString (lo hi : Nat) :
    ScalarCodec (BoundedString lo hi) :=
  ScalarCodec.ofSubtype (fun s : String ↦ lo ≤ s.length ∧ s.length ≤ hi)
    { minLength? := some lo, maxLength? := some hi }

instance (priority := default + 1) instLawfulScalarCodecBoundedString (lo hi : Nat) :
    LawfulScalarCodec (BoundedString lo hi) :=
  LawfulScalarCodec.ofSubtype (fun s : String ↦ lo ≤ s.length ∧ s.length ≤ hi)
    { minLength? := some lo, maxLength? := some hi }

instance (priority := default + 1) instScalarCodecNoNulString : ScalarCodec NoNulString :=
  ScalarCodec.ofSubtype (fun s : String ↦ s.contains '\x00' = false)
    { pattern? := some "^[^\\u0000]*$" }

instance (priority := default + 1) instLawfulScalarCodecNoNulString :
    LawfulScalarCodec NoNulString :=
  LawfulScalarCodec.ofSubtype (fun s : String ↦ s.contains '\x00' = false)
    { pattern? := some "^[^\\u0000]*$" }

/-- Helper constructing a bounded-unsigned-integer `ScalarCodec` instance from `toNat`/`ofNat`. -/
@[instance_reducible] def ScalarCodec.ofBoundedNat {β : Type} (label : String) (bound : Nat)
    (toNat : β → Nat) (ofNat : Nat → β)
    (constraints : ScalarConstraints :=
      if bound > 0 then { minimum? := some 0, maximum? := some (Int.ofNat (bound - 1)) }
      else {}) : ScalarCodec β :=
  ScalarCodec.ofPrism toNat
    (fun n ↦
      if n < bound then .ok (ofNat n)
      else .error (.invalidValue s!"expected {label}, got {n}"))
    constraints

/-- Lawfulness helper matching `ScalarCodec.ofBoundedNat`. -/
theorem LawfulScalarCodec.ofBoundedNat {β : Type} (label : String) (bound : Nat)
    (toNat : β → Nat) (ofNat : Nat → β)
    (hlt : ∀ x, toNat x < bound) (hinv : ∀ x, ofNat (toNat x) = x)
    (constraints : ScalarConstraints :=
      if bound > 0 then { minimum? := some 0, maximum? := some (Int.ofNat (bound - 1)) }
      else {}) :
    @LawfulScalarCodec β (ScalarCodec.ofBoundedNat label bound toNat ofNat constraints) :=
  LawfulScalarCodec.ofPrism toNat _ (fun x ↦ by simp [hlt x, hinv x]) constraints

instance : ScalarCodec UInt8 := ScalarCodec.ofBoundedNat "UInt8" UInt8.size UInt8.toNat UInt8.ofNat
instance : LawfulScalarCodec UInt8 :=
  LawfulScalarCodec.ofBoundedNat "UInt8" UInt8.size UInt8.toNat UInt8.ofNat
    UInt8.toNat_lt_size (fun _ ↦ UInt8.ofNat_toNat)

instance : ScalarCodec UInt16 :=
  ScalarCodec.ofBoundedNat "UInt16" UInt16.size UInt16.toNat UInt16.ofNat
instance : LawfulScalarCodec UInt16 :=
  LawfulScalarCodec.ofBoundedNat "UInt16" UInt16.size UInt16.toNat UInt16.ofNat
    UInt16.toNat_lt_size (fun _ ↦ UInt16.ofNat_toNat)

instance : ScalarCodec UInt32 :=
  ScalarCodec.ofBoundedNat "UInt32" UInt32.size UInt32.toNat UInt32.ofNat
instance : LawfulScalarCodec UInt32 :=
  LawfulScalarCodec.ofBoundedNat "UInt32" UInt32.size UInt32.toNat UInt32.ofNat
    UInt32.toNat_lt_size (fun _ ↦ UInt32.ofNat_toNat)

instance : ScalarCodec UInt64 :=
  ScalarCodec.ofBoundedNat "UInt64" UInt64.size UInt64.toNat UInt64.ofNat
instance : LawfulScalarCodec UInt64 :=
  LawfulScalarCodec.ofBoundedNat "UInt64" UInt64.size UInt64.toNat UInt64.ofNat
    UInt64.toNat_lt_size (fun _ ↦ UInt64.ofNat_toNat)

instance : ScalarCodec USize :=
  ScalarCodec.ofBoundedNat "USize" USize.size USize.toNat USize.ofNat {}
instance : LawfulScalarCodec USize :=
  LawfulScalarCodec.ofBoundedNat "USize" USize.size USize.toNat USize.ofNat
    USize.toNat_lt_size (fun _ ↦ USize.ofNat_toNat) {}

/-! ## `WireCodec` instances -/

/-- Lift any `ScalarCodec` into `WireCodec`, carrying `inst.constraints` on `Schema.scalar`. -/
@[instance_reducible] def WireCodec.ofScalarCodec {α : Type} (inst : ScalarCodec α) :
    WireCodec α where
  schema := .scalar inst.scalar inst.constraints
  toWire := inst.toScalar
  ofWire := inst.ofScalar

/-- Default low-priority `WireCodec` instance lifted from any `ScalarCodec`. -/
instance (priority := low) instWireCodecOfScalarCodec {α : Type} [inst : ScalarCodec α] :
    WireCodec α :=
  WireCodec.ofScalarCodec inst

instance (priority := low) instLawfulWireCodecOfLawfulScalarCodec
    {α : Type} [ScalarCodec α] [law : LawfulScalarCodec α] : LawfulWireCodec α where
  wf := rfl
  ofWire_toWire := law.ofScalar_toScalar

instance : WireCodec PEmpty where
  schema := .tagged .nil
  toWire e := nomatch e
  ofWire e := nomatch e

instance : LawfulWireCodec PEmpty where
  wf := by decide
  ofWire_toWire e := nomatch e

instance : WireCodec Empty :=
  WireCodec.ofPrism (fun e : Empty ↦ nomatch e) (fun e : PEmpty ↦ nomatch e)

instance : LawfulWireCodec Empty :=
  LawfulWireCodec.ofPrism _ _ fun e ↦ nomatch e

instance {α : Type} [inst : WireCodec α] : WireCodec (Option α) where
  schema := .option inst.schema
  toWire
    | none   => none
    | some x => some (inst.toWire x)
  ofWire
    | none   => .ok none
    | some w => (inst.ofWire w).map some

instance {α : Type} [inst : WireCodec α] [law : LawfulWireCodec α] :
    LawfulWireCodec (Option α) where
  wf := law.wf
  ofWire_toWire
    | none   => rfl
    | some x => by simp [WireCodec.ofWire, WireCodec.toWire, law.ofWire_toWire, Except.map]

namespace SchemaInternal

/-- Helper proving membership-scoped `List.mapM` over `Except` recovers inputs. -/
theorem except_list_mapM_map_ok {α β ε : Type}
    (enc : α → β) (dec : β → Except ε α) {xs : List α}
    (h : ∀ x ∈ xs, dec (enc x) = .ok x) :
    (xs.map enc).mapM dec = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
      simp [List.mapM_cons, hx, hxs, bind, Except.bind, pure, Except.pure]

/-- Helper proving membership-scoped `Array.mapM` over `Except` recovers inputs. -/
theorem except_array_mapM_map_ok {α β ε : Type}
    (enc : α → β) (dec : β → Except ε α) {xs : Array α}
    (h : ∀ x ∈ xs, dec (enc x) = .ok x) :
    (xs.map enc).mapM dec = .ok xs := by
  rw [Array.mapM_eq_mapM_toList, Array.toList_map,
    except_list_mapM_map_ok enc dec (fun x hx ↦ h x (by simpa using hx))]
  rfl

end SchemaInternal

instance {α : Type} [inst : WireCodec α] : WireCodec (List α) where
  schema := .array inst.schema
  toWire xs := (xs.map inst.toWire).toArray
  ofWire arr := arr.toList.mapM inst.ofWire

instance {α : Type} [inst : WireCodec α] [law : LawfulWireCodec α] :
    LawfulWireCodec (List α) where
  wf := law.wf
  ofWire_toWire _ :=
    SchemaInternal.except_list_mapM_map_ok inst.toWire inst.ofWire fun x _ ↦ law.ofWire_toWire x

instance {α : Type} [inst : WireCodec α] : WireCodec (Array α) where
  schema := .array inst.schema
  toWire arr := arr.map inst.toWire
  ofWire arr := arr.mapM inst.ofWire

instance {α : Type} [inst : WireCodec α] [law : LawfulWireCodec α] :
    LawfulWireCodec (Array α) where
  wf := law.wf
  ofWire_toWire _ :=
    SchemaInternal.except_array_mapM_map_ok inst.toWire inst.ofWire fun x _ ↦ law.ofWire_toWire x

instance {α β : Type} [ia : WireCodec α] [ib : WireCodec β] : WireCodec (α × β) where
  schema := .record (.cons "fst" none ia.schema (.cons "snd" none ib.schema .nil))
  toWire p := (ia.toWire p.1, ib.toWire p.2, ())
  ofWire w := do
    let a ← ia.ofWire w.1
    let b ← ib.ofWire w.2.1
    pure (a, b)

instance {α β : Type} [ia : WireCodec α] [ib : WireCodec β]
    [la : LawfulWireCodec α] [lb : LawfulWireCodec β] : LawfulWireCodec (α × β) where
  wf := by
    simp [WireCodec.schema, Schema.WF, Schema.isWF, Schema.isWFFor, Entries.isWFFor, Entries.names,
      la.wf, lb.wf]
  ofWire_toWire p := by
    simp [WireCodec.ofWire, WireCodec.toWire, la.ofWire_toWire, lb.ofWire_toWire,
      bind, Except.bind, pure, Except.pure]

instance {α β : Type} [ia : WireCodec α] [ib : WireCodec β] : WireCodec (Sum α β) where
  schema := .tagged (.cons "inl" none ia.schema (.cons "inr" none ib.schema .nil))
  toWire
    | .inl a => .inl (ia.toWire a)
    | .inr b => .inr (.inl (ib.toWire b))
  ofWire
    | .inl wa        => (ia.ofWire wa).map .inl
    | .inr (.inl wb) => (ib.ofWire wb).map .inr
    | .inr (.inr e)  => nomatch e

instance {α β : Type} [ia : WireCodec α] [ib : WireCodec β]
    [la : LawfulWireCodec α] [lb : LawfulWireCodec β] : LawfulWireCodec (Sum α β) where
  wf := by
    simp [WireCodec.schema, Schema.WF, Schema.isWF, Schema.isWFFor, Entries.isWFFor, Entries.names,
      la.wf, lb.wf]
  ofWire_toWire
    | .inl a => by simp [WireCodec.ofWire, WireCodec.toWire, la.ofWire_toWire, Except.map]
    | .inr b => by simp [WireCodec.ofWire, WireCodec.toWire, lb.ofWire_toWire, Except.map]

namespace ExceptWire

/-- Opt-in `WireCodec` instance for `Except ε α`. Scoped so that `Except E α` HTTP endpoints
cannot silently fall back to `200 OK` JSON when error-status mapping is missing; do not
`open scoped PolyFunServer.Schema.ExceptWire` in modules declaring HTTP endpoints. -/
scoped instance instWireCodecExcept {ε α : Type} [ie : WireCodec ε] [ia : WireCodec α] :
    WireCodec (Except ε α) where
  schema := .tagged (.cons "error" none ie.schema (.cons "ok" none ia.schema .nil))
  toWire
    | .error e => .inl (ie.toWire e)
    | .ok a    => .inr (.inl (ia.toWire a))
  ofWire
    | .inl we        => (ie.ofWire we).map .error
    | .inr (.inl wa) => (ia.ofWire wa).map .ok
    | .inr (.inr x)  => nomatch x

scoped instance instLawfulWireCodecExcept {ε α : Type} [ie : WireCodec ε] [ia : WireCodec α]
    [le : LawfulWireCodec ε] [la : LawfulWireCodec α] : LawfulWireCodec (Except ε α) where
  wf := by
    simp [WireCodec.schema, Schema.WF, Schema.isWF, Schema.isWFFor, Entries.isWFFor, Entries.names,
      le.wf, la.wf]
  ofWire_toWire
    | .error e => by simp [WireCodec.ofWire, WireCodec.toWire, le.ofWire_toWire, Except.map]
    | .ok a => by simp [WireCodec.ofWire, WireCodec.toWire, la.ofWire_toWire, Except.map]

end ExceptWire

/-- Generic `WireCodec` instance for decidable subtype refinements. -/
instance (priority := default + 1) {α : Type} [WireCodec α]
    (p : α → Prop) [DecidablePred p] : WireCodec { x : α // p x } :=
  WireCodec.ofPrism Subtype.val fun v ↦
    if h : p v then .ok ⟨v, h⟩
    else .error (.invalidValue "refinement predicate failed")

instance (priority := default + 1) {α : Type} [WireCodec α] [LawfulWireCodec α]
    (p : α → Prop) [DecidablePred p] : LawfulWireCodec { x : α // p x } :=
  LawfulWireCodec.ofPrism Subtype.val _ fun x ↦ by simp [x.property]

instance (priority := default + 2) instWireCodecNonEmptyString : WireCodec NonEmptyString :=
  WireCodec.ofScalarCodec instScalarCodecNonEmptyString

instance (priority := default + 2) instLawfulWireCodecNonEmptyString :
    LawfulWireCodec NonEmptyString :=
  ⟨rfl, instLawfulScalarCodecNonEmptyString.ofScalar_toScalar⟩

instance (priority := default + 2) instWireCodecBoundedString (lo hi : Nat) :
    WireCodec (BoundedString lo hi) :=
  WireCodec.ofScalarCodec (instScalarCodecBoundedString lo hi)

instance (priority := default + 2) instLawfulWireCodecBoundedString (lo hi : Nat) :
    LawfulWireCodec (BoundedString lo hi) :=
  ⟨rfl, (instLawfulScalarCodecBoundedString lo hi).ofScalar_toScalar⟩

instance (priority := default + 2) instWireCodecNoNulString : WireCodec NoNulString :=
  WireCodec.ofScalarCodec instScalarCodecNoNulString

instance (priority := default + 2) instLawfulWireCodecNoNulString :
    LawfulWireCodec NoNulString :=
  ⟨rfl, instLawfulScalarCodecNoNulString.ofScalar_toScalar⟩

/-- `WireCodec` instance for canonical key-sorted string maps (`StringMap α`). -/
instance {α : Type} [inst : WireCodec α] : WireCodec (StringMap α) where
  schema := .dict inst.schema
  toWire mp := mp.map inst.toWire
  ofWire mp := mp.mapM inst.ofWire

instance {α : Type} [inst : WireCodec α] [law : LawfulWireCodec α] :
    LawfulWireCodec (StringMap α) where
  wf := law.wf
  ofWire_toWire mp := StringMap.mapM_map_ok inst.toWire inst.ofWire mp law.ofWire_toWire

/-- `WireCodec` instance for the canonical recursive wire AST `WireVal`. -/
instance : WireCodec WireVal where
  schema := .dynamic .any
  toWire := id
  ofWire := .ok

instance : LawfulWireCodec WireVal where
  wf := rfl
  ofWire_toWire _ := rfl

/-- Construct `WireCodec α` for a recursive ADT backed by a `RecursiveSchema` descriptor and
a prism into `WireVal`. -/
@[instance_reducible] def WireCodec.ofDynamicPrism {α : Type} (recSchema : RecursiveSchema)
    (toVal : α → WireVal) (ofVal : WireVal → Except DecodeError α) : WireCodec α where
  schema := .dynamic recSchema
  toWire := toVal
  ofWire := ofVal

/-- Lawfulness of `WireCodec.ofDynamicPrism` whenever `recSchema.isWF = true` and `ofVal` is a
left inverse of `toVal`. -/
theorem LawfulWireCodec.ofDynamicPrism {α : Type} (recSchema : RecursiveSchema)
    (hwf : recSchema.isWF = true)
    (toVal : α → WireVal) (ofVal : WireVal → Except DecodeError α)
    (hinv : ∀ x, ofVal (toVal x) = .ok x) :
    letI := WireCodec.ofDynamicPrism recSchema toVal ofVal
    LawfulWireCodec α := by
  letI := WireCodec.ofDynamicPrism recSchema toVal ofVal
  exact ⟨hwf, hinv⟩

end PolyFunServer.Schema
