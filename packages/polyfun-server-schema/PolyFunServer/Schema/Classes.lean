module

public import PolyFunServer.Schema.JsonCodec

/-!
# Codec typeclasses, smart constructors, and built-in instances

This module defines the two-tier codec interface:

* `HasAtom α` / `LawfulHasAtom α` for single URL path segments, query
  parameters, and headers over `Scalar`.
* `HasSchema α` / `LawfulHasSchema α` for structured JSON bodies and signed
  token payloads over `Schema`.

Smart constructors `ofPrism` and `ofRetraction` (and their `Lawful*`
counterparts) eliminate boilerplate for refined types, fixed-width integers, and
domain newtypes. List and array instances reuse `Init`'s `List.mapM`,
`Array.map`, and `Array.mapM`.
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

/-- Construct `HasAtom β` by pulling back `HasAtom α` along a partial inverse
(prism) `toBase : β → α` / `ofBase : α → Except DecodeError β`. -/
@[instance_reducible] def HasAtom.ofPrism {α β : Type} [inst : HasAtom α]
    (toBase : β → α) (ofBase : α → Except DecodeError β) : HasAtom β where
  scalar := inst.scalar
  toScalar x := inst.toScalar (toBase x)
  ofScalar w := inst.ofScalar w >>= ofBase

/-- Lawfulness of `HasAtom.ofPrism` whenever `ofBase` is a left inverse of `toBase`. -/
theorem LawfulHasAtom.ofPrism {α β : Type} [inst : HasAtom α] [law : LawfulHasAtom α]
    (toBase : β → α) (ofBase : α → Except DecodeError β)
    (hinv : ∀ x, ofBase (toBase x) = .ok x) :
    letI := HasAtom.ofPrism toBase ofBase
    LawfulHasAtom β := by
  letI := HasAtom.ofPrism toBase ofBase
  exact ⟨fun x ↦ by
    dsimp only [HasAtom.ofScalar, HasAtom.toScalar, HasAtom.ofPrism]
    rw [law.ofScalar_toScalar]
    exact hinv x⟩

/-- Construct `HasAtom β` by pulling back `HasAtom α` along a retraction
`(toBase : β → α, ofBase : α → β)`. -/
@[instance_reducible] def HasAtom.ofRetraction {α β : Type} [HasAtom α]
    (toBase : β → α) (ofBase : α → β) : HasAtom β :=
  HasAtom.ofPrism toBase (fun a ↦ .ok (ofBase a))

/-- Lawfulness of `HasAtom.ofRetraction` whenever `ofBase ∘ toBase = id`. -/
theorem LawfulHasAtom.ofRetraction {α β : Type} [HasAtom α] [LawfulHasAtom α]
    (toBase : β → α) (ofBase : α → β) (hinv : ∀ x, ofBase (toBase x) = x) :
    letI := HasAtom.ofRetraction toBase ofBase
    LawfulHasAtom β :=
  LawfulHasAtom.ofPrism toBase (fun a ↦ .ok (ofBase a)) (fun x ↦ by simp [hinv])

/-- Encode a domain value directly to canonical text via `HasAtom`. -/
def HasAtom.encodeText {α : Type} [inst : HasAtom α] (x : α) : String :=
  inst.scalar.encodeText (inst.toScalar x)

/-- Decode canonical text directly into a domain value via `HasAtom`. -/
def HasAtom.decodeText {α : Type} [inst : HasAtom α] (raw : String) : Except DecodeError α :=
  inst.scalar.decodeText raw >>= inst.ofScalar

/-! ## Structured body and token-state codecs -/

/-- Bridges a domain type `α` to the closed `Type 0` `Schema` universe for JSON
bodies and signed token states. -/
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

/-- Construct `HasSchema β` by pulling back `HasSchema α` along a partial inverse
(prism) `toBase : β → α` / `ofBase : α → Except DecodeError β`. -/
@[instance_reducible] def HasSchema.ofPrism {α β : Type} [inst : HasSchema α]
    (toBase : β → α) (ofBase : α → Except DecodeError β) : HasSchema β where
  schema := inst.schema
  toWire x := inst.toWire (toBase x)
  ofWire w := inst.ofWire w >>= ofBase

/-- Lawfulness of `HasSchema.ofPrism` whenever `ofBase` is a left inverse of `toBase`. -/
theorem LawfulHasSchema.ofPrism {α β : Type} [inst : HasSchema α] [law : LawfulHasSchema α]
    (toBase : β → α) (ofBase : α → Except DecodeError β)
    (hinv : ∀ x, ofBase (toBase x) = .ok x) :
    letI := HasSchema.ofPrism toBase ofBase
    LawfulHasSchema β := by
  letI := HasSchema.ofPrism toBase ofBase
  exact ⟨law.wf, fun x ↦ by
    dsimp only [HasSchema.ofWire, HasSchema.toWire, HasSchema.ofPrism]
    rw [law.ofWire_toWire]
    exact hinv x⟩

/-- Construct `HasSchema β` by pulling back `HasSchema α` along a retraction
`(toBase : β → α, ofBase : α → β)`. -/
@[instance_reducible] def HasSchema.ofRetraction {α β : Type} [HasSchema α]
    (toBase : β → α) (ofBase : α → β) : HasSchema β :=
  HasSchema.ofPrism toBase (fun a ↦ .ok (ofBase a))

/-- Lawfulness of `HasSchema.ofRetraction` whenever `ofBase ∘ toBase = id`. -/
theorem LawfulHasSchema.ofRetraction {α β : Type} [HasSchema α] [LawfulHasSchema α]
    (toBase : β → α) (ofBase : α → β) (hinv : ∀ x, ofBase (toBase x) = x) :
    letI := HasSchema.ofRetraction toBase ofBase
    LawfulHasSchema β :=
  LawfulHasSchema.ofPrism toBase (fun a ↦ .ok (ofBase a)) (fun x ↦ by simp [hinv])

/-- Encode a domain value directly to `Lean.Json` using `opts`.
Precondition: `(HasSchema.schema (α := α)).WFFor opts = true`. -/
def HasSchema.encodeJsonWith {α : Type} [inst : HasSchema α]
    (opts : JsonEncodingOptions) (x : α) : Json :=
  inst.schema.encodeJsonWith opts (inst.toWire x)

/-- Decode `Lean.Json` directly into a domain value using `opts`. -/
def HasSchema.decodeJsonWith {α : Type} [inst : HasSchema α]
    (opts : JsonEncodingOptions) (j : Json) : Except DecodeError α :=
  inst.schema.decodeJsonWith opts j >>= inst.ofWire

/-- Encode a domain value directly to canonical `Lean.Json` via `HasSchema`. -/
abbrev HasSchema.encodeJson {α : Type} [HasSchema α] (x : α) : Json :=
  HasSchema.encodeJsonWith {} x

/-- Decode canonical `Lean.Json` directly into a domain value via `HasSchema`. -/
abbrev HasSchema.decodeJson {α : Type} [HasSchema α] (j : Json) : Except DecodeError α :=
  HasSchema.decodeJsonWith {} j

/-- Marker class enabling `deriving Wire` to emit both `HasSchema` and `LawfulHasSchema`. -/
class Wire (α : Type) : Prop

/-- Non-empty UTF-8 string validated on wire decode. -/
abbrev NonEmptyString : Type := { s : String // s.isEmpty = false }

/-- Length-bounded UTF-8 string (`min ≤ s.length ≤ max`) validated on wire decode. -/
abbrev BoundedString (min max : Nat) : Type := { s : String // min ≤ s.length ∧ s.length ≤ max }

/-- UTF-8 string containing no NUL (`'\x00'`) character, validated on wire decode. -/
abbrev NoNulString : Type := { s : String // s.contains '\x00' = false }

/-! ## Primitive and refined `HasAtom` instances -/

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
instance (k : Nat) : HasAtom (Fin k) :=
  HasAtom.ofPrism Fin.val fun n ↦
    if h : n < k then .ok ⟨n, h⟩
    else .error (.invalidValue s!"expected < {k}, got {n}")

instance (k : Nat) : LawfulHasAtom (Fin k) :=
  LawfulHasAtom.ofPrism Fin.val _ fun i ↦ by simp [i.isLt]

/-- Generic `HasAtom` instance for decidable subtype refinements. -/
instance {α : Type} [HasAtom α] (p : α → Prop) [DecidablePred p] :
    HasAtom { x : α // p x } :=
  HasAtom.ofPrism Subtype.val fun v ↦
    if h : p v then .ok ⟨v, h⟩
    else .error (.invalidValue "refinement predicate failed")

instance {α : Type} [HasAtom α] [LawfulHasAtom α]
    (p : α → Prop) [DecidablePred p] : LawfulHasAtom { x : α // p x } :=
  LawfulHasAtom.ofPrism Subtype.val _ fun x ↦ by simp [x.property]

/-- Helper constructing a bounded-unsigned-integer `HasAtom` instance from `toNat`/`ofNat`. -/
@[instance_reducible] def hasAtomBoundedNat {β : Type} (label : String) (bound : Nat)
    (toNat : β → Nat) (ofNat : Nat → β) : HasAtom β :=
  HasAtom.ofPrism toNat fun n ↦
    if n < bound then .ok (ofNat n)
    else .error (.invalidValue s!"expected {label}, got {n}")

/-- Lawfulness helper matching `hasAtomBoundedNat`. -/
theorem lawfulHasAtomBoundedNat {β : Type} (label : String) (bound : Nat)
    (toNat : β → Nat) (ofNat : Nat → β)
    (hlt : ∀ x, toNat x < bound) (hinv : ∀ x, ofNat (toNat x) = x) :
    @LawfulHasAtom β (hasAtomBoundedNat label bound toNat ofNat) :=
  LawfulHasAtom.ofPrism toNat _ fun x ↦ by simp [hlt x, hinv x]

instance : HasAtom UInt8 := hasAtomBoundedNat "UInt8" UInt8.size UInt8.toNat UInt8.ofNat
instance : LawfulHasAtom UInt8 :=
  lawfulHasAtomBoundedNat "UInt8" UInt8.size UInt8.toNat UInt8.ofNat
    UInt8.toNat_lt_size (fun _ ↦ UInt8.ofNat_toNat)

instance : HasAtom UInt16 := hasAtomBoundedNat "UInt16" UInt16.size UInt16.toNat UInt16.ofNat
instance : LawfulHasAtom UInt16 :=
  lawfulHasAtomBoundedNat "UInt16" UInt16.size UInt16.toNat UInt16.ofNat
    UInt16.toNat_lt_size (fun _ ↦ UInt16.ofNat_toNat)

instance : HasAtom UInt32 := hasAtomBoundedNat "UInt32" UInt32.size UInt32.toNat UInt32.ofNat
instance : LawfulHasAtom UInt32 :=
  lawfulHasAtomBoundedNat "UInt32" UInt32.size UInt32.toNat UInt32.ofNat
    UInt32.toNat_lt_size (fun _ ↦ UInt32.ofNat_toNat)

instance : HasAtom UInt64 := hasAtomBoundedNat "UInt64" UInt64.size UInt64.toNat UInt64.ofNat
instance : LawfulHasAtom UInt64 :=
  lawfulHasAtomBoundedNat "UInt64" UInt64.size UInt64.toNat UInt64.ofNat
    UInt64.toNat_lt_size (fun _ ↦ UInt64.ofNat_toNat)

instance : HasAtom USize := hasAtomBoundedNat "USize" USize.size USize.toNat USize.ofNat
instance : LawfulHasAtom USize :=
  lawfulHasAtomBoundedNat "USize" USize.size USize.toNat USize.ofNat
    USize.toNat_lt_size (fun _ ↦ USize.ofNat_toNat)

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

instance : HasSchema PEmpty where
  schema := .tagged .nil
  toWire e := nomatch e
  ofWire e := nomatch e

instance : LawfulHasSchema PEmpty where
  wf := by decide
  ofWire_toWire e := nomatch e

instance : HasSchema Empty :=
  HasSchema.ofPrism (fun e : Empty ↦ nomatch e) (fun e : PEmpty ↦ nomatch e)

instance : LawfulHasSchema Empty :=
  LawfulHasSchema.ofPrism _ _ fun e ↦ nomatch e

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
    | some x => by simp [HasSchema.ofWire, HasSchema.toWire, law.ofWire_toWire, Except.map]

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

instance {α : Type} [inst : HasSchema α] : HasSchema (List α) where
  schema := .array inst.schema
  toWire xs := (xs.map inst.toWire).toArray
  ofWire arr := arr.toList.mapM inst.ofWire

instance {α : Type} [inst : HasSchema α] [law : LawfulHasSchema α] :
    LawfulHasSchema (List α) where
  wf := law.wf
  ofWire_toWire _ :=
    except_list_mapM_map_ok inst.toWire inst.ofWire fun x _ ↦ law.ofWire_toWire x

instance {α : Type} [inst : HasSchema α] : HasSchema (Array α) where
  schema := .array inst.schema
  toWire arr := arr.map inst.toWire
  ofWire arr := arr.mapM inst.ofWire

instance {α : Type} [inst : HasSchema α] [law : LawfulHasSchema α] :
    LawfulHasSchema (Array α) where
  wf := law.wf
  ofWire_toWire _ :=
    except_array_mapM_map_ok inst.toWire inst.ofWire fun x _ ↦ law.ofWire_toWire x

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
    simp [HasSchema.schema, Schema.WF, Schema.WFFor, Entries.WFFor, Entries.names, la.wf, lb.wf]
  ofWire_toWire p := by
    simp [HasSchema.ofWire, HasSchema.toWire, la.ofWire_toWire, lb.ofWire_toWire,
      bind, Except.bind, pure, Except.pure]

instance {α β : Type} [ia : HasSchema α] [ib : HasSchema β] : HasSchema (Sum α β) where
  schema := .tagged (.cons "inl" none ia.schema (.cons "inr" none ib.schema .nil))
  toWire
    | .inl a => .inl (ia.toWire a)
    | .inr b => .inr (.inl (ib.toWire b))
  ofWire
    | .inl wa        => (ia.ofWire wa).map .inl
    | .inr (.inl wb) => (ib.ofWire wb).map .inr
    | .inr (.inr e)  => nomatch e

instance {α β : Type} [ia : HasSchema α] [ib : HasSchema β]
    [la : LawfulHasSchema α] [lb : LawfulHasSchema β] : LawfulHasSchema (Sum α β) where
  wf := by
    simp [HasSchema.schema, Schema.WF, Schema.WFFor, Entries.WFFor, Entries.names, la.wf, lb.wf]
  ofWire_toWire
    | .inl a => by simp [HasSchema.ofWire, HasSchema.toWire, la.ofWire_toWire, Except.map]
    | .inr b => by simp [HasSchema.ofWire, HasSchema.toWire, lb.ofWire_toWire, Except.map]

namespace ExceptSchema

/-- Opt-in `HasSchema` instance for `Except ε α`. Scoped so that `Except E α` HTTP endpoints
cannot silently fall back to `200 OK` JSON when `ErrorStatus E` is missing; do not
`open scoped PolyFunServer.Schema.ExceptSchema` in modules declaring HTTP endpoints. -/
scoped instance instHasSchemaExcept {ε α : Type} [ie : HasSchema ε] [ia : HasSchema α] :
    HasSchema (Except ε α) where
  schema := .tagged (.cons "error" none ie.schema (.cons "ok" none ia.schema .nil))
  toWire
    | .error e => .inl (ie.toWire e)
    | .ok a    => .inr (.inl (ia.toWire a))
  ofWire
    | .inl we        => (ie.ofWire we).map .error
    | .inr (.inl wa) => (ia.ofWire wa).map .ok
    | .inr (.inr x)  => nomatch x

scoped instance instLawfulHasSchemaExcept {ε α : Type} [ie : HasSchema ε] [ia : HasSchema α]
    [le : LawfulHasSchema ε] [la : LawfulHasSchema α] : LawfulHasSchema (Except ε α) where
  wf := by
    simp [HasSchema.schema, Schema.WF, Schema.WFFor, Entries.WFFor, Entries.names, le.wf, la.wf]
  ofWire_toWire
    | .error e => by simp [HasSchema.ofWire, HasSchema.toWire, le.ofWire_toWire, Except.map]
    | .ok a => by simp [HasSchema.ofWire, HasSchema.toWire, la.ofWire_toWire, Except.map]

end ExceptSchema

/-- Generic `HasSchema` instance for decidable subtype refinements. -/
instance (priority := default + 1) {α : Type} [HasSchema α]
    (p : α → Prop) [DecidablePred p] : HasSchema { x : α // p x } :=
  HasSchema.ofPrism Subtype.val fun v ↦
    if h : p v then .ok ⟨v, h⟩
    else .error (.invalidValue "refinement predicate failed")

instance (priority := default + 1) {α : Type} [HasSchema α] [LawfulHasSchema α]
    (p : α → Prop) [DecidablePred p] : LawfulHasSchema { x : α // p x } :=
  LawfulHasSchema.ofPrism Subtype.val _ fun x ↦ by simp [x.property]

/-- `HasSchema` instance for canonical key-sorted string maps (`JsonMap α`). -/
instance {α : Type} [inst : HasSchema α] : HasSchema (JsonMap α) where
  schema := .dict inst.schema
  toWire mp := mp.map inst.toWire
  ofWire mp := mp.mapM inst.ofWire

instance {α : Type} [inst : HasSchema α] [law : LawfulHasSchema α] :
    LawfulHasSchema (JsonMap α) where
  wf := law.wf
  ofWire_toWire mp := JsonMap.mapM_map_ok inst.toWire inst.ofWire mp law.ofWire_toWire

/-- `HasSchema` instance for the canonical recursive JSON AST `JsonVal`. -/
instance : HasSchema JsonVal where
  schema := .dynamic .any
  toWire := id
  ofWire := .ok

instance : LawfulHasSchema JsonVal where
  wf := rfl
  ofWire_toWire _ := rfl

/-- Construct `HasSchema α` for a recursive ADT backed by a `RecSchema` descriptor and
a prism into `JsonVal`. -/
@[instance_reducible] def HasSchema.ofRecPrism {α : Type} (recSchema : RecSchema)
    (toVal : α → JsonVal) (ofVal : JsonVal → Except DecodeError α) : HasSchema α where
  schema := .dynamic recSchema
  toWire := toVal
  ofWire := ofVal

/-- Lawfulness of `HasSchema.ofRecPrism` whenever `recSchema.WF = true` and `ofVal` is a left
inverse of `toVal`. -/
theorem LawfulHasSchema.ofRecPrism {α : Type} (recSchema : RecSchema)
    (hwf : recSchema.WF = true)
    (toVal : α → JsonVal) (ofVal : JsonVal → Except DecodeError α)
    (hinv : ∀ x, ofVal (toVal x) = .ok x) :
    letI := HasSchema.ofRecPrism recSchema toVal ofVal
    LawfulHasSchema α := by
  letI := HasSchema.ofRecPrism recSchema toVal ofVal
  exact ⟨hwf, hinv⟩

end PolyFunServer.Schema
