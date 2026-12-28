import LSpec
import PolyFunServer.Schema

/-!
# Tests for `deriving HasSchema, LawfulHasSchema`

Verifies automatic `HasSchema` and kernel-verified `LawfulHasSchema` derivation on:
* Empty, single-field, multi-field, nested, inherited (`extends`), polymorphic `extends`,
  value-parameterized, implicit/typeclass-parameterized, and duplicate-parameter structures.
* Empty (monomorphic and parameterized), pure enum, single-argument, multi-argument (named,
  unnamed, colliding, and implicit-argument), and polymorphic inductives.
* Custom `def` type aliases with custom `HasSchema` instances (ensuring aliases are not unfolded).
* Cross-namespace `deriving instance` under namespace shadowing.
* Canonical JSON encoding with real field names and constructor tag names, plus round-tripping.
* Negative `#guard_msgs` diagnostics for unsupported recursive, indexed, `Prop`, and `Type 1` types.
-/

namespace PolyFunServer.SchemaTest.Derive

open LSpec PolyFunServer.Schema

structure EmptyRec where
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

structure SingleRec where
  id : Nat
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

structure UserRec where
  username : String
  age : Nat
  nickname : Option String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

structure NestedRec where
  owner : UserRec
  tag : SingleRec
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

structure ExtendedRec extends SingleRec where
  extra : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

structure Box (α : Type) where
  item : α
  label : String
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

structure NatBoxExt extends Box Nat where
  flag : Bool
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

structure BoundedSlot (n : Nat) where
  idx : Fin n
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

structure ImplBox {α : Type} [BEq α] where
  val : α
  deriving HasSchema, LawfulHasSchema

structure DupParam (a : Nat) (a : String) where
  x : Nat
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

/-- Custom `def` alias with a custom `HasSchema` instance (must NOT be unfolded by deriving). -/
def CustomEmail := String

instance : HasSchema CustomEmail where
  schema := .named "Email" none (.scalar .string)
  toWire s := s
  ofWire s :=
    if s.contains '@' then .ok s
    else .error (.parseError "Email" s)

structure AccountRec where
  email : CustomEmail
  deriving HasSchema

inductive VoidSum where
  deriving HasSchema, LawfulHasSchema

inductive VoidPoly (α : Type) where
  deriving HasSchema, LawfulHasSchema

inductive VoidValParam (n : Nat) where
  deriving HasSchema, LawfulHasSchema

inductive Color where
  | red
  | green
  | blue
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

inductive ProtoState where
  | unauth
  | mfaPending (userId : String) (attemptsLeft : Nat)
  | active (userId : String)
  | anon : String → Bool → ProtoState
  | collide (arg1 : Nat) (_ : String)
  | closed
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

inductive ImplicitCtor where
  | one {a : Nat}
  | two {a : Nat} (b : String)
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

inductive ResultPair (α β : Type) where
  | left (a : α)
  | right (b : β)
  | both (a : α) (b : β)
  deriving DecidableEq, Repr, HasSchema, LawfulHasSchema

namespace OrigNS
structure RemoteRec where
  code : Nat
  deriving DecidableEq, Repr
end OrigNS

namespace ShadowNS
namespace OrigNS
structure RemoteRec where
  other : String
end OrigNS
deriving instance HasSchema, LawfulHasSchema for
  _root_.PolyFunServer.SchemaTest.Derive.OrigNS.RemoteRec
end ShadowNS

/-- Sample record testing bundled `deriving Wire`. -/
structure WireRec where
  /-- Item name. -/
  name : String
  /-- Item count. -/
  count : Nat
  deriving DecidableEq, Repr, Wire

/-- Sample inductive with an unused phantom type parameter testing `deriving Wire`. -/
inductive PhantomSum (α : Type) where
  /-- Empty variant. -/
  | empty
  /-- Numeric tag variant. -/
  | tag (n : Nat)
  /-- Paired variant. -/
  | pair (a : Nat) (b : String)
  deriving DecidableEq, Wire

-- Verify all `LawfulHasSchema` instances synthesize automatically.
example : LawfulHasSchema EmptyRec := inferInstance
example : LawfulHasSchema SingleRec := inferInstance
example : LawfulHasSchema UserRec := inferInstance
example : LawfulHasSchema NestedRec := inferInstance
example : LawfulHasSchema ExtendedRec := inferInstance
example : LawfulHasSchema (Box Nat) := inferInstance
example : LawfulHasSchema NatBoxExt := inferInstance
example : LawfulHasSchema (BoundedSlot 4) := inferInstance
example : LawfulHasSchema (@ImplBox Nat _) := inferInstance
example : LawfulHasSchema (DupParam 1 "x") := inferInstance
example : LawfulHasSchema VoidSum := inferInstance
example : LawfulHasSchema (VoidPoly Nat) := inferInstance
example : LawfulHasSchema (VoidValParam 3) := inferInstance
example : LawfulHasSchema Color := inferInstance
example : LawfulHasSchema ProtoState := inferInstance
example : LawfulHasSchema ImplicitCtor := inferInstance
example : LawfulHasSchema (ResultPair String Nat) := inferInstance
example : LawfulHasSchema OrigNS.RemoteRec := inferInstance
example : LawfulHasSchema WireRec := inferInstance
example : LawfulHasSchema (PhantomSum String) := inferInstance
example : LawfulHasAtom NonEmptyString := inferInstance
example : LawfulHasAtom (BoundedString 1 8) := inferInstance
example : LawfulHasAtom NoNulString := inferInstance
example : LawfulHasSchema NonEmptyString := inferInstance
example : LawfulHasSchema (BoundedString 1 8) := inferInstance
example : LawfulHasSchema NoNulString := inferInstance

private def isOkEq {ε α : Type} [BEq α] (r : Except ε α) (expected : α) : Bool :=
  match r with
  | .ok v => v == expected
  | .error _ => false

private def structRoundTripSpec : Spec :=
  describe "Structures and custom aliases" do
    it "preserves custom def alias HasSchema instances" do
      let badJ := HasSchema.encodeJson (α := AccountRec) ⟨"not-an-email"⟩
      expect (HasSchema.decodeJson (α := AccountRec) badJ matches .error _)
      let okJ := HasSchema.encodeJson (α := AccountRec) ⟨"a@b.com"⟩
      expect (match HasSchema.decodeJson (α := AccountRec) okJ with
        | .ok acc =>
          let s : String := acc.email
          s == "a@b.com"
        | .error _ => false)
    it "round-trips derived structs with real field names" do
      let u : UserRec := ⟨"alice", 30, some "ali"⟩
      let j := HasSchema.encodeJson u
      expect (isOkEq (j.getObjValAs? String "username") "alice")
      expect (isOkEq (j.getObjValAs? Nat "age") 30)
      expect (isOkEq (HasSchema.decodeJson (α := UserRec) j) u)
      let n : NestedRec := ⟨⟨"bob", 25, none⟩, ⟨7⟩⟩
      expect (isOkEq (HasSchema.decodeJson (α := NestedRec) (HasSchema.encodeJson n)) n)
      let e : ExtendedRec := { id := 5, extra := "hi" }
      expect (isOkEq (HasSchema.decodeJson (α := ExtendedRec) (HasSchema.encodeJson e)) e)
      let nb : NatBoxExt := { item := 12, label := "ext", flag := true }
      expect (isOkEq (HasSchema.decodeJson (α := NatBoxExt) (HasSchema.encodeJson nb)) nb)
      let bs : BoundedSlot 4 := ⟨⟨2, by decide⟩⟩
      expect (isOkEq (HasSchema.decodeJson (α := BoundedSlot 4) (HasSchema.encodeJson bs)) bs)
      let r : OrigNS.RemoteRec := ⟨42⟩
      expect (isOkEq (HasSchema.decodeJson (α := OrigNS.RemoteRec) (HasSchema.encodeJson r)) r)
      let b : Box (Option Nat) := ⟨some 42, "answer"⟩
      expect (isOkEq (HasSchema.decodeJson (α := Box (Option Nat)) (HasSchema.encodeJson b)) b)
      expect (isOkEq (HasSchema.decodeJson (α := EmptyRec) (HasSchema.encodeJson ({} : EmptyRec)))
        ({} : EmptyRec))
      expect (isOkEq
        (HasSchema.decodeJson (α := SingleRec) (HasSchema.encodeJson (SingleRec.mk 99)))
        (SingleRec.mk 99))

private def sumAndPrimitivesSpec : Spec :=
  describe "Inductives and validated string primitives" do
    it "round-trips derived enums, sums, implicit ctors, and phantom params" do
      expect (isOkEq (HasSchema.decodeJson (α := Color) (HasSchema.encodeJson Color.green)) .green)
      let ic1 : ImplicitCtor := @ImplicitCtor.one 7
      let ic2 : ImplicitCtor := @ImplicitCtor.two 9 "ok"
      expect (isOkEq (HasSchema.decodeJson (α := ImplicitCtor) (HasSchema.encodeJson ic1)) ic1)
      expect (isOkEq (HasSchema.decodeJson (α := ImplicitCtor) (HasSchema.encodeJson ic2)) ic2)
      let states : List ProtoState :=
        [.unauth, .mfaPending "alice" 3, .active "bob", .anon "x" true, .collide 1 "a", .closed]
      for s in states do
        expect (isOkEq (HasSchema.decodeJson (α := ProtoState) (HasSchema.encodeJson s)) s)
      let pJ := HasSchema.encodeJson (ProtoState.mfaPending "alice" 3)
      expect (isOkEq (pJ.getObjValAs? String "tag") "mfaPending")
      for v in ([.left "hi", .right 7, .both "ok" 9] : List (ResultPair String Nat)) do
        expect (isOkEq (HasSchema.decodeJson (α := ResultPair String Nat)
          (HasSchema.encodeJson v)) v)
      for v in ([.empty, .tag 7, .pair 3 "ok"] : List (PhantomSum String)) do
        expect (isOkEq (HasSchema.decodeJson (α := PhantomSum String) (HasSchema.encodeJson v)) v)
    it "validates NonEmptyString, BoundedString, and NoNulString" do
      expect (HasAtom.decodeText (α := NonEmptyString) "").toOption.isNone
      expect ((HasAtom.decodeText (α := NonEmptyString) "ok").toOption.map Subtype.val == some "ok")
      expect (HasAtom.decodeText (α := BoundedString 1 8) "").toOption.isNone
      expect (HasAtom.decodeText (α := BoundedString 1 8) "123456789").toOption.isNone
      expect ((HasAtom.decodeText (α := BoundedString 1 8) "hello").toOption.map Subtype.val ==
        some "hello")
      expect (HasAtom.decodeText (α := NoNulString) "a\x00b").toOption.isNone
      expect ((HasAtom.decodeText (α := NoNulString) "ab").toOption.map Subtype.val == some "ab")

/-- `LSpec` suite for `Schema/Derive`. -/
def spec : Spec :=
  describe "Derive" do
    structRoundTripSpec
    sumAndPrimitivesSpec

/-! ## Negative `#guard_msgs` derive diagnostics -/

/-- error: cannot derive HasSchema for recursive/nested inductive -/
#guard_msgs (substring := true) in
inductive BadRec where
  | nil
  | cons (next : BadRec)
  deriving HasSchema

/-- error: cannot derive HasSchema for indexed inductive -/
#guard_msgs (substring := true) in
inductive BadIdx : Nat → Type where
  | zero : BadIdx 0
  deriving HasSchema

/--
error: cannot derive HasSchema for `PolyFunServer.SchemaTest.Derive.BadPropField`:
expected a `Type 0` type
-/
#guard_msgs (whitespace := normalized) in
structure BadPropField where
  proof : True
  deriving HasSchema

/--
error: cannot derive HasSchema for `PolyFunServer.SchemaTest.Derive.BadType1Field`:
expected a `Type 0` type
-/
#guard_msgs (whitespace := normalized) in
structure BadType1Field where
  ty : Type
  deriving HasSchema

end PolyFunServer.SchemaTest.Derive
