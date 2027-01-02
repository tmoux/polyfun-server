import LSpec
import PolyFunServer.Schema

/-!
# Tests for `deriving WireCodec, LawfulWireCodec, Wire`

Verifies automatic `WireCodec` and kernel-verified `LawfulWireCodec` derivation on:
* Empty, single-field, multi-field, nested, inherited (`extends`), polymorphic `extends`,
  value-parameterized, implicit/typeclass-parameterized, and duplicate-parameter structures.
* Empty (monomorphic and parameterized), pure enum, single-argument, multi-argument (named,
  unnamed, colliding, and implicit-argument), and polymorphic inductives.
* Custom `def` type aliases with custom `WireCodec` instances (ensuring aliases are not unfolded).
* Cross-namespace `deriving instance` under namespace shadowing.
* Canonical JSON encoding with real field names and constructor tag names, plus round-tripping.
* Negative `#guard_msgs` diagnostics for unsupported recursive, indexed, `Prop`, and `Type 1` types.
-/

namespace PolyFunServer.SchemaTest.Derive

open LSpec PolyFunServer.Schema

structure EmptyRec where
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

structure SingleRec where
  id : Nat
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

structure UserRec where
  username : String
  age : Nat
  nickname : Option String
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

structure NestedRec where
  owner : UserRec
  tag : SingleRec
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

structure ExtendedRec extends SingleRec where
  extra : String
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

structure Box (α : Type) where
  item : α
  label : String
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

structure NatBoxExt extends Box Nat where
  flag : Bool
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

structure BoundedSlot (n : Nat) where
  idx : Fin n
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

structure ImplBox {α : Type} [BEq α] where
  val : α
  deriving WireCodec, LawfulWireCodec

structure DupParam (a : Nat) (a : String) where
  x : Nat
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

/-- Custom `def` alias with a custom `WireCodec` instance (must NOT be unfolded by deriving). -/
def CustomEmail := String

instance : WireCodec CustomEmail where
  schema := .named "Email" (.scalar .string)
  toWire s := s
  ofWire s :=
    if s.contains '@' then .ok s
    else .error (.parse "Email" s)

structure AccountRec where
  email : CustomEmail
  deriving WireCodec

inductive VoidSum where
  deriving WireCodec, LawfulWireCodec

inductive VoidPoly (α : Type) where
  deriving WireCodec, LawfulWireCodec

inductive VoidValParam (n : Nat) where
  deriving WireCodec, LawfulWireCodec

inductive Color where
  | red
  | green
  | blue
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

inductive ProtoState where
  | unauth
  | mfaPending (userId : String) (attemptsLeft : Nat)
  | active (userId : String)
  | anon : String → Bool → ProtoState
  | collide (arg1 : Nat) (_ : String)
  | closed
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

inductive ImplicitCtor where
  | one {a : Nat}
  | two {a : Nat} (b : String)
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

inductive ResultPair (α β : Type) where
  | left (a : α)
  | right (b : β)
  | both (a : α) (b : β)
  deriving DecidableEq, Repr, WireCodec, LawfulWireCodec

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
deriving instance WireCodec, LawfulWireCodec for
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

-- Verify all `LawfulWireCodec` and `Wire` instances synthesize automatically.
example : LawfulWireCodec EmptyRec := inferInstance
example : LawfulWireCodec SingleRec := inferInstance
example : LawfulWireCodec UserRec := inferInstance
example : LawfulWireCodec NestedRec := inferInstance
example : LawfulWireCodec ExtendedRec := inferInstance
example : LawfulWireCodec (Box Nat) := inferInstance
example : LawfulWireCodec NatBoxExt := inferInstance
example : LawfulWireCodec (BoundedSlot 4) := inferInstance
example : LawfulWireCodec (@ImplBox Nat _) := inferInstance
example : LawfulWireCodec (DupParam 1 "x") := inferInstance
example : LawfulWireCodec VoidSum := inferInstance
example : LawfulWireCodec (VoidPoly Nat) := inferInstance
example : LawfulWireCodec (VoidValParam 3) := inferInstance
example : LawfulWireCodec Color := inferInstance
example : LawfulWireCodec ProtoState := inferInstance
example : LawfulWireCodec ImplicitCtor := inferInstance
example : LawfulWireCodec (ResultPair String Nat) := inferInstance
example : LawfulWireCodec OrigNS.RemoteRec := inferInstance
example : Wire WireRec := inferInstance
example : Wire (PhantomSum String) := inferInstance
example : LawfulScalarCodec NonEmptyString := inferInstance
example : LawfulScalarCodec (BoundedString 1 8) := inferInstance
example : LawfulScalarCodec NoNulString := inferInstance
example : LawfulWireCodec NonEmptyString := inferInstance
example : LawfulWireCodec (BoundedString 1 8) := inferInstance
example : LawfulWireCodec NoNulString := inferInstance

private def isOkEq {ε α : Type} [BEq α] (r : Except ε α) (expected : α) : Bool :=
  match r with
  | .ok v => v == expected
  | .error _ => false

private def structRoundTripSpec : Spec :=
  describe "Structures and custom aliases" do
    it "preserves custom def alias WireCodec instances" do
      let badJ := WireCodec.encodeJson (α := AccountRec) ⟨"not-an-email"⟩
      expect (WireCodec.decodeJson (α := AccountRec) badJ matches .error _)
      let okJ := WireCodec.encodeJson (α := AccountRec) ⟨"a@b.com"⟩
      expect (match WireCodec.decodeJson (α := AccountRec) okJ with
        | .ok acc =>
          let s : String := acc.email
          s == "a@b.com"
        | .error _ => false)
    it "round-trips derived structs with real field names" do
      let u : UserRec := ⟨"alice", 30, some "ali"⟩
      let j := WireCodec.encodeJson u
      expect (isOkEq (j.getObjValAs? String "username") "alice")
      expect (isOkEq (j.getObjValAs? Nat "age") 30)
      expect (isOkEq (WireCodec.decodeJson (α := UserRec) j) u)
      let n : NestedRec := ⟨⟨"bob", 25, none⟩, ⟨7⟩⟩
      expect (isOkEq (WireCodec.decodeJson (α := NestedRec) (WireCodec.encodeJson n)) n)
      let e : ExtendedRec := { id := 5, extra := "hi" }
      expect (isOkEq (WireCodec.decodeJson (α := ExtendedRec) (WireCodec.encodeJson e)) e)
      let nb : NatBoxExt := { item := 12, label := "ext", flag := true }
      expect (isOkEq (WireCodec.decodeJson (α := NatBoxExt) (WireCodec.encodeJson nb)) nb)
      let bs : BoundedSlot 4 := ⟨⟨2, by decide⟩⟩
      expect (isOkEq (WireCodec.decodeJson (α := BoundedSlot 4) (WireCodec.encodeJson bs)) bs)
      let r : OrigNS.RemoteRec := ⟨42⟩
      expect (isOkEq (WireCodec.decodeJson (α := OrigNS.RemoteRec) (WireCodec.encodeJson r)) r)
      let b : Box (Option Nat) := ⟨some 42, "answer"⟩
      expect (isOkEq (WireCodec.decodeJson (α := Box (Option Nat)) (WireCodec.encodeJson b)) b)
      expect (isOkEq (WireCodec.decodeJson (α := EmptyRec) (WireCodec.encodeJson ({} : EmptyRec)))
        ({} : EmptyRec))
      expect (isOkEq
        (WireCodec.decodeJson (α := SingleRec) (WireCodec.encodeJson (SingleRec.mk 99)))
        (SingleRec.mk 99))

private def sumAndPrimitivesSpec : Spec :=
  describe "Inductives and validated string primitives" do
    it "round-trips derived enums, sums, implicit ctors, and phantom params" do
      expect (isOkEq (WireCodec.decodeJson (α := Color) (WireCodec.encodeJson Color.green)) .green)
      let ic1 : ImplicitCtor := @ImplicitCtor.one 7
      let ic2 : ImplicitCtor := @ImplicitCtor.two 9 "ok"
      expect (isOkEq (WireCodec.decodeJson (α := ImplicitCtor) (WireCodec.encodeJson ic1)) ic1)
      expect (isOkEq (WireCodec.decodeJson (α := ImplicitCtor) (WireCodec.encodeJson ic2)) ic2)
      let states : List ProtoState :=
        [.unauth, .mfaPending "alice" 3, .active "bob", .anon "x" true, .collide 1 "a", .closed]
      for s in states do
        expect (isOkEq (WireCodec.decodeJson (α := ProtoState) (WireCodec.encodeJson s)) s)
      let pJ := WireCodec.encodeJson (ProtoState.mfaPending "alice" 3)
      expect (isOkEq (pJ.getObjValAs? String "tag") "mfaPending")
      for v in ([.left "hi", .right 7, .both "ok" 9] : List (ResultPair String Nat)) do
        expect (isOkEq (WireCodec.decodeJson (α := ResultPair String Nat)
          (WireCodec.encodeJson v)) v)
      for v in ([.empty, .tag 7, .pair 3 "ok"] : List (PhantomSum String)) do
        expect (isOkEq (WireCodec.decodeJson (α := PhantomSum String) (WireCodec.encodeJson v)) v)
    it "validates NonEmptyString, BoundedString, and NoNulString" do
      expect (ScalarCodec.decodeText (α := NonEmptyString) "").toOption.isNone
      expect ((ScalarCodec.decodeText (α := NonEmptyString) "ok").toOption.map Subtype.val ==
        some "ok")
      expect (ScalarCodec.decodeText (α := BoundedString 1 8) "").toOption.isNone
      expect (ScalarCodec.decodeText (α := BoundedString 1 8) "123456789").toOption.isNone
      expect ((ScalarCodec.decodeText (α := BoundedString 1 8) "hello").toOption.map Subtype.val ==
        some "hello")
      expect (ScalarCodec.decodeText (α := NoNulString) "a\x00b").toOption.isNone
      expect ((ScalarCodec.decodeText (α := NoNulString) "ab").toOption.map Subtype.val ==
        some "ab")

/-- `LSpec` suite for `Schema/Derive`. -/
def spec : Spec :=
  describe "Derive" do
    structRoundTripSpec
    sumAndPrimitivesSpec

/-! ## Negative `#guard_msgs` derive diagnostics -/

/-- error: cannot derive WireCodec for recursive/nested inductive -/
#guard_msgs (substring := true) in
inductive BadRec where
  | nil
  | cons (next : BadRec)
  deriving WireCodec

/-- error: cannot derive WireCodec for indexed inductive -/
#guard_msgs (substring := true) in
inductive BadIdx : Nat → Type where
  | zero : BadIdx 0
  deriving WireCodec

/--
error: cannot derive WireCodec for `PolyFunServer.SchemaTest.Derive.BadPropField`:
expected a `Type 0` type
-/
#guard_msgs (whitespace := normalized) in
structure BadPropField where
  proof : True
  deriving WireCodec

/--
error: cannot derive WireCodec for `PolyFunServer.SchemaTest.Derive.BadType1Field`:
expected a `Type 0` type
-/
#guard_msgs (whitespace := normalized) in
structure BadType1Field where
  ty : Type
  deriving WireCodec

end PolyFunServer.SchemaTest.Derive
