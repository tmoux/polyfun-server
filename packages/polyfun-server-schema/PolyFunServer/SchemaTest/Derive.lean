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
-/

namespace PolyFunServer.SchemaTest.Derive

open PolyFunServer.Schema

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

-- Cross-namespace `deriving instance` under shadowing.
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

private def isOkEq {ε α : Type} [BEq α] (r : Except ε α) (expected : α) : Bool :=
  match r with
  | .ok v => v == expected
  | .error _ => false

-- Verify custom `def` alias `HasSchema` instance is preserved (rejects non-email!).
#guard
  match HasSchema.decodeJson (α := AccountRec) (HasSchema.encodeJson (α := AccountRec) ⟨"not-an-email"⟩) with
  | .error _ => true
  | .ok _ => false

#guard
  match HasSchema.decodeJson (α := AccountRec) (HasSchema.encodeJson (α := AccountRec) ⟨"a@b.com"⟩) with
  | .ok acc =>
    let s : String := acc.email
    s == "a@b.com"
  | .error _ => false

-- Verify JSON round-trip AND human-readable field/tag names.
#guard
  let u : UserRec := ⟨"alice", 30, some "ali"⟩
  let j := HasSchema.encodeJson u
  isOkEq (j.getObjValAs? String "username") "alice" &&
  isOkEq (j.getObjValAs? Nat "age") 30 &&
  isOkEq (HasSchema.decodeJson (α := UserRec) j) u

#guard
  let n : NestedRec := ⟨⟨"bob", 25, none⟩, ⟨7⟩⟩
  isOkEq (HasSchema.decodeJson (α := NestedRec) (HasSchema.encodeJson n)) n

#guard
  let e : ExtendedRec := { id := 5, extra := "hi" }
  isOkEq (HasSchema.decodeJson (α := ExtendedRec) (HasSchema.encodeJson e)) e

#guard
  let nb : NatBoxExt := { item := 12, label := "ext", flag := true }
  isOkEq (HasSchema.decodeJson (α := NatBoxExt) (HasSchema.encodeJson nb)) nb

#guard
  let bs : BoundedSlot 4 := ⟨⟨2, by decide⟩⟩
  isOkEq (HasSchema.decodeJson (α := BoundedSlot 4) (HasSchema.encodeJson bs)) bs

#guard
  let ic1 : ImplicitCtor := @ImplicitCtor.one 7
  let ic2 : ImplicitCtor := @ImplicitCtor.two 9 "ok"
  isOkEq (HasSchema.decodeJson (α := ImplicitCtor) (HasSchema.encodeJson ic1)) ic1 &&
  isOkEq (HasSchema.decodeJson (α := ImplicitCtor) (HasSchema.encodeJson ic2)) ic2

#guard
  let r : OrigNS.RemoteRec := ⟨42⟩
  isOkEq (HasSchema.decodeJson (α := OrigNS.RemoteRec) (HasSchema.encodeJson r)) r

#guard
  let b : Box (Option Nat) := ⟨some 42, "answer"⟩
  isOkEq (HasSchema.decodeJson (α := Box (Option Nat)) (HasSchema.encodeJson b)) b

#guard
  let states : List ProtoState :=
    [.unauth, .mfaPending "alice" 3, .active "bob", .anon "x" true, .collide 1 "a", .closed]
  states.all fun s ↦
    isOkEq (HasSchema.decodeJson (α := ProtoState) (HasSchema.encodeJson s)) s

#guard
  isOkEq ((HasSchema.encodeJson (ProtoState.mfaPending "alice" 3)).getObjValAs? String "tag")
    "mfaPending"

#guard
  let vals : List (ResultPair String Nat) := [.left "hi", .right 7, .both "ok" 9]
  vals.all fun v ↦
    isOkEq (HasSchema.decodeJson (α := ResultPair String Nat) (HasSchema.encodeJson v)) v

#guard
  isOkEq (HasSchema.decodeJson (α := EmptyRec) (HasSchema.encodeJson ({} : EmptyRec)))
    ({} : EmptyRec) &&
  isOkEq (HasSchema.decodeJson (α := SingleRec) (HasSchema.encodeJson (SingleRec.mk 99)))
    (SingleRec.mk 99) &&
  isOkEq (HasSchema.decodeJson (α := Color) (HasSchema.encodeJson Color.green)) Color.green

/-! ## `deriving Wire`, phantom type parameters, and validated string primitives -/

structure WireRec where
  name : String
  count : Nat
  deriving DecidableEq, Repr, Wire

inductive PhantomSum (α : Type) where
  | empty
  | tag (n : Nat)
  | pair (a : Nat) (b : String)
  deriving DecidableEq, Wire

example : LawfulHasSchema WireRec := inferInstance
example : LawfulHasSchema (PhantomSum String) := inferInstance
example : LawfulHasAtom NonEmptyString := inferInstance
example : LawfulHasAtom (BoundedString 1 8) := inferInstance
example : LawfulHasAtom NoNulString := inferInstance
example : LawfulHasSchema NonEmptyString := inferInstance
example : LawfulHasSchema (BoundedString 1 8) := inferInstance
example : LawfulHasSchema NoNulString := inferInstance

#guard
  let vals : List (PhantomSum String) := [.empty, .tag 7, .pair 3 "ok"]
  vals.all fun v ↦
    isOkEq (HasSchema.decodeJson (α := PhantomSum String) (HasSchema.encodeJson v)) v

#guard (HasAtom.decodeText (α := NonEmptyString) "").toOption.isNone
#guard (HasAtom.decodeText (α := NonEmptyString) "ok").toOption.map Subtype.val == some "ok"
#guard (HasAtom.decodeText (α := BoundedString 1 8) "").toOption.isNone
#guard (HasAtom.decodeText (α := BoundedString 1 8) "123456789").toOption.isNone
#guard
  (HasAtom.decodeText (α := BoundedString 1 8) "hello").toOption.map Subtype.val == some "hello"
#guard (HasAtom.decodeText (α := NoNulString) "a\x00b").toOption.isNone
#guard (HasAtom.decodeText (α := NoNulString) "ab").toOption.map Subtype.val == some "ab"

end PolyFunServer.SchemaTest.Derive
