import PolyFunServer.Schema

/-!
# Tests for `JsonMap`, `JsonVal`/`RecSchema`, and `JsonEncodingOptions`

Covers canonical sorted string maps, `Std.HashMap` round-trips, recursive ADTs via
`HasSchema.ofRecPrism` / `LawfulHasSchema.ofRecPrism`, binary depth/ordering bounds, and
configurable JSON encoding options (`.adjacent`, `.external`, `.internal`, `.nullable`,
`.wrapped`).
-/

namespace PolyFunServer.SchemaTest.MapRecursiveWire

open Lean PolyFunServer.Schema

/-! ## `JsonMap` & `Std.HashMap` round-trips -/

private def sampleMap : JsonMap Nat :=
  (JsonMap.empty.insert "zebra" 3).insert "alpha" 1 |>.insert "middle" 2

#guard sampleMap.entries == [("alpha", 1), ("middle", 2), ("zebra", 3)]
#guard sampleMap.get? "alpha" == some 1
#guard sampleMap.get? "missing" == none
#guard (sampleMap.insert "alpha" 99).get? "alpha" == some 99
#guard (sampleMap.insert "alpha" 99).entries.length == 3
#guard (JsonMap.ofSorted? [("b", 1), ("a", 2)]).isNone
#guard (JsonMap.ofSorted? [("a", 1), ("a", 2)]).isNone
#guard (JsonMap.ofSorted? [("a", 1), ("b", 2)]).isSome

#guard
  let hm : Std.HashMap String Nat :=
    ((Std.HashMap.emptyWithCapacity 4).insert "k2" 20).insert "k1" 10
  let jm := JsonMap.ofHashMap hm
  let hm' := jm.toHashMap
  jm.entries == [("k1", 10), ("k2", 20)] &&
  hm'.get? "k1" == some 10 && hm'.get? "k2" == some 20 && hm'.size == 2

#guard (HasSchema.decodeJson (α := JsonMap Nat) (HasSchema.encodeJson sampleMap)).toOption ==
  some sampleMap
#guard (HasSchema.decodeBinary (α := JsonMap Nat) (HasSchema.encodeBinary sampleMap)).toOption ==
  some sampleMap

-- Unsorted binary `.dict` payload rejected by `decodeBinary`.
#guard
  let badDictBytes : ByteArray := ByteArray.mk <| (
    encodeVarNat 2 ++
    Scalar.encodeBinaryBytes .string "b" ++ Scalar.encodeBinaryBytes .nat 1 ++
    Scalar.encodeBinaryBytes .string "a" ++ Scalar.encodeBinaryBytes .nat 2
  ).toArray
  HasSchema.decodeBinary (α := JsonMap Nat) badDictBytes matches .error _

/-! ## Recursive ADT via `HasSchema.ofRecPrism` -/

private inductive Folder where
  | node (name : String) (children : List Folder)
  deriving Repr

mutual
  private def Folder.beq : Folder → Folder → Bool
    | .node n₁ c₁, .node n₂ c₂ => n₁ == n₂ && Folder.beqList c₁ c₂

  private def Folder.beqList : List Folder → List Folder → Bool
    | [], [] => true
    | x :: xs, y :: ys => Folder.beq x y && Folder.beqList xs ys
    | _, _ => false
end

private def folderRecSchema : RecSchema :=
  .recDef "Folder"
    [ ( "Folder"
      , .record
          [ ("name", .scalar .string)
          , ("children", .array (.ref "Folder")) ] ) ]

private def Folder.toJsonVal : Folder → JsonVal
  | .node name children =>
    JsonVal.objOfList
      [ ("children", JsonVal.arr (children.map Folder.toJsonVal))
      , ("name", JsonVal.str name) ]

private def Folder.ofJsonValRaw : Nat → JsonValRaw → Except DecodeError Folder
  | 0, _ => .error (.parseError "Folder" "nesting depth exceeded")
  | fuel + 1, .obj fields => do
    let nameVal ← match fields.lookup "name" with
      | some v => pure v
      | none => .error (.missingField "name")
    let name ← match nameVal with
      | .str s => pure s
      | _ => .error (.parseError "string" "expected folder name")
    let kidsVal ← match fields.lookup "children" with
      | some v => pure v
      | none => .error (.missingField "children")
    let kids ← match kidsVal with
      | .arr xs => xs.mapM (Folder.ofJsonValRaw fuel)
      | _ => .error (.parseError "array" "expected children array")
    pure (.node name kids)
  | _ + 1, _ => .error (.parseError "Folder" "expected object")

private def Folder.ofJsonVal (v : JsonVal) : Except DecodeError Folder :=
  Folder.ofJsonValRaw 64 v.val

private def sampleFolder : Folder :=
  .node "root"
    [ .node "docs" [.node "specs" []]
    , .node "bin" [] ]

private instance : HasSchema Folder :=
  HasSchema.ofRecPrism folderRecSchema Folder.toJsonVal Folder.ofJsonVal

-- Bounded `Folder` round-trip checks (JSON & binary).
#guard
  match HasSchema.decodeJson (α := Folder) (HasSchema.encodeJson sampleFolder) with
  | .ok f => Folder.beq f sampleFolder
  | .error _ => false

#guard
  match HasSchema.decodeBinary (α := Folder) (HasSchema.encodeBinary sampleFolder) with
  | .ok f => Folder.beq f sampleFolder
  | .error _ => false

-- Unbounded `JsonVal` round-trip via `LawfulHasSchema`.
example (v : JsonVal) : HasSchema.decodeJson (HasSchema.encodeJson v) = .ok v :=
  LawfulHasSchema.decodeJson_encodeJson v

example (v : JsonVal) : HasSchema.decodeBinary (HasSchema.encodeBinary v) = .ok v :=
  LawfulHasSchema.decodeBinary_encodeBinary v

-- Bounded depth test: deeply nested `JsonVal` rejected by `BinaryLimits.maxDepth`.
private def nestArr : Nat → JsonVal
  | 0 => JsonVal.int 1
  | n + 1 => JsonVal.arr [nestArr n]

#guard
  let deep := nestArr 5
  let bs := HasSchema.encodeBinary deep
  (HasSchema.decodeBinaryBounded (α := JsonVal) bs { maxDepth := 3 }) matches .error _ &&
  (HasSchema.decodeBinaryBounded (α := JsonVal) bs { maxDepth := 16 }).toOption == some deep

/-! ## `HasSchema.ofRecPrism` / `LawfulHasSchema.ofRecPrism` theorem instantiation -/

private structure BoundedTree where
  val : JsonVal
  deriving DecidableEq

private def boundedTreeSchema : RecSchema :=
  .recDef "BoundedTree" [("BoundedTree", .any)]

private local instance : HasSchema BoundedTree :=
  HasSchema.ofRecPrism boundedTreeSchema BoundedTree.val (fun v ↦ .ok ⟨v⟩)

private local instance : LawfulHasSchema BoundedTree :=
  LawfulHasSchema.ofRecPrism boundedTreeSchema (by decide) BoundedTree.val (fun v ↦ .ok ⟨v⟩)
    (fun _ ↦ rfl)

#guard (Schema.dynamic (.recDef "BoundedTree" [])).WF == false

example (t : BoundedTree) : HasSchema.decodeJson (HasSchema.encodeJson t) = .ok t :=
  LawfulHasSchema.decodeJson_encodeJson t

example (t : BoundedTree) : HasSchema.decodeBinary (HasSchema.encodeBinary t) = .ok t :=
  LawfulHasSchema.decodeBinary_encodeBinary t

/-! ## Configurable JSON `JsonEncodingOptions` -/

private structure PointRec where
  x : Int
  y : Int
  deriving DecidableEq, HasSchema, LawfulHasSchema

private inductive Event where
  | ping (seq : Nat)
  | move (pos : PointRec)
  deriving DecidableEq, HasSchema, LawfulHasSchema

private structure CircleData where
  radius : Nat
  deriving DecidableEq, HasSchema, LawfulHasSchema

private structure RectData where
  width : Nat
  height : Nat
  deriving DecidableEq, HasSchema, LawfulHasSchema

private inductive Shape where
  | circle (data : CircleData)
  | rect (data : RectData)
  deriving DecidableEq, HasSchema, LawfulHasSchema

private def optsAdjDefault : JsonEncodingOptions := { tagStyle := .adjacent }
private def optsAdjCustom : JsonEncodingOptions :=
  { tagStyle := .adjacent "kind" "data", optionStyle := .wrapped }
private def optsExt : JsonEncodingOptions :=
  { tagStyle := .external, optionStyle := .wrapped }
private def optsInt : JsonEncodingOptions :=
  { tagStyle := .internal "type", optionStyle := .nullable }

private def sampleShape : Shape := .rect { width := 10, height := 20 }
private def sampleEvent : Event := .move { x := -3, y := 7 }

-- Default adjacent style.
#guard
  let j := HasSchema.encodeJsonWith optsAdjDefault sampleEvent
  (j.getObjValAs? String "tag").toOption == some "move" &&
  (HasSchema.decodeJsonWith optsAdjDefault j).toOption == some sampleEvent

-- Custom adjacent field names.
#guard
  let j := HasSchema.encodeJsonWith optsAdjCustom sampleEvent
  (j.getObjValAs? String "kind").toOption == some "move" &&
  (j.getObjVal? "data").isOk &&
  (HasSchema.decodeJsonWith optsAdjCustom j).toOption == some sampleEvent

-- External single-key tagging.
#guard
  let j := HasSchema.encodeJsonWith optsExt sampleEvent
  (j.getObjVal? "move").isOk &&
  (HasSchema.decodeJsonWith optsExt j).toOption == some sampleEvent

-- Internal tagging merges discriminator directly into record variant object.
#guard
  let j := HasSchema.encodeJsonWith optsInt sampleShape
  (j.getObjValAs? String "type").toOption == some "rect" &&
  (j.getObjValAs? Nat "width").toOption == some 10 &&
  (j.getObjValAs? Nat "height").toOption == some 20 &&
  (HasSchema.decodeJsonWith optsInt j).toOption == some sampleShape

-- `WFFor` rejects non-record variant and colliding `tagField` for `.internal`.
#guard (HasSchema.schema (α := Event)).WFFor optsInt == false
#guard (HasSchema.schema (α := Shape)).WFFor { tagStyle := .internal "radius" } == false
#guard (HasSchema.schema (α := Shape)).WFFor optsInt == true

-- `.nullable` vs `.wrapped` options.
#guard HasSchema.encodeJsonWith optsInt (some "hi" : Option String) == Json.str "hi"
#guard
  let j := HasSchema.encodeJsonWith optsExt (some "hi" : Option String)
  (j.getObjValAs? String "some").toOption == some "hi" &&
  (HasSchema.decodeJsonWith optsExt j).toOption == some (some "hi" : Option String)
#guard HasSchema.encodeJsonWith optsExt (none : Option String) == Json.null

-- Kernel-verified `LawfulHasSchema.decodeJsonWith_encodeJsonWith` instantiation.
example (s : Shape) :
    HasSchema.decodeJsonWith optsInt (HasSchema.encodeJsonWith optsInt s) = .ok s :=
  LawfulHasSchema.decodeJsonWith_encodeJsonWith optsInt (by decide) s

example (e : Event) :
    HasSchema.decodeJsonWith optsExt (HasSchema.encodeJsonWith optsExt e) = .ok e :=
  LawfulHasSchema.decodeJsonWith_encodeJsonWith optsExt (by decide) e

example (e : Event) :
    HasSchema.decodeJsonWith optsAdjCustom (HasSchema.encodeJsonWith optsAdjCustom e) = .ok e :=
  LawfulHasSchema.decodeJsonWith_encodeJsonWith optsAdjCustom (by decide) e

/-! ## Additional binary decoder edge-case coverage -/

-- Duplicate keys rejected by binary `.dict` decoder.
#guard
  let dupDictBytes : ByteArray := ByteArray.mk <| (
    encodeVarNat 2 ++
    Scalar.encodeBinaryBytes .string "a" ++ Scalar.encodeBinaryBytes .nat 1 ++
    Scalar.encodeBinaryBytes .string "a" ++ Scalar.encodeBinaryBytes .nat 2
  ).toArray
  HasSchema.decodeBinary (α := JsonMap Nat) dupDictBytes matches .error _

-- Non-canonical (unsorted) `JsonVal` object rejected by binary `.dynamic` decoder.
#guard
  let raw : List UInt8 := encodeJsonValBinaryBytes <|
    .obj [("z", .int 1), ("a", .int 2)]
  let framed := ByteArray.mk (encodeVarNat raw.length ++ raw).toArray
  HasSchema.decodeBinary (α := JsonVal) framed matches .error _

-- Inner-frame trailing byte rejected by binary `.dynamic` decoder.
#guard
  let raw : List UInt8 := encodeJsonValBinaryBytes .null ++ [0x00]
  let framed := ByteArray.mk (encodeVarNat raw.length ++ raw).toArray
  HasSchema.decodeBinary (α := JsonVal) framed matches .error _

-- Non-integer JSON number rejected by `JsonVal.ofJson`.
#guard JsonVal.ofJson (Json.num ⟨15, 1⟩) matches .error _

-- `BinaryLimits.maxCollectionLen` on `.dict` and `maxBytesLen` on `.dynamic`.
#guard
  let bs := HasSchema.encodeBinary sampleMap
  (HasSchema.decodeBinaryBounded (α := JsonMap Nat) bs { maxCollectionLen := 2 }) matches .error _
#guard
  let bs := HasSchema.encodeBinary (nestArr 3)
  (HasSchema.decodeBinaryBounded (α := JsonVal) bs { maxBytesLen := 2 }) matches .error _

-- `RecSchema.WF` validation.
#guard folderRecSchema.WF == true
#guard RecSchema.any.WF == true
#guard (RecSchema.recDef "Missing" []).WF == false
#guard (RecSchema.recDef "A" [("A", .ref "Ghost")]).WF == false
#guard (RecSchema.record [("x", .scalar .nat), ("x", .scalar .nat)]).WF == false
#guard (RecSchema.tagged [("t", .scalar .nat), ("t", .scalar .bool)]).WF == false
#guard (RecSchema.recDef "A" [("A", .scalar .nat), ("A", .scalar .bool)]).WF == false

-- `.adjacent tf tf` rejected by `WFFor`.
#guard (HasSchema.schema (α := Event)).WFFor { tagStyle := .adjacent "tag" "tag" } == false

-- `.internal` with `.named`-wrapped record accepted; colliding/non-record variants rejected.
private def namedInternalSchema : Schema :=
  .tagged <|
    .cons "ok" none (.named "OkRec" none (.record (.cons "id" none (.scalar .nat) .nil))) .nil

#guard namedInternalSchema.WFFor optsInt == true
#guard
  let v : namedInternalSchema.Denote := .inl (7, ())
  let j := namedInternalSchema.encodeJsonWith optsInt v
  (j.getObjValAs? String "type").toOption == some "ok" &&
  (namedInternalSchema.decodeJsonWith optsInt j).toOption == some v

#guard (Schema.tagged (.cons "a" none
  (.named "Bad" none (.record (.cons "type" none (.scalar .nat) .nil))) .nil)).WFFor optsInt
  == false
#guard (Schema.tagged (.cons "a" none (.dict (.scalar .nat)) .nil)).WFFor optsInt == false
#guard (Schema.tagged (.cons "a" none (.tagged .nil) .nil)).WFFor optsInt == false
#guard (Schema.tagged (.cons "a" none (.option (.scalar .nat)) .nil)).WFFor optsInt == false
#guard (Schema.tagged (.cons "a" none (.dynamic .any) .nil)).WFFor optsInt == false

-- `.external` rejects `{}` and multi-key objects.
#guard HasSchema.decodeJsonWith optsExt (Json.mkObj []) (α := Event) matches .error _
#guard
  HasSchema.decodeJsonWith optsExt
    (Json.mkObj [("ping", Json.num 1), ("extra", Json.num 2)]) (α := Event) matches .error _

-- `.nullable` distinguishes `some JsonVal.null` (`{"some": null}`) from `none` (`null`).
#guard
  let sNull : Option JsonVal := some JsonVal.null
  let j := HasSchema.encodeJsonWith optsInt sNull
  (j.getObjVal? "some").toOption == some Json.null &&
  (HasSchema.decodeJsonWith optsInt j).toOption == some sNull &&
  (HasSchema.decodeJsonWith optsInt Json.null).toOption == some (none : Option JsonVal)

end PolyFunServer.SchemaTest.MapRecursiveWire
