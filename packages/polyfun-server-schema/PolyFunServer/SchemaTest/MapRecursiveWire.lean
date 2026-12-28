import LSpec
import PolyFunServer.Schema

/-!
# Tests for `JsonMap`, `JsonVal`/`RecSchema`, and `JsonEncodingOptions`

Covers canonical sorted string maps, `Std.HashMap` round-trips, recursive ADTs via
`HasSchema.ofRecPrism` / `LawfulHasSchema.ofRecPrism`, binary depth/ordering bounds, and
configurable JSON encoding options (`.adjacent`, `.external`, `.internal`, `.nullable`,
`.wrapped`).
-/

namespace PolyFunServer.SchemaTest.MapRecursiveWire

open Lean LSpec PolyFunServer.Schema

private def sampleMap : JsonMap Nat :=
  (JsonMap.empty.insert "zebra" 3).insert "alpha" 1 |>.insert "middle" 2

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
    let some nameVal := fields.lookup "name" | .error (.missingField "name")
    let .str name := nameVal | .error (.parseError "string" "expected folder name")
    let some kidsVal := fields.lookup "children" | .error (.missingField "children")
    let .arr xs := kidsVal | .error (.parseError "array" "expected children array")
    pure (.node name (← xs.mapM (Folder.ofJsonValRaw fuel)))
  | _ + 1, _ => .error (.parseError "Folder" "expected object")

private def Folder.ofJsonVal (v : JsonVal) : Except DecodeError Folder :=
  Folder.ofJsonValRaw 64 v.val

private def sampleFolder : Folder :=
  .node "root" [ .node "docs" [.node "specs" []], .node "bin" [] ]

private instance : HasSchema Folder :=
  HasSchema.ofRecPrism folderRecSchema Folder.toJsonVal Folder.ofJsonVal

private def nestArr : Nat → JsonVal
  | 0 => JsonVal.int 1
  | n + 1 => JsonVal.arr [nestArr n]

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

private def namedInternalSchema : Schema :=
  .tagged <|
    .cons "ok" none (.named "OkRec" none (.record (.cons "id" none (.scalar .nat) .nil))) .nil

private def jsonMapSpec : Spec :=
  describe "JsonMap and Std.HashMap" do
    it "keeps entries sorted and rejects unsorted/duplicate inputs" do
      shouldBe sampleMap.entries [("alpha", 1), ("middle", 2), ("zebra", 3)]
      shouldBe (sampleMap.get? "alpha") (some 1)
      shouldBe (sampleMap.get? "missing") none
      shouldBe ((sampleMap.insert "alpha" 99).get? "alpha") (some 99)
      shouldBe (sampleMap.insert "alpha" 99).entries.length 3
      expect (JsonMap.ofSorted? [("b", 1), ("a", 2)]).isNone
      expect (JsonMap.ofSorted? [("a", 1), ("a", 2)]).isNone
      expect (JsonMap.ofSorted? [("a", 1), ("b", 2)]).isSome
    it "round-trips Std.HashMap, JSON, and binary encodings" do
      let hm : Std.HashMap String Nat :=
        ((Std.HashMap.emptyWithCapacity 4).insert "k2" 20).insert "k1" 10
      let jm := JsonMap.ofHashMap hm
      let hm' := jm.toHashMap
      shouldBe jm.entries [("k1", 10), ("k2", 20)]
      shouldBe (hm'.get? "k1") (some 10)
      shouldBe (hm'.get? "k2") (some 20)
      shouldBe hm'.size 2
      expect ((HasSchema.decodeJson (α := JsonMap Nat)
        (HasSchema.encodeJson sampleMap)).toOption == some sampleMap)
      expect ((HasSchema.decodeBinary (α := JsonMap Nat)
        (HasSchema.encodeBinary sampleMap)).toOption == some sampleMap)
    it "rejects unsorted and duplicate binary .dict payloads" do
      let badDictBytes : ByteArray := ByteArray.mk <| (
        encodeVarNat 2 ++
        Scalar.encodeBinaryBytes .string "b" ++ Scalar.encodeBinaryBytes .nat 1 ++
        Scalar.encodeBinaryBytes .string "a" ++ Scalar.encodeBinaryBytes .nat 2).toArray
      expect (HasSchema.decodeBinary (α := JsonMap Nat) badDictBytes matches .error _)
      let dupDictBytes : ByteArray := ByteArray.mk <| (
        encodeVarNat 2 ++
        Scalar.encodeBinaryBytes .string "a" ++ Scalar.encodeBinaryBytes .nat 1 ++
        Scalar.encodeBinaryBytes .string "a" ++ Scalar.encodeBinaryBytes .nat 2).toArray
      expect (HasSchema.decodeBinary (α := JsonMap Nat) dupDictBytes matches .error _)

private def recSchemaSpec : Spec :=
  describe "RecSchema and JsonVal bounds" do
    it "round-trips recursive Folder via JSON and binary" do
      expect (match HasSchema.decodeJson (α := Folder) (HasSchema.encodeJson sampleFolder) with
        | .ok f => Folder.beq f sampleFolder | .error _ => false)
      expect (match HasSchema.decodeBinary (α := Folder) (HasSchema.encodeBinary sampleFolder) with
        | .ok f => Folder.beq f sampleFolder | .error _ => false)
    it "enforces depth, collection, and byte limits on binary decode" do
      let deep := nestArr 5
      let bs := HasSchema.encodeBinary deep
      expect ((HasSchema.decodeBinaryBounded (α := JsonVal) bs { maxDepth := 3 }) matches .error _)
      expect ((HasSchema.decodeBinaryBounded (α := JsonVal) bs { maxDepth := 16 }).toOption
        == some deep)
      let mapBs := HasSchema.encodeBinary sampleMap
      expect ((HasSchema.decodeBinaryBounded (α := JsonMap Nat) mapBs { maxCollectionLen := 2 })
        matches .error _)
      let nestBs := HasSchema.encodeBinary (nestArr 3)
      expect ((HasSchema.decodeBinaryBounded (α := JsonVal) nestBs { maxBytesLen := 2 })
        matches .error _)
    it "rejects unsorted/trailing dynamic frames and non-integer JSON numbers" do
      let raw : List UInt8 := encodeJsonValBinaryBytes (.obj [("z", .int 1), ("a", .int 2)])
      let framed := ByteArray.mk (encodeVarNat raw.length ++ raw).toArray
      expect (HasSchema.decodeBinary (α := JsonVal) framed matches .error _)
      let rawTrail : List UInt8 := encodeJsonValBinaryBytes .null ++ [0x00]
      let framedTrail := ByteArray.mk (encodeVarNat rawTrail.length ++ rawTrail).toArray
      expect (HasSchema.decodeBinary (α := JsonVal) framedTrail matches .error _)
      expect (JsonVal.ofJson (Json.num ⟨15, 1⟩) matches .error _)
    it "validates RecSchema.WF" do
      expect (folderRecSchema.WF == true)
      expect (RecSchema.any.WF == true)
      expect ((Schema.dynamic (.recDef "BoundedTree" [])).WF == false)
      expect ((RecSchema.recDef "Missing" []).WF == false)
      expect ((RecSchema.recDef "A" [("A", .ref "Ghost")]).WF == false)
      expect ((RecSchema.record [("x", .scalar .nat), ("x", .scalar .nat)]).WF == false)
      expect ((RecSchema.tagged [("t", .scalar .nat), ("t", .scalar .bool)]).WF == false)
      expect ((RecSchema.recDef "A" [("A", .scalar .nat), ("A", .scalar .bool)]).WF == false)

private def tagStyleSpec : Spec :=
  describe "JsonEncodingOptions tag styles" do
    it "round-trips adjacent, custom adjacent, external, and internal tag styles" do
      let jAdj := HasSchema.encodeJsonWith optsAdjDefault sampleEvent
      shouldBe (jAdj.getObjValAs? String "tag").toOption (some "move")
      expect ((HasSchema.decodeJsonWith optsAdjDefault jAdj).toOption == some sampleEvent)
      let jCust := HasSchema.encodeJsonWith optsAdjCustom sampleEvent
      shouldBe (jCust.getObjValAs? String "kind").toOption (some "move")
      expect (jCust.getObjVal? "data").isOk
      expect ((HasSchema.decodeJsonWith optsAdjCustom jCust).toOption == some sampleEvent)
      let jExt := HasSchema.encodeJsonWith optsExt sampleEvent
      expect (jExt.getObjVal? "move").isOk
      expect ((HasSchema.decodeJsonWith optsExt jExt).toOption == some sampleEvent)
      let jInt := HasSchema.encodeJsonWith optsInt sampleShape
      shouldBe (jInt.getObjValAs? String "type").toOption (some "rect")
      shouldBe (jInt.getObjValAs? Nat "width").toOption (some 10)
      shouldBe (jInt.getObjValAs? Nat "height").toOption (some 20)
      expect ((HasSchema.decodeJsonWith optsInt jInt).toOption == some sampleShape)

private def tagWfAndOptionSpec : Spec :=
  describe "JsonEncodingOptions WFFor and options" do
    it "enforces WFFor rules for adjacent, internal, and named records" do
      expect ((HasSchema.schema (α := Event)).WFFor optsInt == false)
      expect ((HasSchema.schema (α := Shape)).WFFor { tagStyle := .internal "radius" } == false)
      expect ((HasSchema.schema (α := Shape)).WFFor optsInt == true)
      expect ((HasSchema.schema (α := Event)).WFFor { tagStyle := .adjacent "tag" "tag" } == false)
      expect (namedInternalSchema.WFFor optsInt == true)
      let v : namedInternalSchema.Denote := .inl (7, ())
      let j := namedInternalSchema.encodeJsonWith optsInt v
      shouldBe (j.getObjValAs? String "type").toOption (some "ok")
      expect ((namedInternalSchema.decodeJsonWith optsInt j).toOption == some v)
      let badNamed := Schema.tagged (.cons "a" none
        (.named "Bad" none (.record (.cons "type" none (.scalar .nat) .nil))) .nil)
      expect (badNamed.WFFor optsInt == false)
      expect ((Schema.tagged (.cons "a" none (.dict (.scalar .nat)) .nil)).WFFor optsInt == false)
      expect ((Schema.tagged (.cons "a" none (.tagged .nil) .nil)).WFFor optsInt == false)
      expect ((Schema.tagged (.cons "a" none (.option (.scalar .nat)) .nil)).WFFor optsInt == false)
      expect ((Schema.tagged (.cons "a" none (.dynamic .any) .nil)).WFFor optsInt == false)
    it "handles nullable vs wrapped options and invalid external objects" do
      expect (HasSchema.encodeJsonWith optsInt (some "hi" : Option String) == Json.str "hi")
      let jOpt := HasSchema.encodeJsonWith optsExt (some "hi" : Option String)
      shouldBe (jOpt.getObjValAs? String "some").toOption (some "hi")
      expect ((HasSchema.decodeJsonWith optsExt jOpt).toOption == some (some "hi" : Option String))
      expect (HasSchema.encodeJsonWith optsExt (none : Option String) == Json.null)
      expect (HasSchema.decodeJsonWith optsExt (Json.mkObj []) (α := Event) matches .error _)
      let multi := Json.mkObj [("ping", Json.num 1), ("extra", Json.num 2)]
      expect (HasSchema.decodeJsonWith optsExt multi (α := Event) matches .error _)
      let sNull : Option JsonVal := some JsonVal.null
      let jNull := HasSchema.encodeJsonWith optsInt sNull
      expect ((jNull.getObjVal? "some").toOption == some Json.null)
      expect ((HasSchema.decodeJsonWith optsInt jNull).toOption == some sNull)
      expect ((HasSchema.decodeJsonWith optsInt Json.null).toOption == some (none : Option JsonVal))

/-- `LSpec` suite for `MapRecursiveWire`. -/
def spec : Spec :=
  describe "MapRecursiveWire" do
    jsonMapSpec
    recSchemaSpec
    tagStyleSpec
    tagWfAndOptionSpec

-- Unbounded `JsonVal` round-trip via `LawfulHasSchema`.
example (v : JsonVal) : HasSchema.decodeJson (HasSchema.encodeJson v) = .ok v :=
  LawfulHasSchema.decodeJson_encodeJson v

example (v : JsonVal) : HasSchema.decodeBinary (HasSchema.encodeBinary v) = .ok v :=
  LawfulHasSchema.decodeBinary_encodeBinary v

example (t : BoundedTree) : HasSchema.decodeJson (HasSchema.encodeJson t) = .ok t :=
  LawfulHasSchema.decodeJson_encodeJson t

example (t : BoundedTree) : HasSchema.decodeBinary (HasSchema.encodeBinary t) = .ok t :=
  LawfulHasSchema.decodeBinary_encodeBinary t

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

end PolyFunServer.SchemaTest.MapRecursiveWire
