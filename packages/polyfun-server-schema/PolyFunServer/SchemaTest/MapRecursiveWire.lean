import LSpec
import PolyFunServer.Schema

/-!
# Tests for `StringMap`, `WireVal`/`RecursiveSchema`, and `JsonOptions`

Covers canonical sorted string maps, recursive ADTs via
`WireCodec.ofDynamicPrism` / `LawfulWireCodec.ofDynamicPrism`, binary depth/ordering bounds, and
configurable JSON encoding options (`.adjacent`, `.external`, `.internal`, `.nullable`,
`.wrapped`).
-/

namespace PolyFunServer.SchemaTest.MapRecursiveWire

open Lean LSpec PolyFunServer.Schema

private def sampleMap : StringMap Nat :=
  (StringMap.empty.insert "zebra" 3).insert "alpha" 1 |>.insert "middle" 2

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

private def folderRecSchema : RecursiveSchema :=
  .defs "Folder"
    [ ( "Folder"
      , .record
          [ ("name", .scalar .string)
          , ("children", .array (.ref "Folder")) ] ) ]

private def Folder.toWireVal : Folder → WireVal
  | .node name children =>
    WireVal.objOfList
      [ ("children", WireVal.arr (children.map Folder.toWireVal))
      , ("name", WireVal.str name) ]

private def Folder.ofWireValRaw : Nat → WireVal.Raw → Except DecodeError Folder
  | 0, _ => .error (.parse "Folder" "nesting depth exceeded")
  | fuel + 1, .obj fields => do
    let some nameVal := fields.lookup "name" | .error (.missingField "name")
    let .str name := nameVal | .error (.parse "string" "expected folder name")
    let some kidsVal := fields.lookup "children" | .error (.missingField "children")
    let .arr xs := kidsVal | .error (.parse "array" "expected children array")
    pure (.node name (← xs.mapM (Folder.ofWireValRaw fuel)))
  | _ + 1, _ => .error (.parse "Folder" "expected object")

private def Folder.ofWireVal (v : WireVal) : Except DecodeError Folder :=
  Folder.ofWireValRaw 64 v.val

private def sampleFolder : Folder :=
  .node "root" [ .node "docs" [.node "specs" []], .node "bin" [] ]

private instance : WireCodec Folder :=
  WireCodec.ofDynamicPrism folderRecSchema Folder.toWireVal Folder.ofWireVal

private def nestArr : Nat → WireVal
  | 0 => WireVal.int 1
  | n + 1 => WireVal.arr [nestArr n]

private structure BoundedTree where
  val : WireVal
  deriving DecidableEq

private def boundedTreeSchema : RecursiveSchema :=
  .defs "BoundedTree" [("BoundedTree", .any)]

private local instance : WireCodec BoundedTree :=
  WireCodec.ofDynamicPrism boundedTreeSchema BoundedTree.val (fun v ↦ .ok ⟨v⟩)

private local instance : LawfulWireCodec BoundedTree :=
  LawfulWireCodec.ofDynamicPrism boundedTreeSchema (by decide) BoundedTree.val (fun v ↦ .ok ⟨v⟩)
    (fun _ ↦ rfl)

private structure PointRec where
  x : Int
  y : Int
  deriving DecidableEq, Wire

private inductive Event where
  | ping (seq : Nat)
  | move (pos : PointRec)
  deriving DecidableEq, Wire

private structure CircleData where
  radius : Nat
  deriving DecidableEq, Wire

private structure RectData where
  width : Nat
  height : Nat
  deriving DecidableEq, Wire

private inductive Shape where
  | circle (data : CircleData)
  | rect (data : RectData)
  deriving DecidableEq, Wire

private def optsAdjDefault : JsonOptions := { tagStyle := .adjacent }
private def optsAdjCustom : JsonOptions :=
  { tagStyle := .adjacent "kind" "data", optionStyle := .wrapped }
private def optsExt : JsonOptions :=
  { tagStyle := .external, optionStyle := .wrapped }
private def optsInt : JsonOptions :=
  { tagStyle := .internal "type", optionStyle := .nullable }

private def sampleShape : Shape := .rect { width := 10, height := 20 }
private def sampleEvent : Event := .move { x := -3, y := 7 }

private def namedInternalSchema : Schema :=
  .tagged <|
    .cons "ok" none (.named "OkRec" (.record (.cons "id" none (.scalar .nat) .nil))) .nil

private def stringMapSpec : Spec :=
  describe "StringMap" do
    it "keeps entries sorted and rejects unsorted/duplicate inputs" do
      shouldBe sampleMap.toList [("alpha", 1), ("middle", 2), ("zebra", 3)]
      shouldBe (sampleMap.get? "alpha") (some 1)
      shouldBe (sampleMap.get? "missing") none
      shouldBe ((sampleMap.insert "alpha" 99).get? "alpha") (some 99)
      shouldBe (sampleMap.insert "alpha" 99).toList.length 3
      expect (StringMap.ofSorted? [("b", 1), ("a", 2)]).isNone
      expect (StringMap.ofSorted? [("a", 1), ("a", 2)]).isNone
      expect (StringMap.ofSorted? [("a", 1), ("b", 2)]).isSome
    it "round-trips JSON and binary encodings" do
      expect ((WireCodec.decodeJson (α := StringMap Nat)
        (WireCodec.encodeJson sampleMap)).toOption == some sampleMap)
      expect ((WireCodec.decodeBinary (α := StringMap Nat)
        (WireCodec.encodeBinary sampleMap)).toOption == some sampleMap)
    it "rejects unsorted and duplicate binary .dict payloads" do
      let badDictBytes : ByteArray := ByteArray.mk <| (
        encodeVarNat 2 ++
        Scalar.encodeBinaryBytes .string "b" ++ Scalar.encodeBinaryBytes .nat 1 ++
        Scalar.encodeBinaryBytes .string "a" ++ Scalar.encodeBinaryBytes .nat 2).toArray
      expect (WireCodec.decodeBinary (α := StringMap Nat) badDictBytes matches .error _)
      let dupDictBytes : ByteArray := ByteArray.mk <| (
        encodeVarNat 2 ++
        Scalar.encodeBinaryBytes .string "a" ++ Scalar.encodeBinaryBytes .nat 1 ++
        Scalar.encodeBinaryBytes .string "a" ++ Scalar.encodeBinaryBytes .nat 2).toArray
      expect (WireCodec.decodeBinary (α := StringMap Nat) dupDictBytes matches .error _)

private def recSchemaSpec : Spec :=
  describe "RecursiveSchema and WireVal bounds" do
    it "round-trips recursive Folder via JSON and binary" do
      expect (match WireCodec.decodeJson (α := Folder) (WireCodec.encodeJson sampleFolder) with
        | .ok f => Folder.beq f sampleFolder | .error _ => false)
      expect (match WireCodec.decodeBinary (α := Folder) (WireCodec.encodeBinary sampleFolder) with
        | .ok f => Folder.beq f sampleFolder | .error _ => false)
    it "enforces depth, collection, and byte limits on binary decode" do
      let deep := nestArr 5
      let bs := WireCodec.encodeBinary deep
      expect ((WireCodec.decodeBinaryBounded (α := WireVal) bs { maxDepth := 3 }) matches .error _)
      expect ((WireCodec.decodeBinaryBounded (α := WireVal) bs { maxDepth := 16 }).toOption
        == some deep)
      let mapBs := WireCodec.encodeBinary sampleMap
      expect ((WireCodec.decodeBinaryBounded (α := StringMap Nat) mapBs { maxCollectionSize := 2 })
        matches .error _)
      let nestBs := WireCodec.encodeBinary (nestArr 3)
      expect ((WireCodec.decodeBinaryBounded (α := WireVal) nestBs { maxBlobBytes := 2 })
        matches .error _)
    it "rejects unsorted/trailing dynamic frames and non-integer JSON numbers" do
      let raw : List UInt8 := WireVal.Raw.encodeBinaryBytes (.obj [("z", .int 1), ("a", .int 2)])
      let framed := ByteArray.mk (encodeVarNat raw.length ++ raw).toArray
      expect (WireCodec.decodeBinary (α := WireVal) framed matches .error _)
      let rawTrail : List UInt8 := WireVal.Raw.encodeBinaryBytes .null ++ [0x00]
      let framedTrail := ByteArray.mk (encodeVarNat rawTrail.length ++ rawTrail).toArray
      expect (WireCodec.decodeBinary (α := WireVal) framedTrail matches .error _)
      expect (WireVal.ofJson (Json.num ⟨15, 1⟩) matches .error _)
    it "validates RecursiveSchema.isWF" do
      expect (folderRecSchema.isWF == true)
      expect (RecursiveSchema.any.isWF == true)
      expect ((Schema.dynamic (.defs "BoundedTree" [])).isWF == false)
      expect ((RecursiveSchema.defs "Missing" []).isWF == false)
      expect ((RecursiveSchema.defs "A" [("A", .ref "Ghost")]).isWF == false)
      expect ((RecursiveSchema.record [("x", .scalar .nat), ("x", .scalar .nat)]).isWF == false)
      expect ((RecursiveSchema.tagged [("t", .scalar .nat), ("t", .scalar .bool)]).isWF == false)
      expect ((RecursiveSchema.defs "A" [("A", .scalar .nat), ("A", .scalar .bool)]).isWF == false)

private def tagStyleSpec : Spec :=
  describe "JsonOptions tag styles" do
    it "round-trips adjacent, custom adjacent, external, and internal tag styles" do
      let jAdj := WireCodec.encodeJsonWith optsAdjDefault sampleEvent
      shouldBe (jAdj.getObjValAs? String "tag").toOption (some "move")
      expect ((WireCodec.decodeJsonWith optsAdjDefault jAdj).toOption == some sampleEvent)
      let jCust := WireCodec.encodeJsonWith optsAdjCustom sampleEvent
      shouldBe (jCust.getObjValAs? String "kind").toOption (some "move")
      expect (jCust.getObjVal? "data").isOk
      expect ((WireCodec.decodeJsonWith optsAdjCustom jCust).toOption == some sampleEvent)
      let jExt := WireCodec.encodeJsonWith optsExt sampleEvent
      expect (jExt.getObjVal? "move").isOk
      expect ((WireCodec.decodeJsonWith optsExt jExt).toOption == some sampleEvent)
      let jInt := WireCodec.encodeJsonWith optsInt sampleShape
      shouldBe (jInt.getObjValAs? String "type").toOption (some "rect")
      shouldBe (jInt.getObjValAs? Nat "width").toOption (some 10)
      shouldBe (jInt.getObjValAs? Nat "height").toOption (some 20)
      expect ((WireCodec.decodeJsonWith optsInt jInt).toOption == some sampleShape)

private def tagWfAndOptionSpec : Spec :=
  describe "JsonOptions isWFFor and options" do
    it "enforces isWFFor rules for adjacent, internal, and named records" do
      expect ((WireCodec.schema (α := Event)).isWFFor optsInt == false)
      expect ((WireCodec.schema (α := Shape)).isWFFor { tagStyle := .internal "radius" } == false)
      expect ((WireCodec.schema (α := Shape)).isWFFor optsInt == true)
      expect ((WireCodec.schema (α := Event)).isWFFor { tagStyle := .adjacent "tag" "tag" }
        == false)
      expect (namedInternalSchema.isWFFor optsInt == true)
      let v : namedInternalSchema.Denote := .inl (7, ())
      let j := namedInternalSchema.encodeJsonWith optsInt v
      shouldBe (j.getObjValAs? String "type").toOption (some "ok")
      expect ((namedInternalSchema.decodeJsonWith optsInt j).toOption == some v)
      let badNamed := Schema.tagged (.cons "a" none
        (.named "Bad" (.record (.cons "type" none (.scalar .nat) .nil))) .nil)
      expect (badNamed.isWFFor optsInt == false)
      expect ((Schema.tagged (.cons "a" none (.dict (.scalar .nat)) .nil)).isWFFor optsInt == false)
      expect ((Schema.tagged (.cons "a" none (.tagged .nil) .nil)).isWFFor optsInt == false)
      expect ((Schema.tagged (.cons "a" none (.option (.scalar .nat)) .nil)).isWFFor optsInt
        == false)
      expect ((Schema.tagged (.cons "a" none (.dynamic .any) .nil)).isWFFor optsInt == false)
    it "handles nullable vs wrapped options and invalid external objects" do
      expect (WireCodec.encodeJsonWith optsInt (some "hi" : Option String) == Json.str "hi")
      let jOpt := WireCodec.encodeJsonWith optsExt (some "hi" : Option String)
      shouldBe (jOpt.getObjValAs? String "some").toOption (some "hi")
      expect ((WireCodec.decodeJsonWith optsExt jOpt).toOption == some (some "hi" : Option String))
      expect (WireCodec.encodeJsonWith optsExt (none : Option String) == Json.null)
      expect (WireCodec.decodeJsonWith optsExt (Json.mkObj []) (α := Event) matches .error _)
      let multi := Json.mkObj [("ping", Json.num 1), ("extra", Json.num 2)]
      expect (WireCodec.decodeJsonWith optsExt multi (α := Event) matches .error _)
      let sNull : Option WireVal := some WireVal.null
      let jNull := WireCodec.encodeJsonWith optsInt sNull
      expect ((jNull.getObjVal? "some").toOption == some Json.null)
      expect ((WireCodec.decodeJsonWith optsInt jNull).toOption == some sNull)
      expect ((WireCodec.decodeJsonWith optsInt Json.null).toOption == some (none : Option WireVal))

/-- `LSpec` suite for `MapRecursiveWire`. -/
def spec : Spec :=
  describe "MapRecursiveWire" do
    stringMapSpec
    recSchemaSpec
    tagStyleSpec
    tagWfAndOptionSpec

-- Unbounded `WireVal` round-trip via `LawfulWireCodec`.
example (v : WireVal) : WireCodec.decodeJson (WireCodec.encodeJson v) = .ok v :=
  LawfulWireCodec.decodeJson_encodeJson v

example (v : WireVal) : WireCodec.decodeBinary (WireCodec.encodeBinary v) = .ok v :=
  LawfulWireCodec.decodeBinary_encodeBinary v

example (t : BoundedTree) : WireCodec.decodeJson (WireCodec.encodeJson t) = .ok t :=
  LawfulWireCodec.decodeJson_encodeJson t

example (t : BoundedTree) : WireCodec.decodeBinary (WireCodec.encodeBinary t) = .ok t :=
  LawfulWireCodec.decodeBinary_encodeBinary t

-- Kernel-verified `LawfulWireCodec.decodeJsonWith_encodeJsonWith` instantiation.
example (s : Shape) :
    WireCodec.decodeJsonWith optsInt (WireCodec.encodeJsonWith optsInt s) = .ok s :=
  LawfulWireCodec.decodeJsonWith_encodeJsonWith optsInt (by decide) s

example (e : Event) :
    WireCodec.decodeJsonWith optsExt (WireCodec.encodeJsonWith optsExt e) = .ok e :=
  LawfulWireCodec.decodeJsonWith_encodeJsonWith optsExt (by decide) e

example (e : Event) :
    WireCodec.decodeJsonWith optsAdjCustom (WireCodec.encodeJsonWith optsAdjCustom e) = .ok e :=
  LawfulWireCodec.decodeJsonWith_encodeJsonWith optsAdjCustom (by decide) e

end PolyFunServer.SchemaTest.MapRecursiveWire
