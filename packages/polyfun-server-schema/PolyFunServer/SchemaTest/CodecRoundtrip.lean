import LSpec
import PolyFunServer.Schema

/-!
# Schema and codec round-trip tests

Verifies URL percent-encoding (RFC 3986 vectors and unescaped non-ASCII UTF-8), path-segment
bijections, unpadded base64url (RFC 4648 §5 vectors and rejection of padding/invalid inputs),
canonical JSON codecs (including nested `Option`), `ofRetraction` / `ofPrism` domain newtypes,
`USize`, `Except Empty String`, refined domain types (`Fin k`, `Subtype`), and error rejection.
-/

namespace PolyFunServer.SchemaTest.CodecRoundtrip

open Lean LSpec
open PolyFunServer.Schema
open scoped PolyFunServer.Schema.ExceptSchema

private def isOkEq {α : Type} [BEq α] : Except DecodeError α → α → Bool
  | .ok a, b    => a == b
  | .error _, _ => false

private def eqExcept {ε α : Type} [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b       => a == b
  | .error a, .error b => a == b
  | _, _               => false

private def isOkBy {α : Type} (eq : α → α → Bool) : Except DecodeError α → α → Bool
  | .ok a, b    => eq a b
  | .error _, _ => false

private def bytesOfList (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

private def percentAndPathSpec : Spec :=
  describe "RFC 3986 percent-encoding and path segments" do
    it "encodes RFC 3986 unreserved, reserved, and UTF-8 vectors" do
      let unres := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-._~"
      shouldBe (percentEncode unres) unres
      shouldBe (percentEncode "a/b c?d=e&f=g") "a%2Fb%20c%3Fd%3De%26f%3Dg"
      shouldBe (percentEncode "café") "caf%C3%A9"
      expect (isOkEq (percentDecode "") "")
      expect (isOkEq (percentDecode (percentEncode unres)) unres)
      expect (isOkEq (percentDecode (percentEncode "a/b%20c?d=e&f=g")) "a/b%20c?d=e&f=g")
      expect (isOkEq (percentDecode (percentEncode "café/日本語")) "café/日本語")
      expect (isOkEq (percentDecode "café%20日本語") "café 日本語")
    it "rejects malformed percent escapes" do
      expect (percentDecode "%" matches .error _)
      expect (percentDecode "%2" matches .error _)
      expect (percentDecode "%ZZ" matches .error _)
      expect (percentDecode "%C3%28" matches .error _)
    it "round-trips path segment lists" do
      expect (isOkEq (parsePathSegments (renderPathSegments [])) [])
      expect (isOkEq (parsePathSegments (renderPathSegments [""])) [""])
      expect (isOkEq (parsePathSegments (renderPathSegments ["", ""])) ["", ""])
      let segs := ["v1", "a/b", "%2F", ""]
      expect (isOkEq (parsePathSegments (renderPathSegments segs)) segs)

private def base64UrlSpec : Spec :=
  describe "RFC 4648 section 5 base64url" do
    it "matches RFC 4648 test vectors (unpadded)" do
      let cases : List (String × String) :=
        [ ("", ""), ("f", "Zg"), ("fo", "Zm8"), ("foo", "Zm9v")
        , ("foob", "Zm9vYg"), ("fooba", "Zm9vYmE"), ("foobar", "Zm9vYmFy") ]
      for (plain, enc) in cases do
        shouldBe (base64UrlEncode plain.toUTF8) enc
        expect (isOkEq (base64UrlDecode enc) plain.toUTF8)
      shouldBe (base64UrlEncode (bytesOfList [0xfb, 0xff, 0xfe])) "-__-"
    it "round-trips binary byte arrays" do
      let inputs :=
        [ [], [0], [251, 255], [1, 2, 3], [0, 63, 128, 255]
        , List.range 32 |>.map UInt8.ofNat
        , List.range 100 |>.map UInt8.ofNat ]
      for xs in inputs do
        let bs := bytesOfList xs
        expect (isOkEq (base64UrlDecode (base64UrlEncode bs)) bs)
    it "rejects invalid length, standard alphabet, padding, and non-zero pad bits" do
      for bad in ["A", "AB+C", "AB/C", "Zg==", "AB"] do
        expect (base64UrlDecode bad matches .error _)

private abbrev PositiveCents := { c : Nat // c > 0 }

/-- Sample natural-backed identifier newtype. -/
structure UserId where
  /-- Raw numeric identifier. -/
  raw : Nat
  deriving DecidableEq, Repr, BEq

instance : HasAtom UserId := HasAtom.ofRetraction UserId.raw UserId.mk
instance : LawfulHasAtom UserId := LawfulHasAtom.ofRetraction UserId.raw UserId.mk fun _ ↦ rfl

/-- Sample validated non-empty string newtype. -/
structure NonEmptyName where
  /-- Wrapped non-empty string value. -/
  val : String
  deriving DecidableEq, Repr, BEq

instance : HasSchema NonEmptyName :=
  HasSchema.ofPrism NonEmptyName.val fun s ↦
    if s.isEmpty then .error (.invalidValue "empty name") else .ok ⟨s⟩

private abbrev SamplePayload :=
  Except String (Array (Nat × Sum Bool (Option (Option String))))

private def eqExceptEmpty (a b : Except Empty String) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | .error e, _  => nomatch e

private def optionNumericSpec : Spec :=
  describe "JSON Option and numeric codecs" do
    it "encodes Option and nested Option distinctly" do
      expect (HasSchema.encodeJson (none : Option String) == Json.null)
      expect (HasSchema.encodeJson (some "hi" : Option String) == Json.str "hi")
      expect (isOkEq (HasSchema.decodeJson (α := Option String) Json.null) none)
      expect (isOkEq (HasSchema.decodeJson (α := Option String) (Json.str "hi")) (some "hi"))
      let optOptCases : List (Option (Option String)) :=
        [none, some none, some (some ""), some (some "hi")]
      for x in optOptCases do
        expect (isOkEq (HasSchema.decodeJson (HasSchema.encodeJson x)) x)
      expect (HasSchema.encodeJson (none : Option (Option String)) !=
        HasSchema.encodeJson (some none : Option (Option String)))
      expect (isOkEq (HasSchema.decodeJson (α := Option Unit)
        (HasSchema.encodeJson (none : Option Unit))) none)
      expect (isOkEq (HasSchema.decodeJson (α := Option Unit)
        (HasSchema.encodeJson (some () : Option Unit))) (some ()))
      expect (HasSchema.encodeJson (none : Option Unit) !=
        HasSchema.encodeJson (some () : Option Unit))
    it "round-trips arbitrary-precision Nat/Int and USize" do
      let bigNat : Nat := 123456789012345678901234567890
      let bigInt : Int := -987654321098765432109876543210
      expect (isOkEq (HasSchema.decodeJson (α := Nat) (HasSchema.encodeJson bigNat)) bigNat)
      expect (isOkEq (HasSchema.decodeJson (α := Int) (HasSchema.encodeJson bigInt)) bigInt)
      expect (isOkEq (HasAtom.decodeText (α := USize) (HasAtom.encodeText (12345 : USize))) 12345)

private def newtypeCompoundSpec : Spec :=
  describe "JSON newtype, refined, and compound codecs" do
    it "round-trips and validates newtypes and refined types" do
      expect (isOkEq (HasAtom.decodeText (α := UserId) (HasAtom.encodeText (⟨42⟩ : UserId))) ⟨42⟩)
      expect (isOkEq (HasSchema.decodeJson (α := NonEmptyName)
        (HasSchema.encodeJson (⟨"alice"⟩ : NonEmptyName))) ⟨"alice"⟩)
      expect (HasSchema.decodeJson (α := NonEmptyName) (Json.str "") matches
        .error (.invalidValue _))
      expect (isOkEq (HasSchema.decodeJson (α := Fin 3)
        (HasSchema.encodeJson (⟨2, by decide⟩ : Fin 3))) ⟨2, by decide⟩)
      expect (HasSchema.decodeJson (α := Fin 3) (Json.num 3) matches .error (.invalidValue _))
      expect (isOkEq (HasSchema.decodeJson (α := PositiveCents)
        (HasSchema.encodeJson (⟨500, by decide⟩ : PositiveCents))) ⟨500, by decide⟩)
      expect (HasSchema.decodeJson (α := PositiveCents) (Json.num 0) matches
        .error (.invalidValue _))
    it "round-trips compound Except/Array/Prod/Sum payloads" do
      let sampleVal : SamplePayload :=
        .ok #[(1, .inl true), (2, .inr none), (3, .inr (some none)), (4, .inr (some (some "ok")))]
      expect (isOkBy eqExcept
        (HasSchema.decodeJson (α := SamplePayload) (HasSchema.encodeJson sampleVal)) sampleVal)
      expect (isOkBy eqExcept
        (HasSchema.decodeJson (α := SamplePayload)
          (HasSchema.encodeJson (Except.error "boom" : SamplePayload))) (Except.error "boom"))
      expect (isOkBy eqExceptEmpty
        (HasSchema.decodeJson (α := Except Empty String)
          (HasSchema.encodeJson (Except.ok "pure" : Except Empty String))) (Except.ok "pure"))

/-- `LSpec` suite for `CodecRoundtrip`. -/
def spec : Spec :=
  describe "CodecRoundtrip" do
    percentAndPathSpec
    base64UrlSpec
    optionNumericSpec
    newtypeCompoundSpec

-- Check `LawfulHasSchema` synthesis succeeds automatically for nested and empty types.
example : LawfulHasSchema SamplePayload := inferInstance
example : LawfulHasSchema PositiveCents := inferInstance
example : LawfulHasSchema (Fin 3) := inferInstance
example : LawfulHasSchema (Option (Option String)) := inferInstance
example : LawfulHasSchema (Option Unit) := inferInstance
example : LawfulHasSchema (Except Empty String) := inferInstance
example : LawfulHasSchema USize := inferInstance

end PolyFunServer.SchemaTest.CodecRoundtrip
