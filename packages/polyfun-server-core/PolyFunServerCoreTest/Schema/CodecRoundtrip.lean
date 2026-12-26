/-
Copyright (c) 2026 polyfun-server Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PolyFunServer.Schema

/-!
# Schema and codec round-trip tests

Verifies URL percent-encoding, path-segment bijections, unpadded base64url,
canonical JSON codecs (including nested `Option (Option String)` and
`Option Unit`), refined domain types (`Fin k`, `Subtype`), and error rejection.
-/

namespace PolyFunServerCoreTest.Schema.CodecRoundtrip

open Lean
open PolyFunServer.Schema

private def expectOk {α : Type} [BEq α] : Except DecodeError α → α → Bool
  | .ok a, b    => a == b
  | .error _, _ => false

/-! ## URL percent-encoding and path-segment bijections -/

#guard expectOk (percentDecode (percentEncode "")) ""
#guard expectOk (percentDecode (percentEncode "hello-world_1.2~3")) "hello-world_1.2~3"
#guard expectOk (percentDecode (percentEncode "a/b%20c?d=e&f=g")) "a/b%20c?d=e&f=g"
#guard expectOk (percentDecode (percentEncode "café/日本語")) "café/日本語"

#guard expectOk (parsePathSegments (renderPathSegments [])) []
#guard expectOk (parsePathSegments (renderPathSegments [""])) [""]
#guard expectOk (parsePathSegments (renderPathSegments ["", ""])) ["", ""]
#guard expectOk (parsePathSegments (renderPathSegments ["v1", "a/b", "%2F", ""]))
  ["v1", "a/b", "%2F", ""]

/-! ## Unpadded base64url codec -/

private def bytesOfList (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

#guard expectOk (base64UrlDecode (base64UrlEncode (bytesOfList []))) (bytesOfList [])
#guard expectOk (base64UrlDecode (base64UrlEncode (bytesOfList [0]))) (bytesOfList [0])
#guard expectOk (base64UrlDecode (base64UrlEncode (bytesOfList [251, 255])))
  (bytesOfList [251, 255])
#guard expectOk (base64UrlDecode (base64UrlEncode (bytesOfList [1, 2, 3])))
  (bytesOfList [1, 2, 3])
#guard expectOk (base64UrlDecode (base64UrlEncode (bytesOfList [0, 63, 128, 255])))
  (bytesOfList [0, 63, 128, 255])
#guard expectOk (base64UrlDecode (base64UrlEncode (bytesOfList (List.range 32 |>.map UInt8.ofNat))))
  (bytesOfList (List.range 32 |>.map UInt8.ofNat))

-- Invalid length (1 mod 4), invalid char, and non-zero padding bits are rejected.
#guard match base64UrlDecode "A" with | .error _ => true | .ok _ => false
#guard match base64UrlDecode "AB+C" with | .error _ => true | .ok _ => false
#guard match base64UrlDecode "AB" with | .error _ => true | .ok _ => false

/-! ## JSON codecs: idiomatic `Option` and nested `Option (Option _)` / `Option Unit` -/

-- Ordinary `Option String` uses bare values and `null`.
#guard HasSchema.encodeJson (none : Option String) == Json.null
#guard HasSchema.encodeJson (some "hi" : Option String) == Json.str "hi"
#guard expectOk (HasSchema.decodeJson (α := Option String) Json.null) none
#guard expectOk (HasSchema.decodeJson (α := Option String) (Json.str "hi")) (some "hi")

-- Nested `Option (Option String)` keeps all three values distinct.
private def optOptCases : List (Option (Option String)) :=
  [none, some none, some (some ""), some (some "hi")]

#guard optOptCases.all fun x ↦ expectOk (HasSchema.decodeJson (HasSchema.encodeJson x)) x
#guard HasSchema.encodeJson (none : Option (Option String)) !=
  HasSchema.encodeJson (some none : Option (Option String))

-- `Option Unit` also distinguishes `none` from `some ()`.
#guard expectOk (HasSchema.decodeJson (α := Option Unit)
  (HasSchema.encodeJson (none : Option Unit))) none
#guard expectOk (HasSchema.decodeJson (α := Option Unit)
  (HasSchema.encodeJson (some () : Option Unit))) (some ())
#guard HasSchema.encodeJson (none : Option Unit) != HasSchema.encodeJson (some () : Option Unit)

-- Large arbitrary-precision Nat/Int round-trip cleanly with zero float loss.
private def bigNat : Nat := 123456789012345678901234567890
private def bigInt : Int := -987654321098765432109876543210
#guard expectOk (HasSchema.decodeJson (α := Nat) (HasSchema.encodeJson bigNat)) bigNat
#guard expectOk (HasSchema.decodeJson (α := Int) (HasSchema.encodeJson bigInt)) bigInt

-- Refined `Fin 3` and `PositiveCents` validate wire values.
private abbrev PositiveCents := { c : Nat // c > 0 }

#guard expectOk (HasSchema.decodeJson (α := Fin 3)
  (HasSchema.encodeJson (⟨2, by decide⟩ : Fin 3))) ⟨2, by decide⟩
#guard match HasSchema.decodeJson (α := Fin 3) (Json.num 3) with
  | .error (.invalidValue _) => true | _ => false

#guard expectOk (HasSchema.decodeJson (α := PositiveCents)
  (HasSchema.encodeJson (⟨500, by decide⟩ : PositiveCents))) ⟨500, by decide⟩
#guard match HasSchema.decodeJson (α := PositiveCents) (Json.num 0) with
  | .error (.invalidValue _) => true | _ => false

-- Compound containers (`Prod`, `Sum`, `Except`, `Array`, `List`).
private abbrev SamplePayload :=
  Except String (Array (Nat × Sum Bool (Option (Option String))))

private def sampleVal : SamplePayload :=
  .ok #[(1, .inl true), (2, .inr none), (3, .inr (some none)), (4, .inr (some (some "ok")))]

private def eqExcept {ε α : Type} [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b       => a == b
  | .error a, .error b => a == b
  | _, _               => false

private def expectOkBy {α : Type} (eq : α → α → Bool) : Except DecodeError α → α → Bool
  | .ok a, b    => eq a b
  | .error _, _ => false

#guard expectOkBy eqExcept
  (HasSchema.decodeJson (α := SamplePayload) (HasSchema.encodeJson sampleVal)) sampleVal
#guard expectOkBy eqExcept
  (HasSchema.decodeJson (α := SamplePayload)
    (HasSchema.encodeJson (Except.error "boom" : SamplePayload))) (Except.error "boom")

-- Check `LawfulHasSchema` synthesis succeeds automatically for nested refined types.
example : LawfulHasSchema SamplePayload := inferInstance
example : LawfulHasSchema PositiveCents := inferInstance
example : LawfulHasSchema (Fin 3) := inferInstance
example : LawfulHasSchema (Option (Option String)) := inferInstance
example : LawfulHasSchema (Option Unit) := inferInstance

end PolyFunServerCoreTest.Schema.CodecRoundtrip
