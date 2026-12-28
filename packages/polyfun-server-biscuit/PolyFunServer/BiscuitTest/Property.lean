import LSpec
import Plausible
import PolyFunServer.Biscuit.Http
import PolyFunServer.Auth

/-!
# Property-based tests for `PolyFunServer.Biscuit`

Exercises `Plausible.Testable.checkIO` with fixed CI seeds over `BiscuitToken` text round-trips
and bounded decoding, `httpRequestFacts` / `apiRouteFacts` verbatim emission,
`isValidPredicateName` validation, and pure Datalog rejection of URL-segment injection strings.
-/

namespace PolyFunServer.BiscuitTest.Property

open LSpec PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Api
open PolyFunServer.Biscuit
open scoped PolyFunServer.Api.Notation

open Plausible.Decorations in
private def checkPlausible (p : Prop) (seed : Nat) (numInst : Nat := 200) (maxSize : Nat := 32)
    (p' : DecorationsOf p := by mk_decorations) [Plausible.Testable p'] : AssertM Unit := do
  let cfg : Plausible.Configuration :=
    { numInst, maxSize, randomSeed := some seed, quiet := true }
  match ← Plausible.Testable.checkIO p' cfg with
  | .success _ => pure ()
  | .gaveUp n => fail s!"Plausible gave up after {n} discarded samples (seed={seed})"
  | .failure _ xs n =>
    fail (Plausible.Testable.formatFailure s!"Plausible failed (seed={seed})" xs n)

private def checkTokenCodec (bytes : List UInt8) (fuzz : String) : Bool :=
  let tok : BiscuitToken := ⟨⟨bytes.toArray⟩⟩
  let roundTrip := (BiscuitToken.ofText tok.toText).toOption == some tok
  let bounded :=
    match (TokenTextCodec.biscuitTokenBounded defaultMaxBiscuitTextBytes).ofText fuzz with
    | .error _ => true
    | .ok parsed =>
      fuzz.utf8ByteSize ≤ defaultMaxBiscuitTextBytes &&
        (BiscuitToken.ofText parsed.toText).toOption == some parsed
  roundTrip && bounded

private abbrev scopedGetEp : Endpoint Unit :=
  "vault" :> Query "v" (Option Nat) :> "entries" :> Capture "id" String :> Get PlainText

private abbrev scopedVaultApi : ApiSpec Unit Unit := .ep scopedGetEp

private def checkRequestAndRouteFacts (segs : List String) (cap : String) : Bool :=
  let req : HttpRequest HttpBody := ⟨.get, segs, [], [], .empty, none⟩
  let reqFacts := httpRequestFacts req
  let segFacts := reqFacts.filter (·.predicate == "http_segment")
  let segsOk :=
    segFacts.length == segs.length &&
      (List.zip segs segFacts).all fun (seg, fact) ↦
        match fact.args with
        | [_, .str s] => s == seg
        | _ => false
  let routeReq : HttpRequest HttpBody := ⟨.get, ["vault", "entries", cap], [], [], .empty, none⟩
  let rFacts := apiRouteFacts scopedVaultApi routeReq
  let routeOk :=
    rFacts.any (fun f ↦ f.predicate == "route_template" &&
        f.args == [.str "/vault/entries/:id"]) &&
      rFacts.any (fun f ↦ f.predicate == "resource_id" && f.args == [.str cap])
  segsOk && routeOk

private def reservedKeywords : List String :=
  ["check", "reject", "allow", "deny", "trusting", "all",
   "any", "or", "true", "false", "null", "if"]

private def checkPredicateValidation (s : String) (d : Nat) : Bool :=
  let rejectsReserved := reservedKeywords.all fun kw ↦ !isValidPredicateName kw
  let rejectsInvalid :=
    !isValidPredicateName "" &&
      !isValidPredicateName s!"{d % 10}{s}" &&
      !isValidPredicateName s!"{s};" &&
      !isValidPredicateName s!"{s}(" &&
      !isValidPredicateName s!"{s} " &&
      !isValidPredicateName s!"{s}\"" &&
      !isValidPredicateName s!"{s}-" &&
      !isValidPredicateName s!"{s}\n" &&
      !isValidPredicateName s!"{s}\x00"
  let cleaned := String.ofList (s.toList.filter fun c ↦ c.isAlphanum || c == '_')
  let acceptsValid := isValidPredicateName s!"p_{cleaned}"
  rejectsReserved && rejectsInvalid && acceptsValid

private def checkInjectionDenied {C E : Type} (pk : BiscuitPublicKeyRing) (cfg : BiscuitConfig)
    (codec : ByteCodec C E) (scopedTok : BiscuitToken) (seg : String) : Bool :=
  let rawReq : HttpRequest HttpBody := ⟨.get, ["vault", "entries", seg], [], [], .empty, none⟩
  let rawFacts := httpRequestFacts rawReq ++ apiRouteFacts scopedVaultApi rawReq
  let rawRes := verifyBiscuitWithFacts BiscuitExtern.suite pk cfg codec scopedTok rawFacts
  let rawOk := if seg == "42" then rawRes.toOption.isSome else rawRes.toOption.isNone
  let injSeg := s!"42\"); {seg}; (\""
  let injReq : HttpRequest HttpBody := ⟨.get, ["vault", "entries", injSeg], [], [], .empty, none⟩
  let injFacts := httpRequestFacts injReq ++ apiRouteFacts scopedVaultApi injReq
  let injRes := verifyBiscuitWithFacts BiscuitExtern.suite pk cfg codec scopedTok injFacts
  rawOk && injRes.toOption.isNone

/-- `LSpec` property-based test suite for `PolyFunServer.Biscuit`. -/
def spec {C E : Type} (pk : BiscuitPublicKeyRing) (cfg : BiscuitConfig) (codec : ByteCodec C E)
    (scopedTok : BiscuitToken) : Spec :=
  describe "Biscuit Properties" do
    it "round-trips BiscuitToken text and enforces bounded decoding" do
      checkPlausible
        (∀ (bytes : List UInt8) (fuzz : String), checkTokenCodec bytes fuzz = true)
        (seed := 7001) (numInst := 200) (maxSize := 48)
    it "emits verbatim httpRequestFacts segments and apiRouteFacts captures" do
      checkPlausible
        (∀ (segs : List String) (cap : String), checkRequestAndRouteFacts segs cap = true)
        (seed := 7002) (numInst := 200) (maxSize := 24)
    it "rejects keywords, leading digits, and delimiters and accepts p_<ident> names" do
      checkPlausible
        (∀ (s : String) (d : Nat), checkPredicateValidation s d = true)
        (seed := 7003) (numInst := 200) (maxSize := 32)
    it "denies arbitrary segment injection strings under a resource_id(\"42\") token" do
      checkPlausible
        (∀ seg : String, checkInjectionDenied pk cfg codec scopedTok seg = true)
        (seed := 7004) (numInst := 100) (maxSize := 32)

end PolyFunServer.BiscuitTest.Property
