import LSpec
import Plausible
import PolyFunServer.Api
import PolyFunServer.Api.Introspect
import PolyFunServer.ApiTest.TrieRouter

/-!
# Property-based tests for `PolyFunServer.Api`

Exercises `Plausible.Testable.checkIO` with fixed CI seeds over:
* `SetCookie` round-trips and arbitrary-string header fuzzing.
* `UrlEncodedForm` and `MultipartForm` round-trips and arbitrary-byte fuzzing.
* Content-negotiation (`parseQuality?`, `parseMediaRange?`, `negotiateMediaType`) fuzzing.
* RFC 6901 / URI-fragment escaping (`escapeJsonPointerUri`).
* `RouteTrie` vs linear `matchRequestAt` parity across `richApi`, `overlapApi`, and `doorApi`.
-/

namespace PolyFunServer.ApiTest.Property

open LSpec PolyFunServer.Schema PolyFunServer.Api
open PolyFunServer.ApiTest.TrieRouter
  (richApi richTrie overlapApi overlapTrie doorApi doorTrie DoorState checkParity)

open Plausible.Decorations in
private def checkPlausible (p : Prop) (seed : Nat) (numInst : Nat := 150) (maxSize : Nat := 32)
    (p' : DecorationsOf p := by mk_decorations) [Plausible.Testable p'] : AssertM Unit := do
  let cfg : Plausible.Configuration :=
    { numInst, maxSize, randomSeed := some seed, quiet := true }
  match ← Plausible.Testable.checkIO p' cfg with
  | .success _ => pure ()
  | .gaveUp n => fail s!"Plausible gave up after {n} discarded samples (seed={seed})"
  | .failure _ xs n =>
    fail (Plausible.Testable.formatFailure s!"Plausible failed (seed={seed})" xs n)

private def safeAttrOf (raw : String) : String :=
  String.ofList (raw.toList.filter fun c ↦ c.toNat ≥ 0x20 && c.toNat < 0x7f && c != ';')

private def safeCookieNameOf (xs : List Nat) : String :=
  let pool : List Char := ['a', 'z', '0', '-', '_', '.', 'A']
  match xs with
  | [] => "sid"
  | _ => String.ofList (xs.map fun i ↦ pool.getD (i % pool.length) 'a')

private def sameSiteOf (n : Nat) : Option SameSite :=
  match n % 4 with
  | 0 => none
  | 1 => some .strict
  | 2 => some .lax
  | _ => some .none

private def buildMethod (n : Nat) : Std.Http.Method :=
  match n % 6 with
  | 0 => .get
  | 1 => .post
  | 2 => .put
  | 3 => .delete
  | 4 => .patch
  | _ => .options

private def buildPathSeg (n : Nat) (raw : String) : String :=
  match n % 12 with
  | 0 => "health"
  | 1 => "version"
  | 2 => "api"
  | 3 => "v1"
  | 4 => "v2"
  | 5 => "users"
  | 6 => "items"
  | 7 => "profile"
  | 8 => "roles"
  | 9 => "root"
  | 10 => "42"
  | _ => raw

private def buildBody (n : Nat) (s : String) : HttpBody :=
  match n % 3 with
  | 0 => .empty
  | 1 => .json (.str s)
  | _ => .raw "text/plain" s.toUTF8

private def buildQuery (n : Nat) (s : String) : List (String × Option String) :=
  match n % 3 with
  | 0 => []
  | 1 => [("q", some s)]
  | _ => [("active", some "true")]

private def checkSetCookieRt (nameIdx : List Nat) (val path dom : String) (age : Option Int)
    (ho sec : Bool) (ss : Nat) : Bool :=
  let p := safeAttrOf path
  let d := safeAttrOf dom
  let sc : SetCookie :=
    { name := safeCookieNameOf nameIdx
      value := val
      attrs :=
        { path := if p.isEmpty then none else some p
          domain := if d.isEmpty then none else some d
          maxAge := age
          httpOnly := ho
          secure := sec
          sameSite := sameSiteOf ss } }
  if !validCookieAttrValue p || !validCookieAttrValue d then
    (sc.encodeHeader?).toOption.isNone
  else
    match sc.encodeHeader? with
    | .error _ => false
    | .ok hdr => (SetCookie.decodeHeader hdr).toOption == some sc

private def checkCookieFuzz (raw : String) : Bool :=
  let pairOk :=
    match parseCookiePair? raw with
    | none => true
    | some (k, _) => validCookieName k
  let hdrOk := (parseCookieHeader raw).all fun (k, _) ↦ validCookieName k
  let setOk :=
    match SetCookie.decodeHeader raw with
    | .error _ => true
    | .ok sc => validCookieName sc.name
  pairOk && hdrOk && setOk

private def cookiePropSpec : Spec :=
  describe "Cookie properties" do
    it "rejects leading and trailing whitespace in SetCookie attributes" do
      let badPath : SetCookie := { name := "sid", value := "v", attrs := { path := some " /app" } }
      let badDom : SetCookie :=
        { name := "sid", value := "v", attrs := { domain := some "a.com " } }
      let okPath : SetCookie := { name := "sid", value := "v", attrs := { path := some "/a b" } }
      shouldBe badPath.encodeHeader?.toOption none
      shouldBe badDom.encodeHeader?.toOption none
      match okPath.encodeHeader? with
      | .ok hdr => shouldBe (SetCookie.decodeHeader hdr).toOption (some okPath)
      | .error e => fail s!"unexpected encodeHeader? error: {repr e}"
    it "round-trips valid SetCookie headers" do
      checkPlausible
        (∀ (nameIdx : List Nat) (val path dom : String) (age : Option Int)
            (ho sec : Bool) (ss : Nat),
          checkSetCookieRt nameIdx val path dom age ho sec ss = true)
        (seed := 3001) (numInst := 150) (maxSize := 24)
    it "ensures parsed cookie names always satisfy validCookieName" do
      checkPlausible
        (∀ raw : String, checkCookieFuzz raw = true)
        (seed := 3002) (numInst := 200) (maxSize := 48)

private def checkFormFuzz (raw : List UInt8) : Bool :=
  match decodeFormUrlEncoded ⟨raw.toArray⟩ with
  | .error _ => true
  | .ok f => (decodeFormUrlEncoded (encodeFormUrlEncoded f)).toOption == some f

private def checkMultipartFuzz (ct : String) (raw : List UInt8) : Bool :=
  let mpOk :=
    match decodeMultipart ct ⟨raw.toArray⟩ with
    | .error _ => true
    | .ok form =>
      let (ct', body') := encodeMultipart form
      (decodeMultipart ct' body').toOption == some form
  let bdOk :=
    match extractMultipartBoundary ct with
    | none => true
    | some b => !b.isEmpty
  let uqOk :=
    match unquoteHttpString? ct with
    | none => true
    | some s => s.length ≤ ct.length
  mpOk && bdOk && uqOk

private def formPropSpec : Spec :=
  describe "Form and multipart properties" do
    it "round-trips UrlEncodedForm values and any accepted decoded form" do
      checkPlausible
        (∀ (pairs : List (String × String)) (raw : List UInt8),
          let f : UrlEncodedForm := ⟨pairs⟩
          let okRt := (decodeFormUrlEncoded (encodeFormUrlEncoded f)).toOption == some f
          okRt && checkFormFuzz raw = true)
        (seed := 3003) (numInst := 150) (maxSize := 24)
    it "round-trips MultipartForm values" do
      checkPlausible
        (∀ (parts : List (String × Option String × Option String × List UInt8)),
          let mkPart (t : String × Option String × Option String × List UInt8) : MultipartPart :=
            { name := safeAttrOf t.1
              filename := t.2.1.map safeAttrOf
              contentType := t.2.2.1.map (fun s ↦
                trimAsciiWs <| String.ofList
                  (s.toList.filter fun c ↦ c.toNat ≥ 0x20 && c.toNat < 0x7f))
              body := ⟨t.2.2.2.toArray⟩ }
          let form : MultipartForm := ⟨parts.map mkPart⟩
          let (ct, body) := encodeMultipart form
          (decodeMultipart ct body).toOption == some form)
        (seed := 3004) (numInst := 120) (maxSize := 12)
    it "enforces postconditions on decoded multipart, boundaries, and quoted strings" do
      checkPlausible
        (∀ (ct : String) (raw : List UInt8), checkMultipartFuzz ct raw = true)
        (seed := 3005) (numInst := 200) (maxSize := 40)

private def checkNegAndPointer (raw : String) : Bool :=
  let offered := ["application/json", "text/plain"]
  let qOk :=
    match parseQuality? raw with
    | none => true
    | some q => q ≤ 1000
  let mrOk :=
    match parseMediaRange? raw with
    | none => true
    | some mr => mr.quality ≤ 1000 && !mr.mainType.isEmpty && !mr.subType.isEmpty
  let negOk :=
    match negotiateMediaType (some raw) offered with
    | none => true
    | some m => offered.contains m
  let esc := escapeJsonPointerUri raw
  let noBadChars := esc.toList.all fun c ↦
    c != '/' && c != '#' && c != '?' && c != ' ' && c.toNat < 0x7f
  qOk && mrOk && negOk && noBadChars

private def pad3 (n : Nat) : String :=
  if n < 10 then s!"00{n}"
  else if n < 100 then s!"0{n}"
  else toString n

private def checkQWeightPref (preferFirst : Bool) (rawLow : Nat) : Bool :=
  let low := rawLow % 1000
  let offered := ["application/json", "text/plain"]
  let (hi, lo) := if preferFirst then ("application/json", "text/plain")
    else ("text/plain", "application/json")
  let hdr := s!"{lo};q=0.{pad3 low}, {hi};q=1.0"
  negotiateMediaType (some hdr) offered == some hi

private def negAndPointerPropSpec : Spec :=
  describe "Content negotiation and JSON-Pointer escaping" do
    it "bounds qvalues/media ranges, returns offered types, and escapes pointers" do
      checkPlausible
        (∀ raw : String, checkNegAndPointer raw = true)
        (seed := 3006) (numInst := 200) (maxSize := 40)
    it "prefers higher q-weight across generated permille weights" do
      checkPlausible
        (∀ (preferFirst : Bool) (rawLow : Nat), checkQWeightPref preferFirst rawLow = true)
        (seed := 3007) (numInst := 150) (maxSize := 40)

private def trieParityPropSpec : Spec :=
  describe "RouteTrie vs linear routing parity" do
    it "agrees on richApi and overlapApi for generated requests" do
      checkPlausible
        (∀ (m : Nat) (segs : List (Nat × String)) (qTag : Nat) (qVal : String)
            (bTag : Nat) (bVal : String),
          let req : HttpRequest HttpBody :=
            ⟨buildMethod m, segs.map (fun (k, s) ↦ buildPathSeg k s),
              buildQuery qTag qVal, [], buildBody bTag bVal, none⟩
          checkParity richApi richTrie PUnit.unit req &&
            checkParity overlapApi overlapTrie PUnit.unit req = true)
        (seed := 3008) (numInst := 200) (maxSize := 10)
    it "agrees on doorApi across states and methods" do
      checkPlausible
        (∀ (stFlag : Bool) (m : Nat) (segTag : Nat) (extra : String),
          let segs := match segTag % 4 with
            | 0 => ["door", "unlock"]
            | 1 => ["door", "lock"]
            | 2 => ["door", "peek"]
            | _ => ["door", extra]
          let st : DoorState := if stFlag then .open else .locked
          let req : HttpRequest HttpBody := ⟨buildMethod m, segs, [], [], .empty, none⟩
          checkParity doorApi doorTrie st req = true)
        (seed := 3009) (numInst := 150) (maxSize := 12)

/-- `LSpec` property-based test suite for `PolyFunServer.Api`. -/
def spec : Spec :=
  describe "Api Properties" do
    cookiePropSpec
    formPropSpec
    negAndPointerPropSpec
    trieParityPropSpec

end PolyFunServer.ApiTest.Property
