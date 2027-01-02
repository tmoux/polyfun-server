import LSpec
import Plausible
import PolyFunServer.Http

/-!
# Property-based tests for `PolyFunServer.Http`

Exercises `Plausible.Testable.checkIO` with fixed CI seeds over IPv4/IPv6 parsing and
`extractTrustedClientIp`, `SseEvent.encode` framing and control-character sanitization,
`CorsConfig.resolveOrigin` and `appendVaryHeader`, and `acceptsEncoding` `q=0` precedence.
-/

namespace PolyFunServer.HttpTest.Property

open LSpec PolyFunServer.Api PolyFunServer.Http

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

private def hexDigit (n : Nat) : Char :=
  let v := n % 16
  if v < 10 then Char.ofNat ('0'.toNat + v) else Char.ofNat ('a'.toNat + (v - 10))

private def toHex4 (v : Nat) : String :=
  let n := v % 65536
  String.ofList [hexDigit (n / 4096), hexDigit (n / 256), hexDigit (n / 16), hexDigit n]

private def mkIpv4 (a b c d : Nat) : String :=
  s!"{a % 256}.{b % 256}.{c % 256}.{d % 256}"

private def mkIpv6 (h0 h1 : Nat) : String :=
  s!"{toHex4 h0}:{toHex4 h1}:{toHex4 (h0 + 17)}:{toHex4 (h1 + 31)}:0000:0000:0000:0001"

private def checkIpRoundTrip (seedA seedB portRaw : Nat) : Bool :=
  let a := seedA % 256
  let b := (seedA / 256) % 256
  let c := seedB % 256
  let d := (seedB / 256) % 256
  let port := portRaw % 65536
  let v4 := mkIpv4 a b c d
  let v6 := mkIpv6 seedA seedB
  let v4Port := s!"{v4}:{port}"
  let v6Port := s!"[{v6}]:{port}"
  let v4Ok :=
    parseCanonicalHostIp? v4 == some v4 &&
    parseCanonicalHostIp? v4Port == some v4 &&
    normalizeIp v4 == v4
  let v6Canon := (parseIpAddr v6).map toString
  let v6Ok :=
    v6Canon.isSome &&
    parseCanonicalHostIp? v6 == v6Canon &&
    parseCanonicalHostIp? v6Port == v6Canon &&
    v6Canon.map normalizeIp == v6Canon
  let client := mkIpv4 (a + 1) b c d
  let proxy := mkIpv4 (a + 2) b c d
  let untrustedCfg : TrustedProxyConfig := { trustedProxies := [proxy] }
  let untrustedReq : HttpRequest HttpBody :=
    ⟨.get, [], [], [("x-forwarded-for", client)], .empty, some v4Port⟩
  let trustedCfg : TrustedProxyConfig := { trustedProxies := [v4, proxy] }
  let trustedReq : HttpRequest HttpBody :=
    ⟨.get, [], [], [("x-forwarded-for", s!"9.9.9.9, {client}:{port}, {proxy}:443")],
      .empty, some v4Port⟩
  let hopOk := extractTrustedClientIp trustedCfg trustedReq == some client
  let untrustedOk := extractTrustedClientIp untrustedCfg untrustedReq == some v4
  v4Ok && v6Ok && hopOk && untrustedOk

private def checkStripFuzz (s : String) : Bool :=
  match parseCanonicalHostIp? s with
  | none => true
  | some ip => (parseIpAddr ip).isSome && parseCanonicalHostIp? ip == some ip

private def ipProxySpec : Spec :=
  describe "IP parsing and trusted proxy extraction" do
    it "round-trips IPv4/IPv6 with ports and enforces X-Forwarded-For trust" do
      checkPlausible
        (∀ (seedA seedB portRaw : Nat), checkIpRoundTrip seedA seedB portRaw = true)
        (seed := 5001) (numInst := 200) (maxSize := 65536)
    it "ensures every accepted parseCanonicalHostIp? output is canonical and valid" do
      checkPlausible
        (∀ s : String, checkStripFuzz s = true)
        (seed := 5002) (numInst := 200) (maxSize := 48)

private def isHeaderTokenChar (c : Char) : Bool :=
  c.isAlphanum || c == '-'

private def mkSafeToken (s : String) (fallback : String) : String :=
  let cleaned := String.ofList (s.toList.filter isHeaderTokenChar)
  if cleaned.isEmpty then fallback else cleaned

private def checkSseEncoding (evName idVal : Option String) (retryMs : Option Nat)
    (data : String) : Bool :=
  let ev : SseEvent := { event? := evName, id? := idVal, retryMs? := retryMs, data }
  match String.fromUTF8? ev.encode with
  | none => false
  | some txt =>
    let noCr := !txt.contains '\r'
    let endsBlank := txt.endsWith "\n\n"
    let body := (txt.dropEnd 2).toString
    let noPrematureBreak := (body.splitOn "\n\n").length == 1
    let lines := body.splitOn "\n"
    let noEmptyLines := lines.all fun l ↦ !l.isEmpty
    let expectedPrefixCount :=
      (if evName.isSome then 1 else 0) +
      (if idVal.isSome then 1 else 0) +
      (if retryMs.isSome then 1 else 0)
    let headerLines := lines.take expectedPrefixCount
    let noHeaderNul := headerLines.all fun l ↦ !l.contains '\x00'
    let dataLines := lines.drop expectedPrefixCount
    let dataOk := !dataLines.isEmpty && dataLines.all (·.startsWith "data: ")
    noCr && endsBlank && noPrematureBreak && noEmptyLines && noHeaderNul && dataOk

private def checkCorsAndVary (originRaw tokRaw : String) (origins : List String)
    (existing : List (String × String)) : Bool :=
  let cfg : CorsConfig := { allowedOrigins := origins, allowCredentials := true }
  let noStar := cfg.resolveOrigin originRaw != some "*"
  let tok := mkSafeToken tokRaw "Origin"
  let once := appendVaryHeader existing tok
  let twice := appendVaryHeader once tok
  let varyVals := lookupHeaderAll once "vary"
  let varyParts := varyVals.flatMap fun v ↦
    (v.splitOn ",").filterMap fun p ↦
      let s := p.trimAscii.toString
      if s.isEmpty then none else some (asciiToLower s)
  let hasTokOrStar := varyParts.contains (asciiToLower tok) ||
    varyParts.contains "*"
  let varyOk :=
    hasTokOrStar &&
    (once == existing || varyVals.length == 1) &&
    twice == once
  let upperCaseOnce := appendVaryHeader once tok.toUpper
  let ciDedup := upperCaseOnce == once
  noStar && varyOk && ciDedup

private def checkAcceptsEncodingZero (encRaw : String) (useWildcard : Bool)
    (qRaw : Nat) : Bool :=
  let enc := mkSafeToken encRaw "gzip"
  let q := min 1000 (max 1 qRaw)
  let qStr :=
    if q == 1000 then "1"
    else
      let d0 := q / 100
      let d1 := (q / 10) % 10
      let d2 := q % 10
      s!"0.{d0}{d1}{d2}"
  let base := if useWildcard then "*;q=1" else s!"{enc};q={qStr}"
  let hdrs := [s!"{base}, {enc};q=0"]
  let hdrsRev := [s!"{enc};q=0, {base}"]
  acceptsEncoding [base] enc && !acceptsEncoding hdrs enc && !acceptsEncoding hdrsRev enc

private def httpSemanticsSpec : Spec :=
  describe "SSE framing, CORS, Vary, and Accept-Encoding" do
    it "frames SseEvent output without CR, header NUL, or premature breaks" do
      checkPlausible
        (∀ (evName idVal : Option String) (retryMs : Option Nat) (data : String),
          checkSseEncoding evName idVal retryMs data = true)
        (seed := 5003) (numInst := 200) (maxSize := 40)
    it "never emits wildcard CORS with credentials and deduplicates Vary idempotently" do
      checkPlausible
        (∀ (originRaw tokRaw : String) (origins : List String) (hdrVal : String),
          checkCorsAndVary originRaw tokRaw ("*" :: origins)
            [("Vary", hdrVal), ("vary", "Accept-Encoding"), ("content-type", "text/plain")] = true)
        (seed := 5004) (numInst := 200) (maxSize := 24)
    it "denies Accept-Encoding whenever an explicit q=0 entry is present" do
      checkPlausible
        (∀ (encRaw : String) (useWildcard : Bool) (qRaw : Nat),
          checkAcceptsEncodingZero encRaw useWildcard qRaw = true)
        (seed := 5005) (numInst := 200) (maxSize := 24)

/-- `LSpec` property-based test suite for `PolyFunServer.Http`. -/
def spec : Spec :=
  describe "Http Properties" do
    ipProxySpec
    httpSemanticsSpec

end PolyFunServer.HttpTest.Property
