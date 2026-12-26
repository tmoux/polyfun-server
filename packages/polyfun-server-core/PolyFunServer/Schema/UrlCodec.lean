/-
Copyright (c) 2026 polyfun-server Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PolyFunServer.Schema.Scalar

/-!
# Text, URL percent-encoding, and base64url codecs

This module defines structured decode errors together with pure RFC 3986
percent-encoding, exact path-segment rendering/parsing, unpadded RFC 4648 §5
base64url encoding, and `Scalar` text codecs.

Core list-level helpers are exposed explicitly so `PolyFunServer.Schema.Soundness`
proves round-trip theorems by direct structural induction.

## Main definitions

* `PolyFunServer.Schema.DecodeError`: structured codec failure reason.
* `PolyFunServer.Schema.percentEncode`, `percentDecode`: RFC 3986 percent codec.
* `PolyFunServer.Schema.renderPathSegments`, `parsePathSegments`: exact bijection
  between `List String` and slash-delimited URL paths.
* `PolyFunServer.Schema.base64UrlEncode`, `base64UrlDecode`: unpadded base64url.
* `PolyFunServer.Schema.Scalar.encodeText`, `decodeText`: scalar text codecs.
-/

@[expose] public section

namespace PolyFunServer.Schema

/-- Structured error produced when decoding URL segments, query parameters,
headers, JSON payloads, or refined domain values. -/
inductive DecodeError : Type where
  /-- Failed to parse raw text as the expected format. -/
  | parseError (expected : String) (raw : String)
  /-- Required record field was absent from a JSON object. -/
  | missingField (field : String)
  /-- Tagged union discriminator did not match any declared variant. -/
  | unknownTag (tag : String)
  /-- Wire value decoded structurally but failed a domain refinement predicate. -/
  | invalidValue (msg : String)
  deriving DecidableEq, Repr

/-! ## Hexadecimal helpers and RFC 3986 percent-encoding -/

/-- Returns `true` iff byte `b` is an RFC 3986 unreserved ASCII character
(`A-Z`, `a-z`, `0-9`, `-`, `.`, `_`, `~`). -/
def isUnreserved (b : UInt8) : Bool :=
  let n := b.toNat
  (n >= 65 && n <= 90) || (n >= 97 && n <= 122) || (n >= 48 && n <= 57) ||
  n == 45 || n == 46 || n == 95 || n == 126

/-- Encode a nibble `n < 16` as an uppercase ASCII hexadecimal digit. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n)
  else if n < 16 then Char.ofNat (55 + n)
  else '0'

/-- Decode an ASCII hexadecimal digit (uppercase or lowercase) into `0..15`. -/
def hexVal? (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

/-- Percent-encode a list of raw UTF-8 bytes into RFC 3986 ASCII characters. -/
def percentEncodeBytes : List UInt8 → List Char
  | []      => []
  | b :: bs =>
      if isUnreserved b then
        Char.ofNat b.toNat :: percentEncodeBytes bs
      else
        '%' :: hexDigit (b.toNat / 16) :: hexDigit (b.toNat % 16) :: percentEncodeBytes bs

/-- Percent-decode a list of characters into raw bytes. -/
def percentDecodeChars : List Char → Except DecodeError (List UInt8)
  | []                => .ok []
  | '%' :: h :: l :: rest =>
      match hexVal? h, hexVal? l with
      | some hv, some lv =>
          (percentDecodeChars rest).map (UInt8.ofNat (hv * 16 + lv) :: ·)
      | _, _ =>
          .error (.parseError "percent-escape" (String.ofList ['%', h, l]))
  | '%' :: rest       =>
      .error (.parseError "percent-escape" (String.ofList ('%' :: rest)))
  | c :: rest         =>
      if c.toNat < 128 then
        (percentDecodeChars rest).map (UInt8.ofNat c.toNat :: ·)
      else
        (percentDecodeChars rest).map ((String.singleton c).toUTF8.toList ++ ·)

/-- RFC 3986 percent-encode a UTF-8 string. -/
def percentEncode (s : String) : String :=
  String.ofList (percentEncodeBytes s.toUTF8.data.toList)

/-- RFC 3986 percent-decode a string into a valid UTF-8 `String`. -/
def percentDecode (s : String) : Except DecodeError String := do
  let bs ← percentDecodeChars s.toList
  match String.fromUTF8? ⟨bs.toArray⟩ with
  | some str => .ok str
  | none     => .error (.parseError "utf8" s)

/-! ## Exact path-segment rendering and parsing -/

/-- Split a character list on every occurrence of separator `sep`.
Always returns at least one element (e.g., `splitOnChar '/' [] = [[]]`). -/
def splitOnChar (sep : Char) : List Char → List (List Char)
  | []      => [[]]
  | c :: cs =>
      if c == sep then
        [] :: splitOnChar sep cs
      else
        match splitOnChar sep cs with
        | []      => [[c]]
        | p :: ps => (c :: p) :: ps

/-- Render a list of raw path segments into a leading-slash URL path.
`[]` renders to `""`; any non-empty list renders to `"/" ++ seg₁ ++ ...`. -/
def renderPathSegments : List String → String
  | []   => ""
  | segs => "/" ++ String.intercalate "/" (segs.map percentEncode)

/-- Parse a leading-slash URL path back into raw decoded path segments,
splitting on `'/'` before percent-decoding each segment. -/
def parsePathSegments (path : String) : Except DecodeError (List String) :=
  match path.toList with
  | []          => .ok []
  | '/' :: rest =>
      (splitOnChar '/' rest).mapM fun segChars ↦ percentDecode (String.ofList segChars)
  | _           => .error (.parseError "leading-slash path" path)

/-! ## Unpadded RFC 4648 §5 base64url codec -/

/-- Encode a 6-bit value (`0..63`) as an RFC 4648 §5 base64url character. -/
def b64UrlChar (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n)
  else if n < 52 then Char.ofNat (97 + (n - 26))
  else if n < 62 then Char.ofNat (48 + (n - 52))
  else if n == 62 then '-'
  else if n == 63 then '_'
  else 'A'

/-- Decode an RFC 4648 §5 base64url character into its 6-bit value (`0..63`). -/
def b64UrlVal? (c : Char) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 97 ≤ n && n ≤ 122 then some (n - 97 + 26)
  else if 48 ≤ n && n ≤ 57 then some (n - 48 + 52)
  else if c == '-' then some 62
  else if c == '_' then some 63
  else none

/-- Encode raw bytes as unpadded RFC 4648 §5 base64url characters. -/
def base64UrlEncodeBytes : List UInt8 → List Char
  | [] => []
  | [b₀] =>
      let x := b₀.toNat
      [b64UrlChar (x / 4), b64UrlChar ((x % 4) * 16)]
  | [b₀, b₁] =>
      let x := b₀.toNat
      let y := b₁.toNat
      [b64UrlChar (x / 4), b64UrlChar ((x % 4) * 16 + y / 16), b64UrlChar ((y % 16) * 4)]
  | b₀ :: b₁ :: b₂ :: rest =>
      let x := b₀.toNat
      let y := b₁.toNat
      let z := b₂.toNat
      b64UrlChar (x / 4) ::
      b64UrlChar ((x % 4) * 16 + y / 16) ::
      b64UrlChar ((y % 16) * 4 + z / 64) ::
      b64UrlChar (z % 64) ::
      base64UrlEncodeBytes rest

/-- Decode unpadded RFC 4648 §5 base64url characters into raw bytes.
Rejects invalid characters, lengths congruent to `1 (mod 4)`, and non-zero
trailing padding bits. -/
def base64UrlDecodeChars : List Char → Except DecodeError (List UInt8)
  | [] => .ok []
  | [_] => .error (.parseError "base64url" "invalid trailing single character")
  | [c₀, c₁] =>
      match b64UrlVal? c₀, b64UrlVal? c₁ with
      | some v₀, some v₁ =>
          if v₁ % 16 == 0 then
            .ok [UInt8.ofNat (v₀ * 4 + v₁ / 16)]
          else
            .error (.parseError "base64url" "non-zero padding bits")
      | _, _ => .error (.parseError "base64url" (String.ofList [c₀, c₁]))
  | [c₀, c₁, c₂] =>
      match b64UrlVal? c₀, b64UrlVal? c₁, b64UrlVal? c₂ with
      | some v₀, some v₁, some v₂ =>
          if v₂ % 4 == 0 then
            .ok [UInt8.ofNat (v₀ * 4 + v₁ / 16),
                 UInt8.ofNat ((v₁ % 16) * 16 + v₂ / 4)]
          else
            .error (.parseError "base64url" "non-zero padding bits")
      | _, _, _ => .error (.parseError "base64url" (String.ofList [c₀, c₁, c₂]))
  | c₀ :: c₁ :: c₂ :: c₃ :: rest =>
      match b64UrlVal? c₀, b64UrlVal? c₁, b64UrlVal? c₂, b64UrlVal? c₃ with
      | some v₀, some v₁, some v₂, some v₃ =>
          (base64UrlDecodeChars rest).map fun bs ↦
            UInt8.ofNat (v₀ * 4 + v₁ / 16) ::
            UInt8.ofNat ((v₁ % 16) * 16 + v₂ / 4) ::
            UInt8.ofNat ((v₂ % 4) * 64 + v₃) :: bs
      | _, _, _, _ =>
          .error (.parseError "base64url" (String.ofList [c₀, c₁, c₂, c₃]))

/-- Encode a `ByteArray` as an unpadded base64url string. -/
def base64UrlEncode (bs : ByteArray) : String :=
  String.ofList (base64UrlEncodeBytes bs.data.toList)

/-- Decode an unpadded base64url string into a `ByteArray`. -/
def base64UrlDecode (s : String) : Except DecodeError ByteArray :=
  (base64UrlDecodeChars s.toList).map (fun bs ↦ ⟨bs.toArray⟩)

/-! ## Scalar text codecs -/

/-- Canonical decimal text encoding for integers (identical to `Int.repr`). -/
def encodeIntText : Int → String
  | .ofNat m   => Nat.repr m
  | .negSucc m => "-" ++ Nat.repr (m + 1)

/-- Encode a scalar value as canonical text (before any URL percent-encoding). -/
def Scalar.encodeText : (s : Scalar) → s.Denote → String
  | .unit,   _  => ""
  | .bool,   b  => if b then "true" else "false"
  | .nat,    n  => Nat.repr n
  | .int,    i  => encodeIntText i
  | .string, s  => s
  | .bytes,  bs => base64UrlEncode bs

/-- Parse a non-empty string consisting solely of ASCII decimal digits. -/
def parseStrictNat (raw : String) : Except DecodeError Nat :=
  let cs := raw.toList
  if !cs.isEmpty && cs.all Char.isDigit then
    .ok (Nat.ofDigitChars 10 cs 0)
  else
    .error (.parseError "nat" raw)

/-- Parse a strict decimal integer (optional leading `'-'` followed by digits). -/
def parseStrictInt (raw : String) : Except DecodeError Int :=
  match raw.toList with
  | '-' :: rest =>
      if !rest.isEmpty && rest.all Char.isDigit then
        .ok (-(Int.ofNat (Nat.ofDigitChars 10 rest 0)))
      else
        .error (.parseError "int" raw)
  | cs =>
      if !cs.isEmpty && cs.all Char.isDigit then
        .ok (Int.ofNat (Nat.ofDigitChars 10 cs 0))
      else
        .error (.parseError "int" raw)

/-- Decode canonical text into a scalar value. -/
def Scalar.decodeText : (s : Scalar) → String → Except DecodeError s.Denote
  | .unit,   raw =>
      if raw.isEmpty then .ok () else .error (.parseError "unit" raw)
  | .bool,   raw =>
      match raw with
      | "true"  => .ok true
      | "false" => .ok false
      | _       => .error (.parseError "bool" raw)
  | .nat,    raw => parseStrictNat raw
  | .int,    raw => parseStrictInt raw
  | .string, raw => .ok raw
  | .bytes,  raw => base64UrlDecode raw

end PolyFunServer.Schema
