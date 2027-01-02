module

public import PolyFunServer.Schema
public import PolyFunServer.Seal.HMAC

/-!
# Sealers: tamper-evident tokens for server-chosen data

A **sealer** turns a value chosen by the server (session claims, a pagination cursor) into a
token that a client can hold and hand back, and checks on the way back in that the token was
produced by the server. The interface is small and pure; randomness is an explicit `Seed`
argument, so the same interface covers deterministic MACs (`Seed := Unit`) and randomized
token schemes.

Completeness (`Sealer.Lawful`: honestly minted tokens verify to their value) is a property of the
structure. Probabilistic unforgeability is separate from this deterministic interface.

## Main definitions

* `Sealer C Tok Seed Err`, `Sealer.Lawful`.
* `ByteCodec C Err`, `ByteCodec.Lawful`: how a sealer turns values into bytes.
* `SealedToken`: payload bytes plus an authentication tag, with a compact text form.
* `Sealer.hmac key codec`: the HMAC-SHA256 sealer; lawful whenever the codec is.
* `Sealer.unsigned codec`: a test-only sealer with no tag. It is lawful and **not secure**.
* `TokenTextCodec Tok`: typeclass for serializing and parsing tokens as text.

## Main statements

* `SealedToken.ofText_toText`: text encoding and decoding round-trip on all sealed tokens.
* `Sealer.hmac_verify_eq_ok_iff`: exact acceptance characterization for `Sealer.hmac`.
-/

@[expose] public section

universe u v w x

namespace PolyFunServer.Seal

open PolyFunServer.Schema

/-- A sealer for values of type `C`: `mint` produces a token from a value and a seed, and
`verify` checks a token and recovers the value. Keys live inside the closures. -/
structure Sealer (C : Type u) (Tok : Type v) (Seed : Type w) (Err : Type x) where
  /-- Produce a token attesting to `c`, using randomness `seed`. -/
  mint : C → Seed → Tok
  /-- Check a token and recover the value it attests to. Pure and total. -/
  verify : Tok → Except Err C

/-- Completeness: honestly minted tokens always verify to their value. -/
class Sealer.Lawful {C : Type u} {Tok : Type v} {Seed : Type w} {Err : Type x}
    (B : Sealer C Tok Seed Err) : Prop where
  /-- Verifying a minted token recovers its value. -/
  verify_mint : ∀ c seed, B.verify (B.mint c seed) = .ok c

attribute [simp] Sealer.Lawful.verify_mint

/-- An encoding of values as bytes, with a partial decoder. -/
structure ByteCodec (C : Type u) (Err : Type v) where
  /-- Encode a value. -/
  encode : C → ByteArray
  /-- Decode (and validate) bytes. -/
  decode : ByteArray → Except Err C

/-- Decoding inverts encoding. -/
class ByteCodec.Lawful {C : Type u} {Err : Type v} (codec : ByteCodec C Err) : Prop where
  /-- Decoding an encoded value recovers it. -/
  decode_encode : ∀ c, codec.decode (codec.encode c) = .ok c

attribute [simp] ByteCodec.Lawful.decode_encode

/-- Bytes of compact JSON through `WireCodec`. Decoding parses with Lean's JSON parser, so
lawfulness depends on the parser inverting `Json.compress`, which is not proved in Lean core;
tests check it on concrete values. -/
def ByteCodec.json (C : Type) [WireCodec C] : ByteCodec C DecodeError where
  encode c := (WireCodec.encodeJson c).compress.toUTF8
  decode bytes := do
    let text ← match String.fromUTF8? bytes with
      | some text => pure text
      | none => throw (.parse "UTF-8" "<bytes>")
    let json ← match Lean.Json.parse text with
      | .ok json => pure json
      | .error msg => throw (.parse "JSON" msg)
    WireCodec.decodeJson json

/-- Canonical binary codec through `WireCodec`. Unlike `ByteCodec.json`, this codec is
**kernel-verified** (`LawfulWireCodec C` yields `(ByteCodec.binary C).Lawful` with no
unproved parser axioms). -/
def ByteCodec.binary (C : Type) [WireCodec C] : ByteCodec C DecodeError where
  encode := WireCodec.encodeBinary
  decode := WireCodec.decodeBinary

instance (C : Type) [WireCodec C] [LawfulWireCodec C] : (ByteCodec.binary C).Lawful where
  decode_encode := LawfulWireCodec.decodeBinary_encodeBinary

/-- Bounded canonical binary codec through `WireCodec`, enforcing `limits` during decoding to
prevent resource-exhaustion payloads (such as zero-byte-element arrays). -/
def ByteCodec.binaryBounded (C : Type) [WireCodec C] (limits : BinaryLimits := {}) :
    ByteCodec C DecodeError where
  encode := WireCodec.encodeBinary
  decode bs := WireCodec.decodeBinaryBounded bs limits

/-- A sealed token: the encoded payload and its authentication tag. -/
structure SealedToken where
  /-- The encoded value. -/
  payload : ByteArray
  /-- The authentication tag over `payload`. -/
  tag : ByteArray
  deriving DecidableEq, Inhabited

namespace SealedToken

/-- Compact text form `base64url(payload) "." base64url(tag)`, suitable for HTTP headers. -/
def toText (t : SealedToken) : String :=
  base64UrlEncode t.payload ++ "." ++ base64UrlEncode t.tag

/-- Parse the compact text form. -/
def ofText (s : String) : Except DecodeError SealedToken :=
  match s.toList.span (· ≠ '.') with
  | (payload, '.' :: tag) => do
      let payload ← base64UrlDecode (String.ofList payload)
      let tag ← base64UrlDecode (String.ofList tag)
      pure ⟨payload, tag⟩
  | _ => throw (.parse "sealed token" s)

/-- No character emitted by `base64UrlChar` is `'.'`. -/
theorem base64UrlChar_ne_dot (n : Nat) : base64UrlChar n ≠ '.' := by
  by_cases h : n < 64
  · have : ∀ k : Fin 64, base64UrlChar k.val ≠ '.' := by decide
    exact this ⟨n, h⟩
  · unfold base64UrlChar
    simp only [show ¬ n < 26 by omega, show ¬ n < 52 by omega, show ¬ n < 62 by omega,
      show ¬ n = 62 by omega, show ¬ n = 63 by omega, beq_iff_eq, ↓reduceIte]
    decide

/-- Base64url-encoded byte streams never contain `'.'`. -/
theorem dot_not_mem_base64UrlEncodeBytes :
    ∀ bs : List UInt8, '.' ∉ base64UrlEncodeBytes bs
  | [] => by simp [base64UrlEncodeBytes]
  | [_] => by
      simp [base64UrlEncodeBytes, Ne.symm (base64UrlChar_ne_dot _)]
  | [_, _] => by
      simp [base64UrlEncodeBytes, Ne.symm (base64UrlChar_ne_dot _)]
  | _ :: _ :: _ :: rest => by
      simp [base64UrlEncodeBytes, Ne.symm (base64UrlChar_ne_dot _),
        dot_not_mem_base64UrlEncodeBytes rest]

/-- Splitting a list on the first `'.'` recovers a dot-free prefix cleanly. -/
theorem span_ne_dot {xs ys : List Char} (h : '.' ∉ xs) :
    (xs ++ '.' :: ys).span (fun x ↦ !decide (x = '.')) = (xs, '.' :: ys) := by
  have hloop : ∀ (zs acc : List Char), '.' ∉ zs →
      List.span.loop (fun x ↦ !decide (x = '.')) (zs ++ '.' :: ys) acc =
        (acc.reverse ++ zs, '.' :: ys) := by
    intro zs
    induction zs with
    | nil => intro acc _; simp [List.span.loop]
    | cons c cs ih =>
        intro acc hc
        simp only [List.mem_cons, not_or] at hc
        simp [List.span.loop, Ne.symm hc.1, ih (c :: acc) hc.2, List.reverse_cons,
          List.append_assoc]
  simpa [List.span] using hloop xs [] h

/-- Parsing the text encoding of any `SealedToken` recovers the original token. -/
@[simp] theorem ofText_toText (t : SealedToken) :
    ofText t.toText = .ok t := by
  have hlist : t.toText.toList =
      base64UrlEncodeBytes t.payload.data.toList ++
        '.' :: base64UrlEncodeBytes t.tag.data.toList := by
    simp [toText, base64UrlEncode, String.toList_append]
  have hspan : t.toText.toList.span (fun x ↦ !decide (x = '.')) =
      (base64UrlEncodeBytes t.payload.data.toList,
        '.' :: base64UrlEncodeBytes t.tag.data.toList) := by
    rw [hlist]
    exact span_ne_dot (dot_not_mem_base64UrlEncodeBytes _)
  have hdec (bs : ByteArray) :
      base64UrlDecode (String.ofList (base64UrlEncodeBytes bs.data.toList)) = .ok bs :=
    base64UrlDecode_base64UrlEncode bs
  simp [ofText, hspan, hdec, bind, Except.bind, pure, Except.pure]

end SealedToken

/-- Why verification failed. -/
inductive SealError (E : Type u) where
  /-- The tag does not authenticate the payload: the token was not produced with this key. -/
  | badTag
  /-- The payload is authentic but does not decode. -/
  | badPayload (e : E)
  deriving DecidableEq, Repr

namespace Sealer

variable {C : Type u} {E : Type v}

/-- Abstract MAC backend pairing a tag computation with an equality check. -/
structure MacBackend where
  /-- Compute the authentication tag for `msg` under `key`. -/
  mac : ByteArray → ByteArray → ByteArray
  /-- Compare a presented tag with an expected tag. -/
  eqTag : ByteArray → ByteArray → Bool

/-- Lawfulness: `eqTag` accepts iff the two byte arrays are equal. -/
class MacBackend.Lawful (B : MacBackend) : Prop where
  /-- `eqTag` returns `true` iff both byte arrays are equal. -/
  eqTag_eq_true_iff : ∀ a b, B.eqTag a b = true ↔ a = b

/-- Pure-Lean HMAC-SHA256 backend using `PureHmac.hmacSha256` and `PureHmac.constantTimeEq`. -/
def MacBackend.pureHmacSha256 : MacBackend where
  mac := PureHmac.hmacSha256
  eqTag := PureHmac.constantTimeEq

instance : MacBackend.pureHmacSha256.Lawful where
  eqTag_eq_true_iff := PureHmac.constantTimeEq_eq_true_iff

/-- Domain-separation tag byte distinguishing `Sealer.hmac` / `Sealer.ofMac` MAC inputs from
`KeyedToken.macInput` (`0x01`) even if key bytes are shared. -/
def domainTag : ByteArray := ByteArray.mk #[0x00]

/-- Canonical domain-separated MAC input for `Sealer.ofMac` and `Sealer.hmac`. -/
def macInput (payload : ByteArray) : ByteArray :=
  domainTag ++ payload

/-- Generic MAC-backed sealer: the tag is `B.mac key (0x00 || payload)`. Deterministic
(`Seed := Unit`). -/
def ofMac (B : MacBackend) (key : ByteArray) (codec : ByteCodec C E) :
    Sealer C SealedToken Unit (SealError E) where
  mint c _ := let payload := codec.encode c; ⟨payload, B.mac key (macInput payload)⟩
  verify t :=
    if B.eqTag t.tag (B.mac key (macInput t.payload)) then
      (codec.decode t.payload).mapError .badPayload
    else
      .error .badTag

instance (B : MacBackend) [B.Lawful] (key : ByteArray) (codec : ByteCodec C E) [codec.Lawful] :
    (ofMac B key codec).Lawful where
  verify_mint c _ := by
    simp [ofMac, MacBackend.Lawful.eqTag_eq_true_iff, Except.mapError]

/-- Exact acceptance characterization for `Sealer.ofMac` with a lawful `MacBackend`. -/
theorem ofMac_verify_eq_ok_iff {B : MacBackend} [B.Lawful] {key : ByteArray}
    {codec : ByteCodec C E} {t : SealedToken} {c : C} :
    (ofMac B key codec).verify t = .ok c ↔
      t.tag = B.mac key (macInput t.payload) ∧ codec.decode t.payload = .ok c := by
  by_cases ht : t.tag = B.mac key (macInput t.payload) <;>
    cases hd : codec.decode t.payload <;>
    simp [ofMac, MacBackend.Lawful.eqTag_eq_true_iff, ht, hd, Except.mapError]

/-- The pure-Lean HMAC-SHA256 sealer: the tag is `HMAC(key, 0x00 || payload)`. -/
def hmac (key : ByteArray) (codec : ByteCodec C E) : Sealer C SealedToken Unit (SealError E) :=
  ofMac .pureHmacSha256 key codec

instance (key : ByteArray) (codec : ByteCodec C E) [codec.Lawful] : (hmac key codec).Lawful :=
  inferInstanceAs (ofMac .pureHmacSha256 key codec).Lawful

/-- A token is accepted by the HMAC sealer iff its tag is the domain-separated HMAC of its payload
and the payload decodes to `c`. -/
theorem hmac_verify_eq_ok_iff {key : ByteArray} {codec : ByteCodec C E} {t : SealedToken} {c : C} :
    (hmac key codec).verify t = .ok c ↔
      t.tag = PureHmac.hmacSha256 key (macInput t.payload) ∧ codec.decode t.payload = .ok c :=
  ofMac_verify_eq_ok_iff

/-- The test-only unsigned sealer: the token is the encoded value itself. Anyone can forge
tokens for it, so it must never be used in production. -/
def unsigned (codec : ByteCodec C E) : Sealer C ByteArray Unit E where
  mint c _ := codec.encode c
  verify := codec.decode

instance (codec : ByteCodec C E) [codec.Lawful] : (unsigned codec).Lawful where
  verify_mint c _ := ByteCodec.Lawful.decode_encode c

end Sealer

/-- Text serialization codec typeclass for carrying tokens in HTTP headers or text channels. -/
class TokenTextCodec (Tok : Type) where
  /-- Serialize a token to text. -/
  toText : Tok → String
  /-- Parse a token from text. -/
  ofText : String → Except String Tok

/-- Lawfulness: `ofText` inverts `toText`. -/
class TokenTextCodec.Lawful {Tok : Type} (codec : TokenTextCodec Tok) : Prop where
  /-- Parsing a serialized token recovers it. -/
  ofText_toText : ∀ t, codec.ofText (codec.toText t) = .ok t

attribute [simp] TokenTextCodec.Lawful.ofText_toText

/-- Bounded lawfulness: `ofText` inverts `toText` on tokens satisfying `Valid`. -/
class TokenTextCodec.BoundedLawful {Tok : Type} (codec : TokenTextCodec Tok)
    (Valid : Tok → Prop) : Prop where
  /-- Parsing a serialized valid token recovers it. -/
  ofText_toText : ∀ t, Valid t → codec.ofText (codec.toText t) = .ok t

instance {Tok : Type} (codec : TokenTextCodec Tok) [codec.Lawful] :
    codec.BoundedLawful (fun _ ↦ True) where
  ofText_toText t _ := TokenTextCodec.Lawful.ofText_toText t

/-- Canonical text codec for `SealedToken`. -/
@[instance_reducible] def SealedToken.textCodec : TokenTextCodec SealedToken where
  toText := SealedToken.toText
  ofText s := (SealedToken.ofText s).mapError reprStr

instance : TokenTextCodec SealedToken := SealedToken.textCodec

instance : SealedToken.textCodec.Lawful where
  ofText_toText t := by
    simp [TokenTextCodec.ofText, TokenTextCodec.toText,
      SealedToken.ofText_toText, Except.mapError]

end PolyFunServer.Seal
