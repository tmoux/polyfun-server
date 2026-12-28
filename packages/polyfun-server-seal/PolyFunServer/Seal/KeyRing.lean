module

public import PolyFunServer.Seal.Sealer

/-!
# Key-ring rotation and keyed HMAC-SHA256 tokens

Extends `PolyFunServer.Seal` with key-ID (`kid`) rotation so servers can rotate signing secrets
without invalidating in-flight sessions:

* `KeyRing`: holds an active `(activeKid, activeKey)` pair and a list of `retiredKeys` still
  accepted during verification.
* `KeyedToken`: carries `(kid, payload, tag)` with a compact dot-separated text representation
  whose round-trip theorem `KeyedToken.ofText_toText` is 100% kernel-verified (encoding `kid` via
  `Schema.encodeBinary` inside base64url).
* `Sealer.hmacKeyRing`: authenticates `(kid, payload)` together under a domain-separated,
  length-prefixed MAC input (`macInput_injective`) so `kid` cannot be swapped across keys or
  collide with raw `Sealer.hmac` tags, returning a uniform `.error .badTag` for unknown `kid`s
  (note: like `SHA256`, this pure-Lean implementation is not guaranteed constant-time against
  microarchitectural/cache timing side channels). Includes `Sealer.Lawful` and
  rotation-preservation theorems.
-/

@[expose] public section

universe u v

namespace PolyFunServer.Seal

open PolyFunServer.Schema

/-- Symmetric signing key ring supporting zero-downtime key rotation. -/
structure KeyRing where
  /-- Key identifier used for minting new tokens. -/
  activeKid : String
  /-- Secret key bytes corresponding to `activeKid`. -/
  activeKey : ByteArray
  /-- Previously active `(kid, key)` pairs still accepted during verification. -/
  retiredKeys : List (String × ByteArray) := []

namespace KeyRing

/-- Construct a single-key ring with no retired keys. -/
def single (kid : String) (key : ByteArray) : KeyRing :=
  ⟨kid, key, []⟩

/-- Look up the key bytes for `kid`, checking `activeKid` first and then `retiredKeys`. -/
def lookup (kr : KeyRing) (kid : String) : Option ByteArray :=
  if kid == kr.activeKid then some kr.activeKey
  else (kr.retiredKeys.find? fun p ↦ p.1 == kid).map (·.2)

/-- Rotate to a new active `(newKid, newKey)`, demoting the previous active key into
`retiredKeys`. Assumes `newKid` is distinct from all existing key IDs; use `rotate?` to reject
duplicate key IDs dynamically. -/
def rotate (kr : KeyRing) (newKid : String) (newKey : ByteArray) : KeyRing :=
  ⟨newKid, newKey, (kr.activeKid, kr.activeKey) :: kr.retiredKeys⟩

/-- Check whether `kid` is already present as `activeKid` or in `retiredKeys`. -/
def containsKid (kr : KeyRing) (kid : String) : Bool :=
  (kr.lookup kid).isSome

/-- Rotate to a new active `(newKid, newKey)`, returning `none` if `newKid` is already present in
the ring. -/
def rotate? (kr : KeyRing) (newKid : String) (newKey : ByteArray) : Option KeyRing :=
  if kr.containsKid newKid then none else some (kr.rotate newKid newKey)

/-- Remove a retired key identifier from `retiredKeys`. -/
def prune (kr : KeyRing) (kid : String) : KeyRing :=
  { kr with retiredKeys := kr.retiredKeys.filter fun p ↦ p.1 != kid }

@[simp] theorem lookup_active (kr : KeyRing) : kr.lookup kr.activeKid = some kr.activeKey := by
  simp [lookup]

@[simp] theorem lookup_rotate_active (kr : KeyRing) (newKid : String) (newKey : ByteArray) :
    (kr.rotate newKid newKey).lookup newKid = some newKey := by
  simp [rotate, lookup]

/-- After rotating to a distinct `newKid`, any previously resolvable `kid` still resolves to the
exact same key bytes. -/
theorem lookup_rotate_old (kr : KeyRing) {newKid oldKid : String} (newKey : ByteArray)
    (hne : oldKid ≠ newKid) :
    (kr.rotate newKid newKey).lookup oldKid = kr.lookup oldKid := by
  have hbeq : (oldKid == newKid) = false := beq_eq_false_iff_ne.mpr hne
  simp only [rotate, lookup, hbeq, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
  by_cases hold : oldKid = kr.activeKid
  · subst hold; simp
  · have hbeq2 : (kr.activeKid == oldKid) = false := beq_eq_false_iff_ne.mpr (Ne.symm hold)
    have hbeq3 : (oldKid == kr.activeKid) = false := beq_eq_false_iff_ne.mpr hold
    simp [hbeq2, hbeq3]

end KeyRing

/-- A sealed token tagged with its signing key identifier `kid`. -/
structure KeyedToken where
  /-- Key identifier identifying which key in a `KeyRing` minted `tag`. -/
  kid : String
  /-- Encoded token payload bytes. -/
  payload : ByteArray
  /-- Authentication tag over length-prefixed `kid` and `payload`. -/
  tag : ByteArray
  deriving DecidableEq, Inhabited

namespace KeyedToken

/-- Encode `kid` canonically into bytes for domain-separated MAC input and lossless text
framing. -/
def encodeKid (kid : String) : ByteArray :=
  (Schema.scalar .string).encodeBinary kid

/-- Decode `kid` from canonical binary bytes. -/
def decodeKid (bs : ByteArray) : Except DecodeError String :=
  (Schema.scalar .string).decodeBinary bs

@[simp] theorem decodeKid_encodeKid (kid : String) :
    decodeKid (encodeKid kid) = .ok kid :=
  Schema.decodeBinary_encodeBinary (Schema.scalar .string) kid

/-- Domain-separation tag byte distinguishing `KeyedToken` MAC inputs from raw `Sealer.hmac`
payloads even if a caller accidentally shares key bytes. -/
def domainTag : ByteArray := ByteArray.mk #[0x01]

/-- Canonical, domain-separated MAC input binding `kid` and `payload` together without
ambiguity (`macInput_injective`). -/
def macInput (kid : String) (payload : ByteArray) : ByteArray :=
  domainTag ++ encodeKid kid ++ payload

/-- `KeyedToken.macInput` is injective in `(kid, payload)`, preventing key-ID substitution attacks. -/
theorem macInput_injective {kid₁ kid₂ : String} {p₁ p₂ : ByteArray}
    (h : macInput kid₁ p₁ = macInput kid₂ p₂) : kid₁ = kid₂ ∧ p₁ = p₂ := by
  have hlist : (macInput kid₁ p₁).data.toList = (macInput kid₂ p₂).data.toList := by
    rw [h]
  simp only [macInput, domainTag, ByteArray.data_append, Array.toList_append,
    List.cons_append, List.nil_append, List.cons.injEq, true_and] at hlist
  have hdec := congrArg (Schema.scalar .string).decodeBinaryBytes hlist
  simp only [encodeKid, Schema.encodeBinary, List.toList_toArray,
    Schema.decodeBinaryBytes_encodeBinaryBytes, Except.ok.injEq, Prod.mk.injEq] at hdec
  refine ⟨hdec.1, ?_⟩
  cases p₁; cases p₂
  simp only [ByteArray.mk.injEq]
  exact congrArg List.toArray hdec.2

/-- Domain separation: no `KeyedToken` MAC preimage can equal any `Sealer.hmac` MAC preimage. -/
theorem domain_separation_disjoint (kid : String) (p₁ p₂ : ByteArray) :
    macInput kid p₁ ≠ Sealer.macInput p₂ := by
  intro h
  have h0 := congrArg (fun bs : ByteArray ↦ bs.data.toList.head?) h
  simp [macInput, domainTag, Sealer.macInput, Sealer.domainTag] at h0

/-- Default upper bound on serialized `KeyedToken` text length (bytes) before parsing. -/
def defaultMaxTokenBytes : Nat := 65536

/-- Default upper bound on binary-encoded `kid` length (bytes) before decoding. -/
def defaultMaxKidBytes : Nat := 128

/-- Decode `kid` with strict pre-decode size, varint-length, and string-length bounds to prevent
quadratic bignum shifts on both the outer length and inner character codepoint varints. -/
def decodeKidBounded (bs : ByteArray) (maxKidBytes : Nat := defaultMaxKidBytes) :
    Except DecodeError String :=
  if bs.size > maxKidBytes then
    throw (.parseError "keyed token kid" "kid exceeds allowed size")
  else
    (Schema.scalar .string).decodeBinaryBounded bs
      { maxVarintBytes := 10, maxStringLen := maxKidBytes, maxBytesLen := maxKidBytes }

/-- Compact text form `b64url(encodeKid kid) "." b64url(payload) "." b64url(tag)`. -/
def toText (t : KeyedToken) : String :=
  base64UrlEncode (encodeKid t.kid) ++ "." ++
    base64UrlEncode t.payload ++ "." ++
    base64UrlEncode t.tag

/-- Parse the compact dot-separated text form of a `KeyedToken`, rejecting extra `.`
separators. -/
def ofText (s : String) : Except DecodeError KeyedToken :=
  match s.toList.span (· ≠ '.') with
  | (kidEnc, '.' :: rest) =>
    match rest.span (· ≠ '.') with
    | (payloadEnc, '.' :: tagEnc) =>
      if '.' ∈ tagEnc then
        throw (.parseError "keyed token" s)
      else do
        let kidBytes ← base64UrlDecode (String.ofList kidEnc)
        let kid ← decodeKid kidBytes
        let payload ← base64UrlDecode (String.ofList payloadEnc)
        let tag ← base64UrlDecode (String.ofList tagEnc)
        pure ⟨kid, payload, tag⟩
    | _ => throw (.parseError "keyed token" s)
  | _ => throw (.parseError "keyed token" s)

/-- Parse a `KeyedToken` from untrusted text while enforcing raw token length and `kid` bounds
before invoking binary `kid` decoding or MAC verification. -/
def ofTextBounded (s : String) (maxKidBytes : Nat := defaultMaxKidBytes)
    (maxTokenBytes : Nat := defaultMaxTokenBytes) : Except DecodeError KeyedToken :=
  if s.utf8ByteSize > maxTokenBytes then
    throw (.parseError "keyed token" "token exceeds maximum size")
  else
    match s.toList.span (· ≠ '.') with
    | (kidEnc, '.' :: rest) =>
      match rest.span (· ≠ '.') with
      | (payloadEnc, '.' :: tagEnc) =>
        if '.' ∈ tagEnc || kidEnc.length > ((maxKidBytes + 2) / 3) * 4 then
          throw (.parseError "keyed token" "malformed or oversized keyed token")
        else do
          let kidBytes ← base64UrlDecode (String.ofList kidEnc)
          let kid ← decodeKidBounded kidBytes maxKidBytes
          let payload ← base64UrlDecode (String.ofList payloadEnc)
          let tag ← base64UrlDecode (String.ofList tagEnc)
          pure ⟨kid, payload, tag⟩
      | _ => throw (.parseError "keyed token" "malformed keyed token")
    | _ => throw (.parseError "keyed token" "malformed keyed token")

/-- Kernel-verified round-trip soundness for `KeyedToken.ofText ∘ KeyedToken.toText`. -/
@[simp] theorem ofText_toText (t : KeyedToken) :
    ofText t.toText = .ok t := by
  have hlist : t.toText.toList =
      base64UrlEncodeBytes (encodeKid t.kid).data.toList ++
        '.' :: (base64UrlEncodeBytes t.payload.data.toList ++
          '.' :: base64UrlEncodeBytes t.tag.data.toList) := by
    simp [toText, base64UrlEncode, String.toList_append, List.append_assoc]
  have hspan1 := SealedToken.span_ne_dot
    (ys := base64UrlEncodeBytes t.payload.data.toList ++
      '.' :: base64UrlEncodeBytes t.tag.data.toList)
    (SealedToken.dot_not_mem_base64UrlEncodeBytes (encodeKid t.kid).data.toList)
  have hspan2 := SealedToken.span_ne_dot
    (ys := base64UrlEncodeBytes t.tag.data.toList)
    (SealedToken.dot_not_mem_base64UrlEncodeBytes t.payload.data.toList)
  have hnoDot := SealedToken.dot_not_mem_base64UrlEncodeBytes t.tag.data.toList
  have hdec (bs : ByteArray) :
      base64UrlDecode (String.ofList (base64UrlEncodeBytes bs.data.toList)) = .ok bs :=
    base64UrlDecode_base64UrlEncode bs
  simp [ofText, hlist, hspan1, hspan2, hnoDot, hdec, bind, Except.bind, pure, Except.pure]

end KeyedToken

namespace Sealer

variable {C : Type u} {E : Type v}

/-- Key-ring HMAC-SHA256 sealer authenticating `(kid, payload)` together with a uniform
`.error .badTag` rejection for unknown `kid`s and `constantTimeEq` tag comparison. On unknown
`kid`, unconditionally computes `hmacSha256` and `constantTimeEq` against `activeKey` before
branching on `found`. -/
def hmacKeyRing (kr : KeyRing) (codec : ByteCodec C E) :
    Sealer C KeyedToken Unit (SealError E) where
  mint c _ :=
    let payload := codec.encode c
    ⟨kr.activeKid, payload, hmacSha256 kr.activeKey (KeyedToken.macInput kr.activeKid payload)⟩
  verify t :=
    let macInput := KeyedToken.macInput t.kid t.payload
    let (found, key) := match kr.lookup t.kid with
      | some k => (true, k)
      | none => (false, kr.activeKey)
    let tagOk := constantTimeEq t.tag (hmacSha256 key macInput)
    if tagOk && found then
      (codec.decode t.payload).mapError .badPayload
    else
      .error .badTag

instance (kr : KeyRing) (codec : ByteCodec C E) [codec.Lawful] :
    (hmacKeyRing kr codec).Lawful where
  verify_mint c _ := by
    simp [hmacKeyRing, Except.mapError]

/-- Exact acceptance characterization for `Sealer.hmacKeyRing`. -/
theorem hmacKeyRing_verify_eq_ok_iff {kr : KeyRing} {codec : ByteCodec C E}
    {t : KeyedToken} {c : C} :
    (hmacKeyRing kr codec).verify t = .ok c ↔
      ∃ key, kr.lookup t.kid = some key ∧
        t.tag = hmacSha256 key (KeyedToken.macInput t.kid t.payload) ∧
        codec.decode t.payload = .ok c := by
  cases hl : kr.lookup t.kid with
  | none => simp [hmacKeyRing, hl]
  | some key =>
    by_cases ht : t.tag = hmacSha256 key (KeyedToken.macInput t.kid t.payload) <;>
      cases hd : codec.decode t.payload <;>
      simp [hmacKeyRing, hl, ht, hd, Except.mapError]

/-- Rotating a `KeyRing` to a distinct `newKid` preserves verification of every token minted
under the previous ring. -/
theorem hmacKeyRing_rotate_verifies_old (kr : KeyRing) {newKid : String} (newKey : ByteArray)
    (codec : ByteCodec C E) [codec.Lawful] (hne : kr.activeKid ≠ newKid) (c : C) :
    (hmacKeyRing (kr.rotate newKid newKey) codec).verify ((hmacKeyRing kr codec).mint c ()) =
      .ok c := by
  have hlook : (kr.rotate newKid newKey).lookup kr.activeKid = some kr.activeKey := by
    rw [kr.lookup_rotate_old newKey hne, kr.lookup_active]
  simp [hmacKeyRing, hlook, Except.mapError]

end Sealer

end PolyFunServer.Seal
