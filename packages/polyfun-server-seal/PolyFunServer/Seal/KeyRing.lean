module

public import PolyFunServer.Seal.Sealer

/-!
# Generic key-ring rotation and keyed MAC/HMAC-SHA256 tokens

Extends `PolyFunServer.Seal` with key-ID rotation reusable across both symmetric (`KeyRing`) and
asymmetric (sign/verify key pair) token schemes:

* `HasVerifyKey SignKey VerifyKey`: projection from signing key to verifying key (without `outParam`
  to avoid typeclass diamonds).
* `GenericKeyRing Kid SignKey VerifyKey`: active `(activeKid, activeKey)` plus `retiredKeys`, with
  `DistinctKids`, `hasDistinctKids`, `ofEntries?`, `rotate`, `rotate?`, `prune`, and
  `toVerifyRing`, plus rotation-preservation theorems proved once.
* `KeyRing`: symmetric specialization `GenericKeyRing String ByteArray ByteArray`.
* `KeyedToken`: carries `(kid, payload, tag)` with kernel-verified base64url text round-trip.
* `Sealer.ofMacKeyRing` and `Sealer.hmacKeyRing`: authenticate `(kid, payload)` together under a
  domain-separated, length-prefixed MAC input (`macInput_injective`), returning uniform
  `.error .badTag` for unknown `kid`s.
-/

@[expose] public section

universe u v w

namespace PolyFunServer.Seal

open PolyFunServer.Schema

/-- Project a signing key to its corresponding verification key. Intentionally avoids `outParam`
so symmetric (`HasVerifyKey K K`) and asymmetric instances never form a diamond. -/
class HasVerifyKey (SignKey : Type v) (VerifyKey : Type w) where
  /-- Extract the verifying key corresponding to `sk`. -/
  verifyKey : SignKey → VerifyKey

instance {K : Type u} : HasVerifyKey K K where
  verifyKey := id

/-- Generic key ring supporting zero-downtime rotation for symmetric or asymmetric key types. -/
structure GenericKeyRing (Kid : Type u) (SignKey : Type v) (VerifyKey : Type w) where
  /-- Key identifier used for minting new tokens. -/
  activeKid : Kid
  /-- Active signing (or verifying) key corresponding to `activeKid`. -/
  activeKey : SignKey
  /-- Previously active `(kid, verifyKey)` pairs still accepted during verification. -/
  retiredKeys : List (Kid × VerifyKey) := []

namespace GenericKeyRing

variable {Kid : Type u} {SignKey : Type v} {VerifyKey : Type w}

/-- Construct a single-key ring with no retired keys. -/
def single (kid : Kid) (key : SignKey) : GenericKeyRing Kid SignKey VerifyKey := ⟨kid, key, []⟩

/-- Remove a retired key identifier from `retiredKeys`. -/
def prune [BEq Kid] (kr : GenericKeyRing Kid SignKey VerifyKey) (kid : Kid) :
    GenericKeyRing Kid SignKey VerifyKey :=
  { kr with retiredKeys := kr.retiredKeys.filter fun p ↦ p.1 != kid }

/-- Predicate stating that `activeKid` and all retired key IDs are pairwise distinct. -/
def DistinctKids (kr : GenericKeyRing Kid SignKey VerifyKey) : Prop :=
  (kr.activeKid :: kr.retiredKeys.map Prod.fst).Nodup

/-- Decidable check that all key IDs in `xs` are pairwise distinct. -/
def listNodupB [BEq Kid] : List Kid → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNodupB xs

/-- Soundness and completeness of `listNodupB`. -/
theorem listNodupB_eq_true_iff [BEq Kid] [LawfulBEq Kid] (xs : List Kid) :
    listNodupB xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [listNodupB]
  | cons x xs ih => simp [listNodupB, ih, List.nodup_cons]

/-- Computable check for `DistinctKids`. -/
def hasDistinctKids [BEq Kid] (kr : GenericKeyRing Kid SignKey VerifyKey) : Bool :=
  listNodupB (kr.activeKid :: kr.retiredKeys.map Prod.fst)

/-- `hasDistinctKids` holds iff `DistinctKids` holds. -/
theorem hasDistinctKids_iff_distinctKids [BEq Kid] [LawfulBEq Kid]
    (kr : GenericKeyRing Kid SignKey VerifyKey) : kr.hasDistinctKids = true ↔ kr.DistinctKids :=
  listNodupB_eq_true_iff _

/-- Construct a key ring only when all key identifiers are pairwise distinct. -/
def ofEntries? [BEq Kid] (activeKid : Kid) (activeKey : SignKey)
    (retiredKeys : List (Kid × VerifyKey) := []) : Option (GenericKeyRing Kid SignKey VerifyKey) :=
  let kr : GenericKeyRing Kid SignKey VerifyKey := ⟨activeKid, activeKey, retiredKeys⟩
  if kr.hasDistinctKids then some kr else none

/-- Any ring returned by `ofEntries?` has pairwise distinct key IDs. -/
theorem distinctKids_of_ofEntries?_eq_some [BEq Kid] [LawfulBEq Kid]
    {activeKid : Kid} {activeKey : SignKey} {retiredKeys : List (Kid × VerifyKey)}
    {kr : GenericKeyRing Kid SignKey VerifyKey}
    (h : ofEntries? activeKid activeKey retiredKeys = some kr) : kr.DistinctKids := by
  dsimp only [ofEntries?] at h; split at h
  · cases h; exact (hasDistinctKids_iff_distinctKids _).mp ‹_›
  · contradiction

/-- A single-key ring always has distinct key IDs. -/
theorem distinctKids_single (kid : Kid) (key : SignKey) :
    (single (VerifyKey := VerifyKey) kid key).DistinctKids := by simp [DistinctKids, single]

/-- Pruning a retired key ID preserves `DistinctKids`. -/
theorem distinctKids_prune [BEq Kid] {kr : GenericKeyRing Kid SignKey VerifyKey} (kid : Kid)
    (hd : kr.DistinctKids) : (kr.prune kid).DistinctKids := by
  simp only [DistinctKids, prune, List.nodup_cons] at hd ⊢
  have hsub : List.Sublist ((kr.retiredKeys.filter fun p ↦ p.1 != kid).map Prod.fst)
      (kr.retiredKeys.map Prod.fst) := List.filter_sublist.map Prod.fst
  exact ⟨fun hm ↦ hd.1 (hsub.subset hm), hd.2.sublist hsub⟩

section WithVerifyKey

variable [HasVerifyKey SignKey VerifyKey]

/-- Project a signing key ring to its least-privilege verification-only view. -/
def toVerifyRing (kr : GenericKeyRing Kid SignKey VerifyKey) :
    GenericKeyRing Kid VerifyKey VerifyKey :=
  ⟨kr.activeKid, HasVerifyKey.verifyKey kr.activeKey, kr.retiredKeys⟩

/-- Rotate to a new active `(newKid, newKey)`, demoting the old active verifying key into
`retiredKeys`. Use `rotate?` to reject duplicate key IDs dynamically. -/
def rotate (kr : GenericKeyRing Kid SignKey VerifyKey) (newKid : Kid) (newKey : SignKey) :
    GenericKeyRing Kid SignKey VerifyKey :=
  ⟨newKid, newKey, (kr.activeKid, HasVerifyKey.verifyKey kr.activeKey) :: kr.retiredKeys⟩

/-- Rotating to a fresh `newKid` preserves `DistinctKids`. -/
theorem distinctKids_rotate {kr : GenericKeyRing Kid SignKey VerifyKey} {newKid : Kid}
    (newKey : SignKey) (hd : kr.DistinctKids)
    (hfresh : newKid ∉ kr.activeKid :: kr.retiredKeys.map Prod.fst) :
    (kr.rotate newKid newKey).DistinctKids := by
  simp only [DistinctKids, rotate, List.map_cons, List.nodup_cons] at hd ⊢
  exact ⟨hfresh, hd⟩

variable [BEq Kid]

/-- Look up the verifying key for `kid`, checking `activeKid` first and then `retiredKeys`. -/
def lookup (kr : GenericKeyRing Kid SignKey VerifyKey) (kid : Kid) : Option VerifyKey :=
  if kid == kr.activeKid then some (HasVerifyKey.verifyKey kr.activeKey)
  else (kr.retiredKeys.find? fun p ↦ p.1 == kid).map (·.2)

/-- Check whether `kid` is already present as `activeKid` or in `retiredKeys`. -/
def containsKid (kr : GenericKeyRing Kid SignKey VerifyKey) (kid : Kid) : Bool :=
  (kr.lookup kid).isSome

/-- Rotate to a new active `(newKid, newKey)`, returning `none` if `newKid` already exists. -/
def rotate? (kr : GenericKeyRing Kid SignKey VerifyKey) (newKid : Kid) (newKey : SignKey) :
    Option (GenericKeyRing Kid SignKey VerifyKey) :=
  if kr.containsKid newKid then none else some (kr.rotate newKid newKey)

/-- Projecting to the verification-only ring preserves every key lookup. -/
@[simp] theorem lookup_toVerifyRing (kr : GenericKeyRing Kid SignKey VerifyKey) (kid : Kid) :
    kr.toVerifyRing.lookup kid = kr.lookup kid := rfl

/-- Looking up `kr.activeKid` returns the verification form of `kr.activeKey`. -/
@[simp] theorem lookup_active [ReflBEq Kid] (kr : GenericKeyRing Kid SignKey VerifyKey) :
    kr.lookup kr.activeKid = some (HasVerifyKey.verifyKey kr.activeKey) := by simp [lookup]

/-- Looking up `newKid` immediately after rotation returns the verification form of `newKey`. -/
@[simp] theorem lookup_rotate_active [ReflBEq Kid] (kr : GenericKeyRing Kid SignKey VerifyKey)
    (newKid : Kid) (newKey : SignKey) :
    (kr.rotate newKid newKey).lookup newKid = some (HasVerifyKey.verifyKey newKey) := by
  simp [rotate, lookup]

/-- After rotating to a distinct `newKid`, any previously resolvable `oldKid` keeps its key. -/
theorem lookup_rotate_old [LawfulBEq Kid] (kr : GenericKeyRing Kid SignKey VerifyKey)
    {newKid oldKid : Kid} (newKey : SignKey) (hne : oldKid ≠ newKid) :
    (kr.rotate newKid newKey).lookup oldKid = kr.lookup oldKid := by
  have hbeq : (oldKid == newKid) = false := beq_eq_false_iff_ne.mpr hne
  simp only [rotate, lookup, hbeq, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
  by_cases hold : oldKid = kr.activeKid
  · subst hold; simp
  · simp [beq_eq_false_iff_ne.mpr (Ne.symm hold), beq_eq_false_iff_ne.mpr hold]

end WithVerifyKey

end GenericKeyRing

/-- Symmetric signing key ring supporting zero-downtime key rotation. -/
abbrev KeyRing : Type := GenericKeyRing String ByteArray ByteArray

namespace KeyRing

/-- Construct a single-key ring with no retired keys. -/
abbrev single (kid : String) (key : ByteArray) : KeyRing := GenericKeyRing.single kid key

/-- Construct a symmetric `KeyRing` rejecting duplicate key identifiers. -/
abbrev ofEntries? (activeKid : String) (activeKey : ByteArray)
    (retiredKeys : List (String × ByteArray) := []) : Option KeyRing :=
  GenericKeyRing.ofEntries? activeKid activeKey retiredKeys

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

/-- Encode `kid` canonically into bytes for domain-separated MAC input framing. -/
def encodeKid (kid : String) : ByteArray :=
  (Schema.scalar .string).encodeBinary kid

/-- Domain-separation tag byte distinguishing `KeyedToken` MAC inputs from raw `Sealer.hmac`
payloads even if a caller accidentally shares key bytes. -/
def domainTag : ByteArray := ByteArray.mk #[0x01]

/-- Canonical, domain-separated MAC input binding `kid` and `payload` together without
ambiguity (`macInput_injective`). -/
def macInput (kid : String) (payload : ByteArray) : ByteArray :=
  domainTag ++ encodeKid kid ++ payload

/-- `KeyedToken.macInput` is injective in `(kid, payload)`, preventing key-ID substitution. -/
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

/-- Default upper bound on UTF-8 `kid` length (bytes) before decoding. -/
def defaultMaxKidBytes : Nat := 128

/-- Compact text form `b64url(utf8(kid)) "." b64url(payload) "." b64url(tag)`. -/
def toText (t : KeyedToken) : String :=
  base64UrlEncode t.kid.toUTF8 ++ "." ++
    base64UrlEncode t.payload ++ "." ++
    base64UrlEncode t.tag

/-- Parse a dot-separated `KeyedToken`, optionally enforcing raw token and `kid` bounds before
base64url/UTF-8 decoding or MAC verification. -/
def ofTextWith (bounds? : Option (Nat × Nat)) (s : String) :
    Except DecodeError KeyedToken := do
  if let some (_, maxTokenBytes) := bounds? then
    if s.utf8ByteSize > maxTokenBytes then
      throw (.parseError "keyed token" "token exceeds maximum size")
  let (kidEnc, '.' :: rest) := s.toList.span (· ≠ '.')
    | throw (.parseError "keyed token" "malformed keyed token")
  let (payloadEnc, '.' :: tagEnc) := rest.span (· ≠ '.')
    | throw (.parseError "keyed token" "malformed keyed token")
  if '.' ∈ tagEnc then throw (.parseError "keyed token" "malformed keyed token")
  if let some (maxKidBytes, _) := bounds? then
    if kidEnc.length > ((maxKidBytes + 2) / 3) * 4 then
      throw (.parseError "keyed token" "oversized keyed token kid")
  let kidBytes ← base64UrlDecode (String.ofList kidEnc)
  if let some (maxKidBytes, _) := bounds? then
    if kidBytes.size > maxKidBytes then
      throw (.parseError "keyed token kid" "kid exceeds allowed size")
  let some kid := String.fromUTF8? kidBytes
    | throw (.parseError "keyed token kid" "invalid UTF-8")
  pure ⟨kid, ← base64UrlDecode (String.ofList payloadEnc),
    ← base64UrlDecode (String.ofList tagEnc)⟩

/-- Parse a `KeyedToken` from untrusted text enforcing raw token length and `kid` bounds before
decoding `kid` or verifying the MAC. -/
def ofText (s : String) (maxKidBytes : Nat := defaultMaxKidBytes)
    (maxTokenBytes : Nat := defaultMaxTokenBytes) : Except DecodeError KeyedToken :=
  ofTextWith (some (maxKidBytes, maxTokenBytes)) s

/-- Parse a `KeyedToken` without length limits (internal/testing only; never use on untrusted
headers). -/
def ofTextUnbounded (s : String) : Except DecodeError KeyedToken := ofTextWith none s

private theorem length_base64UrlEncodeBytes_le :
    ∀ xs : List UInt8, (base64UrlEncodeBytes xs).length ≤ ((xs.length + 2) / 3) * 4
  | [] => by simp [base64UrlEncodeBytes]
  | [_] => by simp [base64UrlEncodeBytes]
  | [_, _] => by simp [base64UrlEncodeBytes]
  | _ :: _ :: _ :: rest => by
    have ih := length_base64UrlEncodeBytes_le rest
    simp only [base64UrlEncodeBytes, List.length_cons] at ih ⊢; omega

private theorem ofTextWith_toText (t : KeyedToken) (bounds? : Option (Nat × Nat))
    (hbounds : ∀ maxK maxT, bounds? = some (maxK, maxT) →
      t.toText.utf8ByteSize ≤ maxT ∧ t.kid.toUTF8.size ≤ maxK) :
    ofTextWith bounds? t.toText = .ok t := by
  have hlist : t.toText.toList =
      base64UrlEncodeBytes t.kid.toUTF8.data.toList ++
        '.' :: (base64UrlEncodeBytes t.payload.data.toList ++
          '.' :: base64UrlEncodeBytes t.tag.data.toList) := by
    simp [toText, base64UrlEncode, String.toList_append, List.append_assoc]
  have hspan1 := SealedToken.span_ne_dot
    (ys := base64UrlEncodeBytes t.payload.data.toList ++
      '.' :: base64UrlEncodeBytes t.tag.data.toList)
    (SealedToken.dot_not_mem_base64UrlEncodeBytes t.kid.toUTF8.data.toList)
  have hspan2 := SealedToken.span_ne_dot
    (ys := base64UrlEncodeBytes t.tag.data.toList)
    (SealedToken.dot_not_mem_base64UrlEncodeBytes t.payload.data.toList)
  have hnoDot := SealedToken.dot_not_mem_base64UrlEncodeBytes t.tag.data.toList
  have hdec (bs : ByteArray) :
      base64UrlDecode (String.ofList (base64UrlEncodeBytes bs.data.toList)) = .ok bs :=
    base64UrlDecode_base64UrlEncode bs
  have hutf8 : String.fromUTF8? t.kid.toByteArray = some t.kid := by
    simp only [String.fromUTF8?, t.kid.isValidUTF8, ↓reduceDIte]; rfl
  simp only [String.toUTF8_eq_toByteArray] at hlist hspan1
  cases bounds? with
  | none =>
    simp [ofTextWith, hlist, hspan1, hspan2, hnoDot, hdec, hutf8,
      bind, Except.bind, pure, Except.pure]
  | some p =>
    obtain ⟨htok, hkid⟩ := hbounds p.1 p.2 rfl
    simp only [String.toUTF8_eq_toByteArray] at hkid
    have h1 := length_base64UrlEncodeBytes_le t.kid.toByteArray.data.toList
    have hsz : t.kid.toByteArray.data.toList.length ≤ p.1 := by
      rw [Array.length_toList]; exact hkid
    have hKidEnc : ¬((p.1 + 2) / 3) * 4 <
        (base64UrlEncodeBytes t.kid.toByteArray.data.toList).length :=
      Nat.not_lt_of_ge (Nat.le_trans h1 (Nat.mul_le_mul_right 4 (Nat.div_le_div_right (by omega))))
    simp [ofTextWith, Nat.not_lt_of_ge htok, hlist, hspan1, hspan2, hnoDot, hKidEnc, hdec,
      hutf8, bind, Except.bind, pure, Except.pure]
    exact hkid

/-- Kernel-verified round-trip soundness for `KeyedToken.ofTextUnbounded`. -/
@[simp] theorem ofTextUnbounded_toText (t : KeyedToken) : ofTextUnbounded t.toText = .ok t :=
  ofTextWith_toText t none (by simp)

/-- Kernel-verified round-trip soundness for `KeyedToken.ofText` whenever the serialized token and
UTF-8 `kid` satisfy the configured byte limits. -/
theorem ofText_toText (t : KeyedToken)
    (maxKidBytes : Nat := defaultMaxKidBytes) (maxTokenBytes : Nat := defaultMaxTokenBytes)
    (htok : t.toText.utf8ByteSize ≤ maxTokenBytes)
    (hkid : t.kid.toUTF8.size ≤ maxKidBytes) :
    ofText t.toText maxKidBytes maxTokenBytes = .ok t :=
  ofTextWith_toText t (some (maxKidBytes, maxTokenBytes)) fun _ _ h ↦ by
    cases h; exact ⟨htok, hkid⟩

end KeyedToken

/-- Bounded-by-default text codec for key-ID-tagged `KeyedToken`, enforcing raw token and `kid`
limits before decoding `kid` or verifying the MAC. -/
def TokenTextCodec.keyedToken (maxKidBytes : Nat := KeyedToken.defaultMaxKidBytes)
    (maxTokenBytes : Nat := KeyedToken.defaultMaxTokenBytes) : TokenTextCodec KeyedToken where
  toText := KeyedToken.toText
  ofText s := (KeyedToken.ofText s maxKidBytes maxTokenBytes).mapError reprStr

instance (maxKidBytes maxTokenBytes : Nat) :
    (TokenTextCodec.keyedToken maxKidBytes maxTokenBytes).BoundedLawful
      (fun t ↦ t.toText.utf8ByteSize ≤ maxTokenBytes ∧ t.kid.toUTF8.size ≤ maxKidBytes) where
  ofText_toText t h := by
    simp [TokenTextCodec.keyedToken, KeyedToken.ofText_toText t maxKidBytes maxTokenBytes h.1 h.2,
      Except.mapError]

/-- Unbounded text codec for `KeyedToken` (internal/testing only; never use on untrusted input). -/
def TokenTextCodec.keyedTokenUnbounded : TokenTextCodec KeyedToken where
  toText := KeyedToken.toText
  ofText s := (KeyedToken.ofTextUnbounded s).mapError reprStr

instance : TokenTextCodec.keyedTokenUnbounded.Lawful where
  ofText_toText t := by
    simp [TokenTextCodec.keyedTokenUnbounded, KeyedToken.ofTextUnbounded_toText, Except.mapError]

namespace Sealer

variable {C : Type u} {E : Type v}

/-- Generic key-ring MAC sealer authenticating `(kid, payload)` together with uniform
`.error .badTag` rejection for unknown `kid`s. Unconditionally evaluates `B.mac` and `B.eqTag`
against `activeKey` on unknown `kid` before branching on `found`. -/
def ofMacKeyRing (B : MacBackend) (kr : KeyRing) (codec : ByteCodec C E) :
    Sealer C KeyedToken Unit (SealError E) where
  mint c _ :=
    let payload := codec.encode c
    ⟨kr.activeKid, payload, B.mac kr.activeKey (KeyedToken.macInput kr.activeKid payload)⟩
  verify t :=
    let macInput := KeyedToken.macInput t.kid t.payload
    let (found, key) := match kr.lookup t.kid with
      | some k => (true, k)
      | none => (false, kr.activeKey)
    let tagOk := B.eqTag t.tag (B.mac key macInput)
    if tagOk && found then (codec.decode t.payload).mapError .badPayload else .error .badTag

instance (B : MacBackend) (kr : KeyRing) (codec : ByteCodec C E) [B.Lawful] [codec.Lawful] :
    (ofMacKeyRing B kr codec).Lawful where
  verify_mint c _ := by
    simp [ofMacKeyRing, MacBackend.Lawful.eqTag_eq_true, Except.mapError, HasVerifyKey.verifyKey]

/-- Exact acceptance characterization for `Sealer.ofMacKeyRing` with a lawful `MacBackend`. -/
theorem ofMacKeyRing_verify_eq_ok_iff {B : MacBackend} [B.Lawful] {kr : KeyRing}
    {codec : ByteCodec C E} {t : KeyedToken} {c : C} :
    (ofMacKeyRing B kr codec).verify t = .ok c ↔
      ∃ key, kr.lookup t.kid = some key ∧
        t.tag = B.mac key (KeyedToken.macInput t.kid t.payload) ∧
        codec.decode t.payload = .ok c := by
  cases hl : kr.lookup t.kid with
  | none => simp [ofMacKeyRing, hl]
  | some key =>
    by_cases ht : t.tag = B.mac key (KeyedToken.macInput t.kid t.payload) <;>
      cases hd : codec.decode t.payload <;>
      simp [ofMacKeyRing, MacBackend.Lawful.eqTag_eq_true, hl, ht, hd, Except.mapError]

/-- Rotating a `KeyRing` to a distinct `newKid` preserves verification of previously minted
tokens under any lawful `MacBackend`. -/
theorem ofMacKeyRing_rotate_verifies_old (B : MacBackend) [B.Lawful] (kr : KeyRing)
    {newKid : String} (newKey : ByteArray) (codec : ByteCodec C E) [codec.Lawful]
    (hne : kr.activeKid ≠ newKid) (c : C) :
    (ofMacKeyRing B (kr.rotate newKid newKey) codec).verify
      ((ofMacKeyRing B kr codec).mint c ()) = .ok c := by
  have hlook : (kr.rotate newKid newKey).lookup kr.activeKid = some kr.activeKey := by
    rw [kr.lookup_rotate_old newKey hne, kr.lookup_active]; rfl
  simp [ofMacKeyRing, MacBackend.Lawful.eqTag_eq_true, hlook, Except.mapError]

/-- Pure-Lean key-ring HMAC-SHA256 sealer authenticating `(kid, payload)` together. -/
def hmacKeyRing (kr : KeyRing) (codec : ByteCodec C E) : Sealer C KeyedToken Unit (SealError E) :=
  ofMacKeyRing .pureHmacSha256 kr codec

instance (kr : KeyRing) (codec : ByteCodec C E) [codec.Lawful] : (hmacKeyRing kr codec).Lawful :=
  inferInstanceAs (ofMacKeyRing .pureHmacSha256 kr codec).Lawful

/-- Exact acceptance characterization for `Sealer.hmacKeyRing`. -/
theorem hmacKeyRing_verify_eq_ok_iff {kr : KeyRing} {codec : ByteCodec C E}
    {t : KeyedToken} {c : C} :
    (hmacKeyRing kr codec).verify t = .ok c ↔
      ∃ key, kr.lookup t.kid = some key ∧
        t.tag = hmacSha256 key (KeyedToken.macInput t.kid t.payload) ∧
        codec.decode t.payload = .ok c :=
  ofMacKeyRing_verify_eq_ok_iff

/-- Rotating a `KeyRing` to a distinct `newKid` preserves verification of every token minted
under the previous ring. -/
theorem hmacKeyRing_rotate_verifies_old (kr : KeyRing) {newKid : String} (newKey : ByteArray)
    (codec : ByteCodec C E) [codec.Lawful] (hne : kr.activeKid ≠ newKid) (c : C) :
    (hmacKeyRing (kr.rotate newKid newKey) codec).verify ((hmacKeyRing kr codec).mint c ()) =
      .ok c :=
  ofMacKeyRing_rotate_verifies_old .pureHmacSha256 kr newKey codec hne c

end Sealer

end PolyFunServer.Seal
