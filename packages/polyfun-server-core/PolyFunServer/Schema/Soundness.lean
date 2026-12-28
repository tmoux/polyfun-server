module

public import Init.Data.Nat.ToString
public import Init.Data.String.Lemmas.Intercalate
public import Std.Data.TreeMap.Raw.Lemmas
public import Std.Data.TreeMap.Raw.WF
public import PolyFunServer.Schema.Classes

/-!
# Codec round-trip and injectivity soundness theorems

This module proves kernel-checked round-trip and injectivity theorems for:

* RFC 3986 percent-encoding (`percentDecode_percentEncode`)
* Exact path-segment rendering/parsing (`parsePathSegments_renderPathSegments`)
* Unpadded RFC 4648 §5 base64url (`base64UrlDecode_base64UrlEncode`)
* Scalar text and JSON codecs (`Scalar.decodeText_encodeText`,
  `Scalar.decodeJson_encodeJson`)
* Structured `Schema` JSON codecs (`Schema.decodeJson_encodeJson`), including
  arbitrary nested `Option`s and `Option Unit`
* `LawfulHasAtom` and `LawfulHasSchema` round-trip and `toWire` injectivity
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

/-! ## Hexadecimal and RFC 3986 percent-encoding soundness -/

private theorem char_ofNat_toNat_lt_128 {n : Nat} (hn : n < 128) :
    (Char.ofNat n).toNat = n := by
  have : ∀ k : Fin 128, (Char.ofNat k.val).toNat = k.val := by decide
  exact this ⟨n, hn⟩

@[simp] theorem hexVal_hexDigit {n : Nat} (hn : n < 16) : hexVal? (hexDigit n) = some n := by
  have : ∀ k : Fin 16, hexVal? (hexDigit k.val) = some k.val := by decide
  exact this ⟨n, hn⟩

theorem isUnreserved_spec (b : UInt8) (h : isUnreserved b = true) :
    b.toNat < 128 ∧ Char.ofNat b.toNat ≠ '%' ∧ Char.ofNat b.toNat ≠ '/' := by
  unfold isUnreserved at h
  have hnat : b.toNat < 128 ∧ b.toNat ≠ 37 ∧ b.toNat ≠ 47 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    omega
  refine ⟨hnat.1, ?_, ?_⟩
  · intro heq
    have hv := congrArg Char.toNat heq
    rw [char_ofNat_toNat_lt_128 hnat.1] at hv
    exact hnat.2.1 hv
  · intro heq
    have hv := congrArg Char.toNat heq
    rw [char_ofNat_toNat_lt_128 hnat.1] at hv
    exact hnat.2.2 hv

private theorem percentDecodeCharsAux_unreserved (c : Char) (rest : List Char) (acc : List UInt8)
    (h1 : c ≠ '%') (h2 : c.toNat < 128) :
    percentDecodeCharsAux (c :: rest) acc =
      percentDecodeCharsAux rest (UInt8.ofNat c.toNat :: acc) := by
  cases rest with
  | nil => simp [percentDecodeCharsAux, h2]
  | cons c₁ rest₁ =>
      cases rest₁ with
      | nil => simp [percentDecodeCharsAux, h2]
      | cons c₂ rest₂ => simp [percentDecodeCharsAux, h1, h2]

/-- Accumulator round-trip invariant for tail-recursive `percentDecodeCharsAux`. -/
theorem percentDecodeCharsAux_percentEncodeBytes :
    ∀ (bs acc : List UInt8),
      percentDecodeCharsAux (percentEncodeBytes bs) acc = .ok (acc.reverse ++ bs)
  | [], acc => by simp [percentEncodeBytes, percentDecodeCharsAux]
  | b :: bs, acc => by
      simp only [percentEncodeBytes]
      by_cases hu : isUnreserved b = true
      · obtain ⟨hlt, hne, _⟩ := isUnreserved_spec b hu
        have hc : (Char.ofNat b.toNat).toNat = b.toNat := char_ofNat_toNat_lt_128 hlt
        simp only [hu, ↓reduceIte]
        rw [percentDecodeCharsAux_unreserved _ _ _ hne (hc.symm ▸ hlt), hc, UInt8.ofNat_toNat,
          percentDecodeCharsAux_percentEncodeBytes bs (b :: acc)]
        simp [List.reverse_cons, List.append_assoc]
      · have huf : isUnreserved b = false := Bool.eq_false_iff.mpr hu
        have hb : b.toNat < 256 := b.toNat_lt
        simp only [huf, Bool.false_eq_true, ↓reduceIte, percentDecodeCharsAux,
          hexVal_hexDigit (show b.toNat / 16 < 16 by omega),
          hexVal_hexDigit (show b.toNat % 16 < 16 by omega)]
        have hrec : UInt8.ofNat ((b.toNat / 16) * 16 + b.toNat % 16) = b := by
          rw [show (b.toNat / 16) * 16 + b.toNat % 16 = b.toNat by omega, UInt8.ofNat_toNat]
        rw [hrec, percentDecodeCharsAux_percentEncodeBytes bs (b :: acc)]
        simp [List.reverse_cons, List.append_assoc]

theorem percentDecodeChars_percentEncodeBytes (bs : List UInt8) :
    percentDecodeChars (percentEncodeBytes bs) = .ok bs := by
  simpa [percentDecodeChars] using percentDecodeCharsAux_percentEncodeBytes bs []

private theorem fromUTF8?_toByteArray (s : String) :
    String.fromUTF8? s.toByteArray = some s := by
  simp only [String.fromUTF8?, s.isValidUTF8, ↓reduceDIte]
  rfl

/-- RFC 3986 percent-decoding is a left inverse of percent-encoding on all strings. -/
@[simp] theorem percentDecode_percentEncode (s : String) :
    percentDecode (percentEncode s) = .ok s := by
  simp only [percentDecode, percentEncode, String.toList_ofList, String.toUTF8_eq_toByteArray,
    percentDecodeChars_percentEncodeBytes, bind, Except.bind]
  have harr : ({ data := s.toByteArray.data.toList.toArray } : ByteArray) = s.toByteArray := by
    cases s.toByteArray; simp
  rw [harr, fromUTF8?_toByteArray]

/-! ## Path-segment bijection soundness -/

private theorem hexDigit_ne_slash (n : Nat) : hexDigit n ≠ '/' := by
  by_cases h : n < 16
  · have : ∀ k : Fin 16, hexDigit k.val ≠ '/' := by decide
    exact this ⟨n, h⟩
  · unfold hexDigit
    simp [show ¬ n < 10 by omega, h]

theorem slash_not_mem_percentEncodeBytes :
    ∀ bs : List UInt8, '/' ∉ percentEncodeBytes bs
  | [] => by simp [percentEncodeBytes]
  | b :: bs => by
      have ih := slash_not_mem_percentEncodeBytes bs
      simp only [percentEncodeBytes]
      by_cases hu : isUnreserved b = true
      · obtain ⟨_, _, hneSlash⟩ := isUnreserved_spec b hu
        simp only [hu, ↓reduceIte, List.mem_cons, not_or]
        exact ⟨hneSlash.symm, ih⟩
      · have huf : isUnreserved b = false := Bool.eq_false_iff.mpr hu
        simp only [huf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
        exact ⟨by decide, (hexDigit_ne_slash _).symm, (hexDigit_ne_slash _).symm, ih⟩

private theorem splitOnCharAux_append_sep (sep : Char) :
    ∀ (xs ys cur : List Char) (acc : List (List Char)), sep ∉ xs →
      splitOnCharAux sep (xs ++ sep :: ys) cur acc =
        splitOnCharAux sep ys [] ((cur.reverse ++ xs) :: acc)
  | [], ys, cur, acc, _ => by
      simp [splitOnCharAux]
  | c :: cs, ys, cur, acc, hx => by
      simp only [List.mem_cons, not_or] at hx
      have hne : (c == sep) = false := by simp [beq_eq_false_iff_ne, Ne.symm hx.1]
      rw [List.cons_append, splitOnCharAux]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [splitOnCharAux_append_sep sep cs ys (c :: cur) acc hx.2]
      simp [List.reverse_cons, List.append_assoc]

private theorem splitOnCharAux_of_not_mem (sep : Char) :
    ∀ (xs cur : List Char) (acc : List (List Char)), sep ∉ xs →
      splitOnCharAux sep xs cur acc = acc.reverse ++ [cur.reverse ++ xs]
  | [], cur, acc, _ => by simp [splitOnCharAux, List.reverse_cons]
  | c :: cs, cur, acc, hx => by
      simp only [List.mem_cons, not_or] at hx
      have hne : (c == sep) = false := by simp [beq_eq_false_iff_ne, Ne.symm hx.1]
      rw [splitOnCharAux]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [splitOnCharAux_of_not_mem sep cs (c :: cur) acc hx.2]
      simp [List.reverse_cons, List.append_assoc]

private theorem splitOnCharAux_intercalate (sep : Char) :
    ∀ (xss : List (List Char)) (acc : List (List Char)),
      xss ≠ [] →
      (∀ xs ∈ xss, sep ∉ xs) →
      splitOnCharAux sep (List.intercalate [sep] xss) [] acc = acc.reverse ++ xss
  | [], _, hne, _ => absurd rfl hne
  | [xs], acc, _, h => by
      simpa [List.intercalate] using splitOnCharAux_of_not_mem sep xs [] acc (h xs (by simp))
  | xs :: y :: ys, acc, _, h => by
      have hxs : sep ∉ xs := h xs (by simp)
      have hrest : ∀ zs ∈ y :: ys, sep ∉ zs := fun zs hz ↦ h zs (by simp [hz])
      have hcat : List.intercalate [sep] (xs :: y :: ys) =
          xs ++ sep :: List.intercalate [sep] (y :: ys) := by simp [List.intercalate]
      rw [hcat, splitOnCharAux_append_sep sep xs _ [] acc hxs]
      simpa [List.reverse_cons, List.append_assoc] using
        splitOnCharAux_intercalate sep (y :: ys) (xs :: acc) (by simp) hrest

private theorem splitOnChar_intercalate (sep : Char) (xss : List (List Char))
    (hne : xss ≠ []) (h : ∀ xs ∈ xss, sep ∉ xs) :
    splitOnChar sep (List.intercalate [sep] xss) = xss := by
  simpa [splitOnChar] using splitOnCharAux_intercalate sep xss [] hne h

/-- `parsePathSegments` is an exact left inverse of `renderPathSegments` on all
lists of strings (including `[]`, `[""]`, and strings containing `'/'` or `'%'`). -/
@[simp] theorem parsePathSegments_renderPathSegments (segs : List String) :
    parsePathSegments (renderPathSegments segs) = .ok segs := by
  cases segs with
  | nil => rfl
  | cons s ss =>
      unfold parsePathSegments renderPathSegments
      have hlist : ("/" ++ String.intercalate "/" ((s :: ss).map percentEncode)).toList =
          '/' :: List.intercalate ['/'] (((s :: ss).map percentEncode).map String.toList) := by
        rw [String.toList_append, String.toList_intercalate]
        simp
      rw [hlist]
      have hnoSlash : ∀ xs ∈ ((s :: ss).map percentEncode).map String.toList, '/' ∉ xs := by
        intro xs hx
        simp only [List.mem_map] at hx
        rcases hx with ⟨_, ⟨orig, _, rfl⟩, rfl⟩
        simpa [percentEncode] using slash_not_mem_percentEncodeBytes orig.toUTF8.data.toList
      have hsplit := splitOnChar_intercalate '/'
        (((s :: ss).map percentEncode).map String.toList) (by simp) hnoSlash
      change List.mapM (fun segChars ↦ percentDecode (String.ofList segChars))
        (splitOnChar '/'
          (List.intercalate ['/'] (((s :: ss).map percentEncode).map String.toList))) =
        .ok (s :: ss)
      rw [hsplit, List.map_map]
      exact except_list_mapM_map_ok
        (fun orig : String ↦ (percentEncode orig).toList)
        (fun cs ↦ percentDecode (String.ofList cs))
        (fun orig _ ↦ by simp [String.ofList_toList])

/-! ## Unpadded base64url soundness -/

@[simp] theorem b64UrlVal_b64UrlChar {n : Nat} (hn : n < 64) :
    b64UrlVal? (b64UrlChar n) = some n := by
  have : ∀ k : Fin 64, b64UrlVal? (b64UrlChar k.val) = some k.val := by decide
  exact this ⟨n, hn⟩

/-- Accumulator round-trip invariant for tail-recursive `base64UrlDecodeCharsAux`. -/
theorem base64UrlDecodeCharsAux_base64UrlEncodeBytes :
    ∀ (bs acc : List UInt8),
      base64UrlDecodeCharsAux (base64UrlEncodeBytes bs) acc = .ok (acc.reverse ++ bs)
  | [], acc => by simp [base64UrlEncodeBytes, base64UrlDecodeCharsAux]
  | [b₀], acc => by
      have h0 : b₀.toNat < 256 := b₀.toNat_lt
      simp only [base64UrlEncodeBytes, base64UrlDecodeCharsAux,
        b64UrlVal_b64UrlChar (show b₀.toNat / 4 < 64 by omega),
        b64UrlVal_b64UrlChar (show (b₀.toNat % 4) * 16 < 64 by omega)]
      have hp : ((b₀.toNat % 4) * 16) % 16 = 0 := by omega
      have e₀ : b₀.toNat / 4 * 4 + b₀.toNat % 4 * 16 / 16 = b₀.toNat := by omega
      rw [hp]
      simp only [beq_self_eq_true, ↓reduceIte, e₀, UInt8.ofNat_toNat, List.reverse_cons]
  | [b₀, b₁], acc => by
      have h0 : b₀.toNat < 256 := b₀.toNat_lt
      have h1 : b₁.toNat < 256 := b₁.toNat_lt
      simp only [base64UrlEncodeBytes, base64UrlDecodeCharsAux,
        b64UrlVal_b64UrlChar (show b₀.toNat / 4 < 64 by omega),
        b64UrlVal_b64UrlChar (show (b₀.toNat % 4) * 16 + b₁.toNat / 16 < 64 by omega),
        b64UrlVal_b64UrlChar (show (b₁.toNat % 16) * 4 < 64 by omega)]
      have hp : ((b₁.toNat % 16) * 4) % 4 = 0 := by omega
      have e₀ : b₀.toNat / 4 * 4 + (b₀.toNat % 4 * 16 + b₁.toNat / 16) / 16 = b₀.toNat := by omega
      have e₁ : (b₀.toNat % 4 * 16 + b₁.toNat / 16) % 16 * 16 + b₁.toNat % 16 * 4 / 4 =
          b₁.toNat := by omega
      rw [hp]
      simp only [beq_self_eq_true, ↓reduceIte, e₀, e₁, UInt8.ofNat_toNat,
        List.reverse_cons, List.append_assoc, List.singleton_append]
  | b₀ :: b₁ :: b₂ :: rest, acc => by
      have h0 : b₀.toNat < 256 := b₀.toNat_lt
      have h1 : b₁.toNat < 256 := b₁.toNat_lt
      have h2 : b₂.toNat < 256 := b₂.toNat_lt
      simp only [base64UrlEncodeBytes, base64UrlDecodeCharsAux,
        b64UrlVal_b64UrlChar (show b₀.toNat / 4 < 64 by omega),
        b64UrlVal_b64UrlChar (show (b₀.toNat % 4) * 16 + b₁.toNat / 16 < 64 by omega),
        b64UrlVal_b64UrlChar (show (b₁.toNat % 16) * 4 + b₂.toNat / 64 < 64 by omega),
        b64UrlVal_b64UrlChar (show b₂.toNat % 64 < 64 by omega)]
      have e₀ : b₀.toNat / 4 * 4 + (b₀.toNat % 4 * 16 + b₁.toNat / 16) / 16 = b₀.toNat := by omega
      have e₁ : (b₀.toNat % 4 * 16 + b₁.toNat / 16) % 16 * 16 +
          (b₁.toNat % 16 * 4 + b₂.toNat / 64) / 4 = b₁.toNat := by omega
      have e₂ : (b₁.toNat % 16 * 4 + b₂.toNat / 64) % 4 * 64 + b₂.toNat % 64 = b₂.toNat := by omega
      rw [e₀, e₁, e₂, UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat,
        base64UrlDecodeCharsAux_base64UrlEncodeBytes rest (b₂ :: b₁ :: b₀ :: acc)]
      simp [List.reverse_cons, List.append_assoc]

theorem base64UrlDecodeChars_base64UrlEncodeBytes (bs : List UInt8) :
    base64UrlDecodeChars (base64UrlEncodeBytes bs) = .ok bs := by
  simpa [base64UrlDecodeChars] using base64UrlDecodeCharsAux_base64UrlEncodeBytes bs []

/-- Unpadded base64url decoding is a left inverse of encoding on all `ByteArray`s. -/
@[simp] theorem base64UrlDecode_base64UrlEncode (bs : ByteArray) :
    base64UrlDecode (base64UrlEncode bs) = .ok bs := by
  simp only [base64UrlDecode, base64UrlEncode, String.toList_ofList,
    base64UrlDecodeChars_base64UrlEncodeBytes, Except.map]

/-! ## Scalar text and JSON codec soundness -/

private theorem toDigits_all_isDigit (n : Nat) :
    (Nat.toDigits 10 n).all Char.isDigit = true := by
  rw [List.all_eq_true]
  intro c hc
  exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc

private theorem toDigits_head_ne_dash (n : Nat) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ c ≠ '-' := by
  cases h : Nat.toDigits 10 n with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c cs =>
      refine ⟨c, cs, rfl, ?_⟩
      have hd : c.isDigit = true :=
        Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (h ▸ List.mem_cons_self)
      intro heq
      subst heq
      simp [Char.isDigit] at hd

private theorem parseStrictNat_repr (n : Nat) :
    parseStrictNat (Nat.repr n) = .ok n := by
  unfold parseStrictNat
  rw [Nat.toList_repr]
  simp [Nat.toDigits_ne_nil, toDigits_all_isDigit, Nat.ofDigitChars_ten_toDigits]

private theorem parseStrictInt_encodeIntText (i : Int) :
    parseStrictInt (encodeIntText i) = .ok i := by
  cases i with
  | ofNat m =>
      obtain ⟨c, cs, hcons, hne⟩ := toDigits_head_ne_dash m
      unfold parseStrictInt encodeIntText
      dsimp only
      rw [Nat.toList_repr, hcons]
      split
      · rename_i heq; exact absurd (List.cons.inj heq).1 hne
      · rw [← hcons]
        simp [toDigits_all_isDigit, Nat.ofDigitChars_ten_toDigits]
  | negSucc m =>
      unfold parseStrictInt encodeIntText
      have hrep : ("-" ++ Nat.repr (m + 1)).toList = '-' :: Nat.toDigits 10 (m + 1) := by
        rw [String.toList_append, Nat.toList_repr]
        rfl
      rw [hrep]
      simp [Nat.toDigits_ne_nil, toDigits_all_isDigit, Nat.ofDigitChars_ten_toDigits,
        Int.negSucc_eq]

/-- `Scalar.decodeText` is a left inverse of `Scalar.encodeText` on all scalars. -/
@[simp] theorem Scalar.decodeText_encodeText (s : Scalar) (v : s.Denote) :
    s.decodeText (s.encodeText v) = .ok v := by
  cases s with
  | unit => cases v; rfl
  | bool => cases v <;> rfl
  | nat => exact parseStrictNat_repr v
  | int => exact parseStrictInt_encodeIntText v
  | string => rfl
  | bytes => simp [Scalar.encodeText, Scalar.decodeText]

/-- `Scalar.decodeJson` is a left inverse of `Scalar.encodeJson` on all scalars. -/
@[simp] theorem Scalar.decodeJson_encodeJson (s : Scalar) (v : s.Denote) :
    s.decodeJson (s.encodeJson v) = .ok v := by
  cases s with
  | unit => cases v; rfl
  | bool => rfl
  | nat => simp [Scalar.encodeJson, Scalar.decodeJson]
  | int => simp [Scalar.encodeJson, Scalar.decodeJson]
  | string => rfl
  | bytes => simp [Scalar.encodeJson, Scalar.decodeJson]

/-! ## Structured `Schema` JSON codec soundness -/

@[simp] private theorem singleObjMap_getElem?_self (k : String) (v : Json) :
    (singleObjMap k v)[k]? = some v :=
  Std.TreeMap.Raw.getElem?_insert_self Std.TreeMap.Raw.WF.empty

@[simp] private theorem pairObjMap_getElem?_fst (k₁ : String) (v₁ : Json)
    (k₂ : String) (v₂ : Json) :
    (pairObjMap k₁ v₁ k₂ v₂)[k₁]? = some v₁ :=
  Std.TreeMap.Raw.getElem?_insert_self (Std.TreeMap.Raw.WF.insert Std.TreeMap.Raw.WF.empty)

private theorem treeMap_get?_insert_of_ne
    {m : Std.TreeMap.Raw String Json compare} (hwf : m.WF) {k₁ k₂ : String} (v : Json)
    (hne : k₁ ≠ k₂) :
    (m.insert k₁ v)[k₂]? = m[k₂]? := by
  rw [Std.TreeMap.Raw.getElem?_insert hwf]
  exact ite_eq_right fun hc ↦ hne (Std.LawfulEqCmp.eq_of_compare hc)

@[simp] private theorem pairObjMap_getElem?_snd (k₁ : String) (v₁ : Json)
    (k₂ : String) (v₂ : Json) (hne : k₁ ≠ k₂) :
    (pairObjMap k₁ v₁ k₂ v₂)[k₂]? = some v₂ := by
  rw [pairObjMap, treeMap_get?_insert_of_ne (Std.TreeMap.Raw.WF.insert Std.TreeMap.Raw.WF.empty) _
    hne]
  exact Std.TreeMap.Raw.getElem?_insert_self Std.TreeMap.Raw.WF.empty

private theorem entries_encodeTagged_ne_null :
    ∀ (vs : Entries) (v : vs.TaggedDenote), vs.encodeTagged v ≠ Json.null
  | .nil, v => nomatch v
  | .cons _ _ _ _, .inl _ => by simp [Entries.encodeTagged, mkPairObj]
  | .cons _ _ _ r, .inr vr => entries_encodeTagged_ne_null r vr

/-- A schema whose `canBeNull` flag is `false` never encodes to `Json.null`. -/
theorem Schema.encodeJson_ne_null_of_not_canBeNull :
    ∀ (s : Schema), s.canBeNull = false → ∀ (v : s.Denote), s.encodeJson v ≠ Json.null
  | .scalar .unit, h, _ => by simp [Schema.canBeNull] at h
  | .scalar .bool, _, _ => by simp [Schema.encodeJson, Scalar.encodeJson]
  | .scalar .nat, _, _ => by simp [Schema.encodeJson, Scalar.encodeJson]
  | .scalar .int, _, _ => by simp [Schema.encodeJson, Scalar.encodeJson]
  | .scalar .string, _, _ => by simp [Schema.encodeJson, Scalar.encodeJson]
  | .scalar .bytes, _, _ => by simp [Schema.encodeJson, Scalar.encodeJson]
  | .option _, h, _ => by simp [Schema.canBeNull] at h
  | .array _, _, _ => by simp [Schema.encodeJson]
  | .dict _, _, _ => by simp [Schema.encodeJson]
  | .record _, _, _ => by simp [Schema.encodeJson]
  | .tagged vars, _, v => entries_encodeTagged_ne_null vars v
  | .dynamic _, h, _ => by simp [Schema.canBeNull] at h
  | .named _ _ body, h, v =>
      Schema.encodeJson_ne_null_of_not_canBeNull body h v

private theorem entries_encodeRecordMap_wf :
    ∀ (fs : Entries) (v : fs.RecordDenote), (fs.encodeRecordMap v).WF
  | .nil, _ => Std.TreeMap.Raw.WF.empty
  | .cons _ _ _ r, (_, vr) => Std.TreeMap.Raw.WF.insert (entries_encodeRecordMap_wf r vr)

private theorem entries_get?_eq_none_of_not_mem :
    ∀ (fs : Entries) (v : fs.RecordDenote) (k : String),
      k ∉ fs.names → (fs.encodeRecordMap v).get? k = none
  | .nil, _, _, _ => by
      simp [Entries.encodeRecordMap, Std.TreeMap.Raw.get?_eq_getElem?]
  | .cons name _ _ r, (_, vr), k, hnot => by
      simp only [Entries.names, List.mem_cons, not_or] at hnot
      simp only [Entries.encodeRecordMap, Std.TreeMap.Raw.get?_eq_getElem?]
      rw [treeMap_get?_insert_of_ne (entries_encodeRecordMap_wf r vr) _ (Ne.symm hnot.1)]
      simpa [Std.TreeMap.Raw.get?_eq_getElem?] using
        entries_get?_eq_none_of_not_mem r vr k hnot.2

private theorem entries_encodeTagged_tag_mem :
    ∀ (vs : Entries) (v : vs.TaggedDenote) (tag : String) (j : Json),
      vs.encodeTagged v = mkPairObj "tag" (Json.str tag) "value" j →
      tag ∈ vs.names
  | .nil, v, _, _, _ => nomatch v
  | .cons vtag _ _ _, .inl _, tag, j, henc => by
      simp only [Entries.encodeTagged, mkPairObj, Json.obj.injEq] at henc
      have hm := congrArg (fun m ↦ m.get? "tag") henc
      simp only [Std.TreeMap.Raw.get?_eq_getElem?, pairObjMap_getElem?_fst] at hm
      injection hm with hj
      injection hj with ht
      simp [Entries.names, ht]
  | .cons _ _ _ r, .inr vr, tag, j, henc => by
      simp [Entries.names, entries_encodeTagged_tag_mem r vr tag j henc]

private theorem decodeRecordMap_encodeRecordMap :
    ∀ (fs : Entries),
      (∀ (f : Schema), sizeOf f < sizeOf fs → f.WF = true → ∀ vf,
        f.decodeJson (f.encodeJson vf) = .ok vf) →
      ∀ (v : fs.RecordDenote) (m : Std.TreeMap.Raw String Json compare),
        fs.names.Pairwise (· ≠ ·) → fs.WF = true →
        (∀ k j, (fs.encodeRecordMap v).get? k = some j → m.get? k = some j) →
        fs.decodeRecordMap m = .ok v
  | .nil, _, (), _, _, _, _ => rfl
  | .cons name _ f r, hsub, (vf, vr), m, hd, hwf, hmap => by
      simp only [Entries.names, List.pairwise_cons] at hd
      simp only [Entries.WF, Bool.and_eq_true] at hwf
      have hget : m.get? name = some (f.encodeJson vf) := by
        apply hmap
        simp only [Entries.encodeRecordMap, Std.TreeMap.Raw.get?_eq_getElem?]
        exact Std.TreeMap.Raw.getElem?_insert_self (entries_encodeRecordMap_wf r vr)
      have hsub_r : ∀ k j, (r.encodeRecordMap vr).get? k = some j → m.get? k = some j := by
        intro k j hk
        have hkne : k ≠ name := by
          intro heq; subst heq
          have hnotmem : k ∉ r.names := fun hm ↦ hd.1 k hm rfl
          rw [entries_get?_eq_none_of_not_mem r vr k hnotmem] at hk; cases hk
        apply hmap
        simp only [Entries.encodeRecordMap, Std.TreeMap.Raw.get?_eq_getElem?]
        rw [treeMap_get?_insert_of_ne (entries_encodeRecordMap_wf r vr) _ hkne.symm]
        simpa [Std.TreeMap.Raw.get?_eq_getElem?] using hk
      have hf := hsub f (by simp_wf; omega) hwf.1 vf
      have hr := decodeRecordMap_encodeRecordMap r
        (fun g hg ↦ hsub g (by simp_wf; omega)) vr m hd.2 hwf.2 hsub_r
      simp only [Entries.decodeRecordMap, hget, hf, hr, bind, Except.bind, pure, Except.pure]

private theorem decodeTagged_encodeTagged :
    ∀ (vs : Entries),
      (∀ (p : Schema), sizeOf p < sizeOf vs → p.WF = true → ∀ vp,
        p.decodeJson (p.encodeJson vp) = .ok vp) →
      vs.names.Pairwise (· ≠ ·) → vs.WF = true → ∀ (v : vs.TaggedDenote),
        ∃ tag j, vs.encodeTagged v = mkPairObj "tag" (Json.str tag) "value" j ∧
          vs.decodeTagged tag j = .ok v
  | .nil, _, _, _, v => nomatch v
  | .cons vtag _ p r, hsub, _, hwf, .inl vp => by
      simp only [Entries.WF, Bool.and_eq_true] at hwf
      refine ⟨vtag, p.encodeJson vp, rfl, ?_⟩
      simp [Entries.decodeTagged, hsub p (by simp_wf; omega) hwf.1 vp, Except.map]
  | .cons vtag _ _ r, hsub, hd, hwf, .inr vr => by
      simp only [Entries.names, List.pairwise_cons] at hd
      simp only [Entries.WF, Bool.and_eq_true] at hwf
      obtain ⟨tag, j, henc, hdec⟩ := decodeTagged_encodeTagged r
        (fun g hg ↦ hsub g (by simp_wf; omega)) hd.2 hwf.2 vr
      have htag_in := entries_encodeTagged_tag_mem r vr tag j henc
      have hne : tag ≠ vtag := (hd.1 tag htag_in).symm
      refine ⟨tag, j, henc, ?_⟩
      simp [Entries.decodeTagged, beq_eq_false_iff_ne.mpr hne, hdec, Except.map]

/-- Decoding a canonically encoded JSON value under any well-formed `Schema`
recovers the original value, including arbitrary nested `Option`s and `Option Unit`. -/
theorem Schema.decodeJson_encodeJson :
    ∀ (s : Schema), s.WF = true → ∀ (v : s.Denote), s.decodeJson (s.encodeJson v) = .ok v
  | .scalar _, _, _ => by
      simp [Schema.encodeJson, Schema.decodeJson]
  | .option _, _, none => by
      simp [Schema.encodeJson, Schema.decodeJson]
  | .option inner, hwf, some v => by
      simp only [Schema.WF] at hwf
      by_cases hn : inner.canBeNull = true
      · simp [Schema.encodeJson, Schema.decodeJson, mkSingleObj, hn,
          Schema.decodeJson_encodeJson inner hwf v, Except.map]
      · have hnf : inner.canBeNull = false := Bool.eq_false_iff.mpr hn
        have hne := Schema.encodeJson_ne_null_of_not_canBeNull inner hnf v
        simp only [Schema.encodeJson, hnf, Bool.false_eq_true, ↓reduceIte]
        cases hj : inner.encodeJson v with
        | null => exact absurd hj hne
        | bool _ | num _ | str _ | arr _ | obj _ =>
            simp only [Schema.decodeJson, hnf, Bool.false_eq_true, ↓reduceIte]
            rw [← hj, Schema.decodeJson_encodeJson inner hwf v]; rfl
  | .array elem, hwf, xs => by
      simp only [Schema.WF] at hwf
      simp only [Schema.encodeJson, Schema.decodeJson]
      exact except_array_mapM_map_ok elem.encodeJson elem.decodeJson
        fun x _ ↦ Schema.decodeJson_encodeJson elem hwf x
  | .dict val, hwf, mp => by
      simp only [Schema.WF] at hwf
      simp only [Schema.encodeJson, Schema.decodeJson, JsonMap.ofTreeMap_toTreeMap]
      exact JsonMap.mapM_map_ok val.encodeJson val.decodeJson mp
        fun x ↦ Schema.decodeJson_encodeJson val hwf x
  | .record fields, hwf, v => by
      simp only [Schema.WF, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [Schema.encodeJson, Schema.decodeJson]
      exact decodeRecordMap_encodeRecordMap fields
        (fun f _ hfwf vf ↦ Schema.decodeJson_encodeJson f hfwf vf)
        v (fields.encodeRecordMap v) hwf.1 hwf.2 (fun _ _ h ↦ h)
  | .tagged vars, hwf, v => by
      simp only [Schema.WF, Bool.and_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨tag, j, henc, hdec⟩ := decodeTagged_encodeTagged vars
        (fun p _ hpwf vp ↦ Schema.decodeJson_encodeJson p hpwf vp)
        hwf.1 hwf.2 v
      simp [Schema.encodeJson, henc, mkPairObj, Schema.decodeJson,
        pairObjMap_getElem?_snd "tag" _ "value" _ (by decide), hdec]
  | .dynamic _, _, v => by
      simp only [Schema.encodeJson, Schema.decodeJson]
      exact JsonVal.ofJson_toJson v
  | .named _ _ body, hwf, v => by
      simp only [Schema.WF] at hwf
      exact Schema.decodeJson_encodeJson body hwf v
termination_by s => sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals omega

/-! ## Typeclass round-trip and injectivity corollaries -/

/-- Decoding text encoded via `LawfulHasAtom` recovers the original value. -/
theorem LawfulHasAtom.decodeText_encodeText {α : Type} [inst : HasAtom α]
    [law : LawfulHasAtom α] (x : α) :
    HasAtom.decodeText (HasAtom.encodeText x) = .ok x := by
  simp [HasAtom.decodeText, HasAtom.encodeText, law.ofScalar_toScalar, bind, Except.bind]

/-- `HasAtom.toScalar` is injective for any `LawfulHasAtom` type. -/
theorem LawfulHasAtom.toScalar_injective {α : Type} [inst : HasAtom α]
    [law : LawfulHasAtom α] : Function.Injective inst.toScalar := by
  intro x y h
  have hx := law.ofScalar_toScalar x
  have hy := law.ofScalar_toScalar y
  rw [h] at hx
  exact Except.ok.inj (hx.symm.trans hy)

/-- Decoding JSON encoded via `LawfulHasSchema` recovers the original value. -/
theorem LawfulHasSchema.decodeJson_encodeJson {α : Type} [inst : HasSchema α]
    [law : LawfulHasSchema α] (x : α) :
    HasSchema.decodeJson (HasSchema.encodeJson x) = .ok x := by
  simp [HasSchema.decodeJson, HasSchema.encodeJson,
    Schema.decodeJson_encodeJson inst.schema law.wf, law.ofWire_toWire, bind, Except.bind]

/-- `HasSchema.toWire` is injective for any `LawfulHasSchema` type. -/
theorem LawfulHasSchema.toWire_injective {α : Type} [inst : HasSchema α]
    [law : LawfulHasSchema α] : Function.Injective inst.toWire := by
  intro x y h
  have hx := law.ofWire_toWire x
  have hy := law.ofWire_toWire y
  rw [h] at hx
  exact Except.ok.inj (hx.symm.trans hy)

end PolyFunServer.Schema
