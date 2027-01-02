module

public import Init.Data.Int.Lemmas
public import Init.Data.Nat.ToString
public import Init.Data.String.Lemmas.Intercalate
public import Std.Data.TreeMap.Raw.Lemmas
public import Std.Data.TreeMap.Raw.WF
public import PolyFunServer.Schema.Classes

/-!
# Codec round-trip and injectivity soundness theorems

Proves kernel-checked round-trip and injectivity theorems for:

* RFC 3986 percent-encoding (`percentDecode_percentEncode`) and path splitting
  (`parsePathSegments_renderPathSegments`, `splitCharsOn_intercalate`, `splitCharsOn_of_not_mem`)
* Unpadded RFC 4648 §5 base64url (`base64UrlDecode_base64UrlEncode`)
* Scalar text and JSON codecs (`Scalar.decodeText_encodeText`, `Scalar.decodeJson_encodeJson`)
* Configurable `Schema` JSON codecs (`Schema.decodeJsonWith_encodeJsonWith`,
  `Schema.decodeJson_encodeJson`, and `Schema.encodeJson_injective`) for `.adjacent`,
  `.external`, `.internal`, `.nullable`, and `.wrapped`
* `LawfulScalarCodec` and `LawfulWireCodec` round-trip and injectivity corollaries
-/

@[expose] public section

namespace PolyFunServer.Schema

open Lean

/-! ## Hexadecimal and RFC 3986 percent-encoding soundness -/

private theorem char_ofNat_toNat_lt_128 {n : Nat} (hn : n < 128) :
    (Char.ofNat n).toNat = n :=
  (by decide : ∀ k : Fin 128, (Char.ofNat k.val).toNat = k.val) ⟨n, hn⟩

@[simp] theorem hexVal?_hexDigit {n : Nat} (hn : n < 16) : hexVal? (hexDigit n) = some n :=
  (by decide : ∀ k : Fin 16, hexVal? (hexDigit k.val) = some k.val) ⟨n, hn⟩

private theorem hexDigit_isAlphaNum (n : Nat) :
    (hexDigit n).toNat ≠ 37 ∧ (hexDigit n).toNat ≠ 47 ∧
      ((hexDigit n).isDigit || ('A' ≤ hexDigit n && hexDigit n ≤ 'F')) = true := by
  by_cases h : n < 16
  · exact (by decide : ∀ k : Fin 16,
      (hexDigit k.val).toNat ≠ 37 ∧ (hexDigit k.val).toNat ≠ 47 ∧
        ((hexDigit k.val).isDigit || ('A' ≤ hexDigit k.val && hexDigit k.val ≤ 'F')) = true)
      ⟨n, h⟩
  · unfold hexDigit; simp [show ¬ n < 10 by omega, h]

theorem isUnreserved_spec (b : UInt8) (h : isUnreserved b = true) :
    b.toNat < 128 ∧ Char.ofNat b.toNat ≠ '%' ∧ Char.ofNat b.toNat ≠ '/' := by
  unfold isUnreserved at h
  have hnat : b.toNat < 128 ∧ b.toNat ≠ 37 ∧ b.toNat ≠ 47 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    omega
  refine ⟨hnat.1, ?_, ?_⟩ <;> intro heq
  · have hv := congrArg Char.toNat heq; rw [char_ofNat_toNat_lt_128 hnat.1] at hv; exact hnat.2.1 hv
  · have hv := congrArg Char.toNat heq; rw [char_ofNat_toNat_lt_128 hnat.1] at hv; exact hnat.2.2 hv

private theorem percentDecodeCharsAux_unreserved (c : Char) (rest : List Char) (acc : List UInt8)
    (h1 : c ≠ '%') (h2 : c.toNat < 128) :
    TextCodecInternal.percentDecodeCharsAux (c :: rest) acc =
      TextCodecInternal.percentDecodeCharsAux rest (UInt8.ofNat c.toNat :: acc) := by
  cases rest with
  | nil => simp [TextCodecInternal.percentDecodeCharsAux, h2]
  | cons _ r => cases r <;> simp [TextCodecInternal.percentDecodeCharsAux, h1, h2]

private theorem percentDecodeCharsAux_percentEncodeBytes :
    ∀ (bs acc : List UInt8),
      TextCodecInternal.percentDecodeCharsAux (percentEncodeBytes bs) acc = .ok (acc.reverse ++ bs)
  | [], acc => by simp [percentEncodeBytes, TextCodecInternal.percentDecodeCharsAux]
  | b :: bs, acc => by
    simp only [percentEncodeBytes]
    by_cases hu : isUnreserved b = true
    · obtain ⟨hlt, hne, _⟩ := isUnreserved_spec b hu
      have hc := char_ofNat_toNat_lt_128 hlt
      simp only [hu, ↓reduceIte]
      rw [percentDecodeCharsAux_unreserved _ _ _ hne (hc.symm ▸ hlt), hc, UInt8.ofNat_toNat,
        percentDecodeCharsAux_percentEncodeBytes bs (b :: acc)]
      simp [List.reverse_cons, List.append_assoc]
    · have hb : b.toNat < 256 := b.toNat_lt
      simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte,
        TextCodecInternal.percentDecodeCharsAux,
        hexVal?_hexDigit (show b.toNat / 16 < 16 by omega),
        hexVal?_hexDigit (show b.toNat % 16 < 16 by omega)]
      have hrec : UInt8.ofNat ((b.toNat / 16) * 16 + b.toNat % 16) = b := by
        rw [show (b.toNat / 16) * 16 + b.toNat % 16 = b.toNat by omega, UInt8.ofNat_toNat]
      rw [hrec, percentDecodeCharsAux_percentEncodeBytes bs (b :: acc)]
      simp [List.reverse_cons, List.append_assoc]

private theorem percentDecodeChars_percentEncodeBytes (bs : List UInt8) :
    TextCodecInternal.percentDecodeChars (percentEncodeBytes bs) = .ok bs := by
  simpa [TextCodecInternal.percentDecodeChars] using percentDecodeCharsAux_percentEncodeBytes bs []

/-- RFC 3986 percent-decoding is a left inverse of percent-encoding on all strings. -/
@[simp] theorem percentDecode_percentEncode (s : String) :
    percentDecode (percentEncode s) = .ok s := by
  simp only [percentDecode, percentEncode, String.toList_ofList, String.toUTF8_eq_toByteArray,
    percentDecodeChars_percentEncodeBytes, bind, Except.bind]
  have harr : ({ data := s.toByteArray.data.toList.toArray } : ByteArray) = s.toByteArray := by
    cases s.toByteArray; simp
  rw [harr, fromUTF8?_toByteArray]

/-! ## Path-segment and separator-splitting soundness -/

/-- Any non-unreserved, non-`'%'`, non-hex-digit character never appears in `percentEncodeBytes`. -/
theorem char_not_mem_percentEncodeBytes (c : Char)
    (hnePct : c ≠ '%') (hnotHex : (c.isDigit || ('A' ≤ c && c ≤ 'F')) = false)
    (hnotUnres : ∀ b : UInt8, isUnreserved b = true → Char.ofNat b.toNat ≠ c) :
    ∀ bs : List UInt8, c ∉ percentEncodeBytes bs
  | [] => by simp [percentEncodeBytes]
  | b :: bs => by
    have ih := char_not_mem_percentEncodeBytes c hnePct hnotHex hnotUnres bs
    simp only [percentEncodeBytes]
    by_cases hu : isUnreserved b = true
    · simp only [hu, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨(hnotUnres b hu).symm, ih⟩
    · have hneHex : ∀ n, c ≠ hexDigit n := fun n heq ↦ by
        have hhd := (hexDigit_isAlphaNum n).2.2
        rw [← heq, hnotHex] at hhd; cases hhd
      simp only [Bool.eq_false_iff.mpr hu, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨hnePct, hneHex _, hneHex _, ih⟩

private theorem slash_not_mem_percentEncodeBytes (bs : List UInt8) : '/' ∉ percentEncodeBytes bs :=
  char_not_mem_percentEncodeBytes '/' (by decide) (by decide)
    (fun b hu ↦ (isUnreserved_spec b hu).2.2) bs

private theorem splitCharsOnAux_append_sep (sep : Char) :
    ∀ (xs ys cur : List Char) (acc : List (List Char)), sep ∉ xs →
      TextCodecInternal.splitCharsOnAux sep (xs ++ sep :: ys) cur acc =
        TextCodecInternal.splitCharsOnAux sep ys [] ((cur.reverse ++ xs) :: acc)
  | [], _, _, _, _ => by simp [TextCodecInternal.splitCharsOnAux]
  | c :: cs, ys, cur, acc, hx => by
    simp only [List.mem_cons, not_or] at hx
    have hne : (c == sep) = false := by simp [beq_eq_false_iff_ne, Ne.symm hx.1]
    rw [List.cons_append, TextCodecInternal.splitCharsOnAux]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [splitCharsOnAux_append_sep sep cs ys (c :: cur) acc hx.2]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitCharsOnAux_of_not_mem (sep : Char) :
    ∀ (xs cur : List Char) (acc : List (List Char)), sep ∉ xs →
      TextCodecInternal.splitCharsOnAux sep xs cur acc = acc.reverse ++ [cur.reverse ++ xs]
  | [], _, _, _ => by simp [TextCodecInternal.splitCharsOnAux, List.reverse_cons]
  | c :: cs, cur, acc, hx => by
    simp only [List.mem_cons, not_or] at hx
    have hne : (c == sep) = false := by simp [beq_eq_false_iff_ne, Ne.symm hx.1]
    rw [TextCodecInternal.splitCharsOnAux]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [splitCharsOnAux_of_not_mem sep cs (c :: cur) acc hx.2]
    simp [List.reverse_cons, List.append_assoc]

theorem splitCharsOn_of_not_mem (sep : Char) (xs : List Char) (h : sep ∉ xs) :
    splitCharsOn sep xs = [xs] := by
  simpa [splitCharsOn] using splitCharsOnAux_of_not_mem sep xs [] [] h

private theorem splitCharsOnAux_intercalate (sep : Char) :
    ∀ (xss acc : List (List Char)), xss ≠ [] → (∀ xs ∈ xss, sep ∉ xs) →
      TextCodecInternal.splitCharsOnAux sep (List.intercalate [sep] xss) [] acc = acc.reverse ++ xss
  | [], _, hne, _ => absurd rfl hne
  | [xs], acc, _, h => by
    simpa [List.intercalate] using splitCharsOnAux_of_not_mem sep xs [] acc (h xs (by simp))
  | xs :: y :: ys, acc, _, h => by
    have hcat : List.intercalate [sep] (xs :: y :: ys) =
        xs ++ sep :: List.intercalate [sep] (y :: ys) := by simp [List.intercalate]
    rw [hcat, splitCharsOnAux_append_sep sep xs _ [] acc (h xs (by simp))]
    simpa [List.reverse_cons, List.append_assoc] using
      splitCharsOnAux_intercalate sep (y :: ys) (xs :: acc) (by simp)
        (fun zs hz ↦ h zs (by simp [hz]))

theorem splitCharsOn_intercalate (sep : Char) (xss : List (List Char))
    (hne : xss ≠ []) (h : ∀ xs ∈ xss, sep ∉ xs) :
    splitCharsOn sep (List.intercalate [sep] xss) = xss := by
  simpa [splitCharsOn] using splitCharsOnAux_intercalate sep xss [] hne h

private theorem exceptListMapMOk {α β ε : Type}
    (enc : α → β) (dec : β → Except ε α) {xs : List α}
    (h : ∀ x ∈ xs, dec (enc x) = .ok x) :
    (xs.map enc).mapM dec = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
      simp [List.mapM_cons, hx, hxs, bind, Except.bind, pure, Except.pure]

private theorem exceptArrayMapMOk {α β ε : Type}
    (enc : α → β) (dec : β → Except ε α) {xs : Array α}
    (h : ∀ x ∈ xs, dec (enc x) = .ok x) :
    (xs.map enc).mapM dec = .ok xs := by
  rw [Array.mapM_eq_mapM_toList, Array.toList_map,
    exceptListMapMOk enc dec (fun x hx ↦ h x (by simpa using hx))]
  rfl

/-- `parsePathSegments` is an exact left inverse of `renderPathSegments` on all segment lists. -/
@[simp] theorem parsePathSegments_renderPathSegments (segs : List String) :
    parsePathSegments (renderPathSegments segs) = .ok segs := by
  cases segs with
  | nil => rfl
  | cons s ss =>
    unfold parsePathSegments renderPathSegments
    have hlist : ("/" ++ String.intercalate "/" ((s :: ss).map percentEncode)).toList =
        '/' :: List.intercalate ['/'] (((s :: ss).map percentEncode).map String.toList) := by
      rw [String.toList_append, String.toList_intercalate]; simp
    have hnoSlash : ∀ xs ∈ ((s :: ss).map percentEncode).map String.toList, '/' ∉ xs := by
      intro xs hx
      obtain ⟨_, hmem, rfl⟩ := List.mem_map.mp hx
      obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hmem
      simpa [percentEncode] using slash_not_mem_percentEncodeBytes orig.toUTF8.data.toList
    simp only [hlist]
    rw [splitCharsOn_intercalate '/' _ (by simp) hnoSlash, List.map_map]
    exact exceptListMapMOk
      (fun orig : String ↦ (percentEncode orig).toList)
      (fun cs ↦ percentDecode (String.ofList cs))
      (fun orig _ ↦ by simp [String.ofList_toList])

/-! ## Unpadded base64url soundness -/

@[simp] theorem base64UrlVal?_base64UrlChar {n : Nat} (hn : n < 64) :
    base64UrlVal? (base64UrlChar n) = some n :=
  (by decide : ∀ k : Fin 64, base64UrlVal? (base64UrlChar k.val) = some k.val) ⟨n, hn⟩

private theorem base64UrlDecodeCharsAux_base64UrlEncodeBytes :
    ∀ (bs acc : List UInt8),
      TextCodecInternal.base64UrlDecodeCharsAux (base64UrlEncodeBytes bs) acc =
        .ok (acc.reverse ++ bs)
  | [], acc => by simp [base64UrlEncodeBytes, TextCodecInternal.base64UrlDecodeCharsAux]
  | [b₀], acc => by
    have := b₀.toNat_lt
    simp only [base64UrlEncodeBytes, TextCodecInternal.base64UrlDecodeCharsAux,
      base64UrlVal?_base64UrlChar (show b₀.toNat / 4 < 64 by omega),
      base64UrlVal?_base64UrlChar (show (b₀.toNat % 4) * 16 < 64 by omega)]
    rw [show ((b₀.toNat % 4) * 16) % 16 = 0 by omega]
    simp only [beq_self_eq_true, ↓reduceIte,
      show b₀.toNat / 4 * 4 + b₀.toNat % 4 * 16 / 16 = b₀.toNat by omega,
      UInt8.ofNat_toNat, List.reverse_cons]
  | [b₀, b₁], acc => by
    have := b₀.toNat_lt; have := b₁.toNat_lt
    simp only [base64UrlEncodeBytes, TextCodecInternal.base64UrlDecodeCharsAux,
      base64UrlVal?_base64UrlChar (show b₀.toNat / 4 < 64 by omega),
      base64UrlVal?_base64UrlChar (show (b₀.toNat % 4) * 16 + b₁.toNat / 16 < 64 by omega),
      base64UrlVal?_base64UrlChar (show (b₁.toNat % 16) * 4 < 64 by omega)]
    rw [show ((b₁.toNat % 16) * 4) % 4 = 0 by omega]
    simp only [beq_self_eq_true, ↓reduceIte,
      show b₀.toNat / 4 * 4 + (b₀.toNat % 4 * 16 + b₁.toNat / 16) / 16 = b₀.toNat by omega,
      show (b₀.toNat % 4 * 16 + b₁.toNat / 16) % 16 * 16 + b₁.toNat % 16 * 4 / 4 =
        b₁.toNat by omega,
      UInt8.ofNat_toNat, List.reverse_cons, List.append_assoc, List.singleton_append]
  | b₀ :: b₁ :: b₂ :: rest, acc => by
    have := b₀.toNat_lt; have := b₁.toNat_lt; have := b₂.toNat_lt
    simp only [base64UrlEncodeBytes, TextCodecInternal.base64UrlDecodeCharsAux,
      base64UrlVal?_base64UrlChar (show b₀.toNat / 4 < 64 by omega),
      base64UrlVal?_base64UrlChar (show (b₀.toNat % 4) * 16 + b₁.toNat / 16 < 64 by omega),
      base64UrlVal?_base64UrlChar (show (b₁.toNat % 16) * 4 + b₂.toNat / 64 < 64 by omega),
      base64UrlVal?_base64UrlChar (show b₂.toNat % 64 < 64 by omega)]
    rw [show b₀.toNat / 4 * 4 + (b₀.toNat % 4 * 16 + b₁.toNat / 16) / 16 = b₀.toNat by omega,
      show (b₀.toNat % 4 * 16 + b₁.toNat / 16) % 16 * 16 +
        (b₁.toNat % 16 * 4 + b₂.toNat / 64) / 4 = b₁.toNat by omega,
      show (b₁.toNat % 16 * 4 + b₂.toNat / 64) % 4 * 64 + b₂.toNat % 64 = b₂.toNat by omega,
      UInt8.ofNat_toNat, UInt8.ofNat_toNat, UInt8.ofNat_toNat,
      base64UrlDecodeCharsAux_base64UrlEncodeBytes rest (b₂ :: b₁ :: b₀ :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private theorem base64UrlDecodeChars_base64UrlEncodeBytes (bs : List UInt8) :
    TextCodecInternal.base64UrlDecodeChars (base64UrlEncodeBytes bs) = .ok bs := by
  simpa [TextCodecInternal.base64UrlDecodeChars] using
    base64UrlDecodeCharsAux_base64UrlEncodeBytes bs []

/-- Unpadded base64url decoding is a left inverse of encoding on all `ByteArray`s. -/
@[simp] theorem base64UrlDecode_base64UrlEncode (bs : ByteArray) :
    base64UrlDecode (base64UrlEncode bs) = .ok bs := by
  simp only [base64UrlDecode, base64UrlEncode, String.toList_ofList,
    base64UrlDecodeChars_base64UrlEncodeBytes, Except.map]

/-! ## Scalar text and JSON codec soundness -/

private theorem toDigits_all_isDigit (n : Nat) :
    (Nat.toDigits 10 n).all Char.isDigit = true :=
  List.all_eq_true.mpr fun _ hc ↦ Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc

private theorem toDigits_head_ne_dash (n : Nat) :
    ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ c ≠ '-' := by
  cases h : Nat.toDigits 10 n with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c cs =>
    refine ⟨c, cs, rfl, fun heq ↦ ?_⟩
    have hd := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide)
      (h ▸ List.mem_cons_self)
    subst heq; simp [Char.isDigit] at hd

private theorem parseStrictNat_repr (n : Nat) : parseStrictNat (Nat.repr n) = .ok n := by
  unfold parseStrictNat
  rw [Nat.toList_repr]
  simp [Nat.toDigits_ne_nil, toDigits_all_isDigit, Nat.ofDigitChars_ten_toDigits]

private theorem parseStrictInt_repr (i : Int) : parseStrictInt (Int.repr i) = .ok i := by
  rw [Int.repr_eq_ite]; cases i with
  | ofNat m =>
    obtain ⟨c, cs, hcons, hne⟩ := toDigits_head_ne_dash m
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      parseStrictInt, Nat.toList_repr, hcons]
    split
    · exact absurd (List.cons.inj ‹_›).1 hne
    · rw [← hcons]; simp [toDigits_all_isDigit, Nat.ofDigitChars_ten_toDigits]
  | negSucc m =>
    have hrep : ("-" ++ Nat.repr (m + 1)).toList = '-' :: Nat.toDigits 10 (m + 1) := by
      rw [String.toList_append, Nat.toList_repr]; rfl
    have hneg : ¬(0 : Int) ≤ Int.negSucc m := by omega
    rw [ite_eq_right hneg, show (-Int.negSucc m).toNat = m + 1 by omega]
    simp [parseStrictInt, hrep, Nat.toDigits_ne_nil, toDigits_all_isDigit,
      Nat.ofDigitChars_ten_toDigits, Int.negSucc_eq]

/-- `Scalar.decodeText` is a left inverse of `Scalar.encodeText` on all scalars. -/
@[simp] theorem Scalar.decodeText_encodeText (s : Scalar) (v : s.Denote) :
    s.decodeText (s.encodeText v) = .ok v := by
  cases s with
  | unit => cases v; rfl
  | bool => cases v <;> rfl
  | nat => exact parseStrictNat_repr v
  | int => exact parseStrictInt_repr v
  | string => rfl
  | bytes => simp [Scalar.encodeText, Scalar.decodeText]

/-- `Scalar.decodeJson` is a left inverse of `Scalar.encodeJson` on all scalars. -/
@[simp] theorem Scalar.decodeJson_encodeJson (s : Scalar) (v : s.Denote) :
    s.decodeJson (s.encodeJson v) = .ok v := by
  cases s with
  | unit => cases v; rfl
  | bool => rfl
  | nat | int | string | bytes => simp [Scalar.encodeJson, Scalar.decodeJson]

/-! ## Structured `Schema` JSON codec soundness (unified over `JsonOptions`) -/

private theorem treeMap_get?_insert_ne {m : Std.TreeMap.Raw String Json compare} (hwf : m.WF)
    {k₁ k₂ : String} (v : Json) (hne : k₁ ≠ k₂) : (m.insert k₁ v)[k₂]? = m[k₂]? := by
  rw [Std.TreeMap.Raw.getElem?_insert hwf]
  exact ite_eq_right fun hc ↦ hne (Std.LawfulEqCmp.eq_of_compare hc)

private theorem encodeRecordJsonMapWith_wf (opts : JsonOptions) :
    ∀ (fs : Entries) (v : fs.RecordDenote), (fs.encodeRecordJsonMapWith opts v).WF
  | .nil, _ => Std.TreeMap.Raw.WF.empty
  | .cons _ _ _ r, (_, vr) => Std.TreeMap.Raw.WF.insert (encodeRecordJsonMapWith_wf opts r vr)

private theorem encodeRecordJsonMapWith_get?_none (opts : JsonOptions) :
    ∀ (fs : Entries) (v : fs.RecordDenote) (k : String),
      k ∉ fs.names → (fs.encodeRecordJsonMapWith opts v).get? k = none
  | .nil, _, _, _ => by simp [Entries.encodeRecordJsonMapWith, Std.TreeMap.Raw.get?_eq_getElem?]
  | .cons name _ _ r, (_, vr), k, hnot => by
    simp only [Entries.names, List.mem_cons, not_or] at hnot
    simp only [Entries.encodeRecordJsonMapWith, Std.TreeMap.Raw.get?_eq_getElem?]
    rw [treeMap_get?_insert_ne (encodeRecordJsonMapWith_wf opts r vr) _ (Ne.symm hnot.1)]
    simpa [Std.TreeMap.Raw.get?_eq_getElem?] using
      encodeRecordJsonMapWith_get?_none opts r vr k hnot.2

private theorem encodeTaggedJsonWith_ne_null (opts : JsonOptions) :
    ∀ (es : Entries) (v : es.TaggedDenote), es.encodeTaggedJsonWith opts v ≠ Json.null
  | .nil, v => nomatch v
  | .cons _ _ p _, .inl vp => by
    dsimp only [Entries.encodeTaggedJsonWith]
    cases opts.tagStyle with
    | adjacent _ _ => simp [JsonCodecInternal.mkPairObj]
    | external => simp [JsonCodecInternal.mkSingleObj]
    | internal _ => cases p.encodeJsonWith opts vp <;> simp [JsonCodecInternal.mkPairObj]
  | .cons _ _ _ r, .inr vr => encodeTaggedJsonWith_ne_null opts r vr

/-- A schema whose `canBeNull` flag is `false` never encodes to `Json.null`. -/
theorem Schema.encodeJsonWith_ne_null_of_canBeNull_eq_false (opts : JsonOptions) :
    ∀ (s : Schema), s.canBeNull = false → ∀ (v : s.Denote), s.encodeJsonWith opts v ≠ Json.null
  | .scalar .unit _, h, _ | .option _, h, _ | .dynamic _, h, _ => by simp [Schema.canBeNull] at h
  | .scalar .bool _, _, _ | .scalar .nat _, _, _ | .scalar .int _, _, _
  | .scalar .string _, _, _ | .scalar .bytes _, _, _ =>
    by simp [Schema.encodeJsonWith, Scalar.encodeJson]
  | .array _, _, _ | .dict _, _, _ | .record _, _, _ => by simp [Schema.encodeJsonWith]
  | .tagged vars, _, v => encodeTaggedJsonWith_ne_null opts vars v
  | .named _ body _, h, v => Schema.encodeJsonWith_ne_null_of_canBeNull_eq_false opts body h v

private theorem decodeRecordJsonMapWith_encodeRecordJsonMapWith (opts : JsonOptions) :
    ∀ (fs : Entries),
      (∀ (f : Schema), sizeOf f < sizeOf fs → f.isWFFor opts = true → ∀ vf,
        f.decodeJsonWith opts (f.encodeJsonWith opts vf) = .ok vf) →
      ∀ (v : fs.RecordDenote) (m : Std.TreeMap.Raw String Json compare),
        fs.names.Pairwise (· ≠ ·) → fs.isWFFor opts = true →
        (∀ k j, (fs.encodeRecordJsonMapWith opts v).get? k = some j → m.get? k = some j) →
        fs.decodeRecordJsonMapWith opts m = .ok v
  | .nil, _, (), _, _, _, _ => rfl
  | .cons name _ f r, hsub, (vf, vr), m, hd, hwf, hmap => by
    simp only [Entries.names, List.pairwise_cons] at hd
    simp only [Entries.isWFFor, Bool.and_eq_true] at hwf
    have hget : m.get? name = some (f.encodeJsonWith opts vf) := hmap _ _ (by
      simp only [Entries.encodeRecordJsonMapWith, Std.TreeMap.Raw.get?_eq_getElem?]
      exact Std.TreeMap.Raw.getElem?_insert_self (encodeRecordJsonMapWith_wf opts r vr))
    have hsub_r : ∀ k j, (r.encodeRecordJsonMapWith opts vr).get? k = some j →
        m.get? k = some j := by
      intro k j hk
      have hkne : k ≠ name := fun heq ↦ by
        subst heq
        rw [encodeRecordJsonMapWith_get?_none opts r vr k (fun hm ↦ hd.1 k hm rfl)] at hk
        cases hk
      apply hmap
      simp only [Entries.encodeRecordJsonMapWith, Std.TreeMap.Raw.get?_eq_getElem?]
      rw [treeMap_get?_insert_ne (encodeRecordJsonMapWith_wf opts r vr) _ hkne.symm]
      simpa [Std.TreeMap.Raw.get?_eq_getElem?] using hk
    have hf := hsub f (by simp_wf; omega) hwf.1 vf
    have hr := decodeRecordJsonMapWith_encodeRecordJsonMapWith opts r
      (fun g hg ↦ hsub g (by simp_wf; omega)) vr m hd.2 hwf.2 hsub_r
    simp only [Entries.decodeRecordJsonMapWith, hget, hf, hr, bind, Except.bind, pure, Except.pure]

private theorem encodeTaggedJsonWith_ok_shape (opts : JsonOptions)
    (mk : String → Json → Json)
    (hmk : ∀ tag doc p r vp,
      (Entries.cons tag doc p r).encodeTaggedJsonWith opts (.inl vp) =
        mk tag (p.encodeJsonWith opts vp)) :
    ∀ (es : Entries),
      (∀ (p : Schema), sizeOf p < sizeOf es → p.isWFFor opts = true → ∀ vp,
        p.decodeJsonWith opts (p.encodeJsonWith opts vp) = .ok vp) →
      es.names.Pairwise (· ≠ ·) → es.isWFFor opts = true → ∀ (u : es.TaggedDenote),
        ∃ tag j, tag ∈ es.names ∧ es.encodeTaggedJsonWith opts u = mk tag j ∧
          es.decodeTaggedJsonWith opts tag j = .ok u
  | .nil, _, _, _, u => nomatch u
  | .cons vtag doc p r, hsub, _, hwf, .inl vp => by
    simp only [Entries.isWFFor, Bool.and_eq_true] at hwf
    refine ⟨vtag, p.encodeJsonWith opts vp, List.mem_cons_self, hmk vtag doc p r vp, ?_⟩
    simp [Entries.decodeTaggedJsonWith, hsub p (by simp_wf; omega) hwf.1 vp, Except.map]
  | .cons vtag _ _ r, hsub, hnd, hwf, .inr vr => by
    simp only [Entries.names, List.pairwise_cons] at hnd
    simp only [Entries.isWFFor, Bool.and_eq_true] at hwf
    obtain ⟨tag, j, hmem, henc, hd⟩ := encodeTaggedJsonWith_ok_shape opts mk hmk r
      (fun g hg ↦ hsub g (by simp_wf; omega)) hnd.2 hwf.2 vr
    exact ⟨tag, j, List.mem_cons_of_mem _ hmem, henc, by
      simp [Entries.decodeTaggedJsonWith, beq_eq_false_iff_ne.mpr (hnd.1 tag hmem).symm, hd,
        Except.map]⟩

private theorem internal_unwrap_decode_ok (opts : JsonOptions) (tf vtag : String) :
    ∀ (s : Schema),
      (∀ (g : Schema), sizeOf g < sizeOf s → g.isWFFor opts = true → ∀ vg,
        g.decodeJsonWith opts (g.encodeJsonWith opts vg) = .ok vg) →
      s.supportsInternalTag tf = true → s.isWFFor opts = true →
      ∀ (vs : s.Denote),
        ∃ m : Std.TreeMap.Raw String Json compare,
          m.WF ∧ m.get? tf = none ∧
          s.encodeJsonWith opts vs = Json.obj m ∧
          s.decodeJsonWith opts (Json.obj (m.insert tf (Json.str vtag))) = .ok vs
  | .named _ b _, hrec, ho, hw, vs =>
    internal_unwrap_decode_ok opts tf vtag b (fun g hg ↦ hrec g (by simp_wf; omega)) ho hw vs
  | .record fs, hrec, ho, hw, vs => by
    simp only [Schema.supportsInternalTag, Schema.unwrapNamed, Bool.not_eq_true'] at ho
    have hnot : tf ∉ fs.names := by simpa using ho
    simp only [Schema.isWFFor, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hfwf := encodeRecordJsonMapWith_wf opts fs vs
    refine ⟨fs.encodeRecordJsonMapWith opts vs, hfwf,
      encodeRecordJsonMapWith_get?_none opts fs vs tf hnot, rfl, ?_⟩
    exact decodeRecordJsonMapWith_encodeRecordJsonMapWith opts fs
      (fun f _ hf' vf ↦ hrec f (by simp_wf; omega) hf' vf) vs _ hw.1 hw.2 fun k j hk ↦ by
        have hne : k ≠ tf := fun e ↦ by
          subst e; rw [encodeRecordJsonMapWith_get?_none opts fs vs k hnot] at hk; cases hk
        simp only [Std.TreeMap.Raw.get?_eq_getElem?] at hk ⊢
        rw [treeMap_get?_insert_ne hfwf _ hne.symm]; exact hk
  | .scalar _ _, _, ho, _, _ | .option _, _, ho, _, _ | .array _, _, ho, _, _ | .dict _, _, ho, _, _
  | .tagged _, _, ho, _, _ | .dynamic _, _, ho, _, _ => by
    simp [Schema.supportsInternalTag, Schema.unwrapNamed] at ho

private theorem encodeTaggedJsonWith_internal_ok (opts : JsonOptions) (tf : String)
    (hts : opts.tagStyle = .internal tf) :
    ∀ (es : Entries),
      (∀ (g : Schema), sizeOf g < sizeOf es → g.isWFFor opts = true → ∀ vg,
        g.decodeJsonWith opts (g.encodeJsonWith opts vg) = .ok vg) →
      es.names.Pairwise (· ≠ ·) → es.isWFFor opts = true →
      es.allSchemas (Schema.supportsInternalTag tf) = true → ∀ (u : es.TaggedDenote),
        ∃ (tag : String) (m : Std.TreeMap.Raw String Json compare),
          tag ∈ es.names ∧ m.WF ∧ m.get? tf = some (Json.str tag) ∧
          es.encodeTaggedJsonWith opts u = Json.obj m ∧
          es.decodeTaggedJsonWith opts tag (Json.obj m) = .ok u
  | .nil, _, _, _, _, u => nomatch u
  | .cons vtag _ p _, hrec, _, hwf, hall, .inl vp => by
    simp only [Entries.isWFFor, Entries.allSchemas, Bool.and_eq_true] at hwf hall
    obtain ⟨m0, hm0wf, _, henc0, hdec0⟩ :=
      internal_unwrap_decode_ok opts tf vtag p (fun g hg ↦ hrec g (by simp_wf; omega))
        hall.1 hwf.1 vp
    refine ⟨vtag, m0.insert tf (Json.str vtag), List.mem_cons_self,
      Std.TreeMap.Raw.WF.insert hm0wf,
      by simp [Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.getElem?_insert_self hm0wf],
      by simp [Entries.encodeTaggedJsonWith, hts, henc0],
      by simp [Entries.decodeTaggedJsonWith, hdec0, Except.map]⟩
  | .cons vtag _ _ r, hrec, hnd, hwf, hall, .inr vr => by
    simp only [Entries.names, List.pairwise_cons] at hnd
    simp only [Entries.isWFFor, Entries.allSchemas, Bool.and_eq_true] at hwf hall
    obtain ⟨tag, m, hmem, hmwf, hmget, henc, hd⟩ :=
      encodeTaggedJsonWith_internal_ok opts tf hts r (fun g hg ↦ hrec g (by simp_wf; omega))
        hnd.2 hwf.2 hall.2 vr
    exact ⟨tag, m, List.mem_cons_of_mem _ hmem, hmwf, hmget, henc, by
      simp [Entries.decodeTaggedJsonWith, beq_eq_false_iff_ne.mpr (hnd.1 tag hmem).symm, hd,
        Except.map]⟩

private theorem decodeTagged_roundtrip (opts : JsonOptions) (vars : Entries)
    (hrec : ∀ (p : Schema), sizeOf p < sizeOf vars → p.isWFFor opts = true → ∀ vp,
      p.decodeJsonWith opts (p.encodeJsonWith opts vp) = .ok vp)
    (htagOK : (match opts.tagStyle with
      | .adjacent tf vf => decide (tf ≠ vf)
      | .external => true
      | .internal tf => vars.allSchemas (Schema.supportsInternalTag tf)) = true)
    (hnd : vars.names.Pairwise (· ≠ ·)) (hvs : vars.isWFFor opts = true) (v : vars.TaggedDenote) :
    (Schema.tagged vars).decodeJsonWith opts ((Schema.tagged vars).encodeJsonWith opts v) =
      .ok v := by
  cases hts : opts.tagStyle with
  | adjacent tf vf =>
    simp only [hts, decide_eq_true_eq] at htagOK
    obtain ⟨tag, j, _, henc, hd⟩ := encodeTaggedJsonWith_ok_shape opts
      (fun t x ↦ JsonCodecInternal.mkPairObj tf (Json.str t) vf x)
      (fun _ _ _ _ _ ↦ by simp [Entries.encodeTaggedJsonWith, hts]) vars hrec hnd hvs v
    have hm1 : (JsonCodecInternal.pairObjMap tf (Json.str tag) vf j)[tf]? =
        some (Json.str tag) :=
      Std.TreeMap.Raw.getElem?_insert_self (Std.TreeMap.Raw.WF.insert Std.TreeMap.Raw.WF.empty)
    have hm2 : (JsonCodecInternal.pairObjMap tf (Json.str tag) vf j)[vf]? = some j := by
      rw [JsonCodecInternal.pairObjMap, treeMap_get?_insert_ne
        (Std.TreeMap.Raw.WF.insert Std.TreeMap.Raw.WF.empty) _ htagOK]
      exact Std.TreeMap.Raw.getElem?_insert_self Std.TreeMap.Raw.WF.empty
    simp [Schema.encodeJsonWith, Schema.decodeJsonWith, hts, henc, JsonCodecInternal.mkPairObj,
      Std.TreeMap.Raw.get?_eq_getElem?, hm1, hm2, hd]
  | external =>
    obtain ⟨tag, j, _, henc, hd⟩ := encodeTaggedJsonWith_ok_shape opts
      JsonCodecInternal.mkSingleObj
      (fun _ _ _ _ _ ↦ by simp [Entries.encodeTaggedJsonWith, hts]) vars hrec hnd hvs v
    have hlist : (JsonCodecInternal.singleObjMap tag j).toList = [(tag, j)] := by
      simp only [JsonCodecInternal.singleObjMap, Std.TreeMap.Raw.toList,
        Std.DTreeMap.Raw.Const.toList, Std.DTreeMap.Internal.Impl.Const.toList]; rfl
    simp [Schema.encodeJsonWith, Schema.decodeJsonWith, hts, henc, JsonCodecInternal.mkSingleObj,
      hlist, hd]
  | internal tf =>
    simp only [hts] at htagOK
    obtain ⟨tag, m, _, _, hmget, henc, hd⟩ :=
      encodeTaggedJsonWith_internal_ok opts tf hts vars hrec hnd hvs htagOK v
    simp only [Std.TreeMap.Raw.get?_eq_getElem?] at hmget
    simp [Schema.encodeJsonWith, Schema.decodeJsonWith, hts, henc,
      Std.TreeMap.Raw.get?_eq_getElem?, hmget, hd]

/-- Decoding a JSON value encoded under `opts` recovers the original value for any
schema satisfying `Schema.isWFFor opts = true`. -/
theorem Schema.decodeJsonWith_encodeJsonWith (opts : JsonOptions) :
    ∀ (s : Schema), s.isWFFor opts = true → ∀ (v : s.Denote),
      s.decodeJsonWith opts (s.encodeJsonWith opts v) = .ok v
  | .scalar _ _, _, _ => by simp [Schema.encodeJsonWith, Schema.decodeJsonWith]
  | .option _, _, none => by simp [Schema.encodeJsonWith, Schema.decodeJsonWith]
  | .option inner, hwf, some v => by
    simp only [Schema.isWFFor] at hwf
    by_cases hw : opts.optionStyle.wraps inner = true
    · have hget : (JsonCodecInternal.singleObjMap "some" (inner.encodeJsonWith opts v))["some"]? =
          some (inner.encodeJsonWith opts v) :=
        Std.TreeMap.Raw.getElem?_insert_self Std.TreeMap.Raw.WF.empty
      simp [Schema.encodeJsonWith, Schema.decodeJsonWith, JsonCodecInternal.mkSingleObj, hw,
        Std.TreeMap.Raw.get?_eq_getElem?, hget,
        Schema.decodeJsonWith_encodeJsonWith opts inner hwf v, Except.map]
    · have hwf' := Bool.eq_false_iff.mpr hw
      have hnb : inner.canBeNull = false := by
        cases hopt : opts.optionStyle <;> simp_all [OptionStyle.wraps]
      have hne := Schema.encodeJsonWith_ne_null_of_canBeNull_eq_false opts inner hnb v
      simp only [Schema.encodeJsonWith, hwf', Bool.false_eq_true, ↓reduceIte]
      cases hj : inner.encodeJsonWith opts v with
      | null => exact absurd hj hne
      | bool _ | num _ | str _ | arr _ | obj _ =>
        simp only [Schema.decodeJsonWith, hwf', Bool.false_eq_true, ↓reduceIte]
        rw [← hj, Schema.decodeJsonWith_encodeJsonWith opts inner hwf v]; rfl
  | .array elem, hwf, _ =>
    exceptArrayMapMOk (elem.encodeJsonWith opts) (elem.decodeJsonWith opts)
      fun x _ ↦ Schema.decodeJsonWith_encodeJsonWith opts elem hwf x
  | .dict val, hwf, mp => by
    simp only [Schema.isWFFor] at hwf
    simp only [Schema.encodeJsonWith, Schema.decodeJsonWith, StringMap.ofRawTreeMap_toRawTreeMap]
    exact StringMap.mapM_map_ok (val.encodeJsonWith opts) (val.decodeJsonWith opts) mp
      fun x ↦ Schema.decodeJsonWith_encodeJsonWith opts val hwf x
  | .record fields, hwf, v => by
    simp only [Schema.isWFFor, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact decodeRecordJsonMapWith_encodeRecordJsonMapWith opts fields
      (fun f _ hfwf vf ↦ Schema.decodeJsonWith_encodeJsonWith opts f hfwf vf)
      v (fields.encodeRecordJsonMapWith opts v) hwf.1 hwf.2 fun _ _ h ↦ h
  | .tagged vars, hwf, v => by
    simp only [Schema.isWFFor, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact decodeTagged_roundtrip opts vars
      (fun p _ hpwf vp ↦ Schema.decodeJsonWith_encodeJsonWith opts p hpwf vp)
      hwf.1.1 hwf.1.2 hwf.2 v
  | .dynamic _, _, v => WireVal.ofJson_toJson v
  | .named _ body _, hwf, v => Schema.decodeJsonWith_encodeJsonWith opts body hwf v
termination_by s _ _ => sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Default JSON round-trip corollary for any well-formed `Schema`. -/
theorem Schema.decodeJson_encodeJson (s : Schema) (hwf : s.WF) (v : s.Denote) :
    s.decodeJson (s.encodeJson v) = .ok v :=
  Schema.decodeJsonWith_encodeJsonWith {} s hwf v

/-- `Schema.encodeJson` is injective on every well-formed `Schema`. -/
theorem Schema.encodeJson_injective (s : Schema) (hwf : s.WF) {v₁ v₂ : s.Denote}
    (h : s.encodeJson v₁ = s.encodeJson v₂) : v₁ = v₂ := by
  have h1 := congrArg s.decodeJson h
  rw [s.decodeJson_encodeJson hwf, s.decodeJson_encodeJson hwf] at h1
  exact Except.ok.inj h1

/-! ## Typeclass round-trip and injectivity corollaries -/

theorem LawfulScalarCodec.decodeText_encodeText {α : Type} [ScalarCodec α]
    [law : LawfulScalarCodec α] (x : α) :
    ScalarCodec.decodeText (ScalarCodec.encodeText x) = .ok x := by
  simp [ScalarCodec.decodeText, ScalarCodec.encodeText, law.ofScalar_toScalar, bind, Except.bind]

theorem LawfulScalarCodec.toScalar_injective {α : Type} [inst : ScalarCodec α]
    [law : LawfulScalarCodec α] : Function.Injective inst.toScalar := by
  intro x y h
  have hx := law.ofScalar_toScalar x
  have hy := law.ofScalar_toScalar y
  rw [h] at hx; exact Except.ok.inj (hx.symm.trans hy)

theorem LawfulWireCodec.decodeJsonWith_encodeJsonWith {α : Type} [inst : WireCodec α]
    [law : LawfulWireCodec α] (opts : JsonOptions) (hwf : inst.schema.isWFFor opts = true)
    (x : α) : WireCodec.decodeJsonWith opts (WireCodec.encodeJsonWith opts x) = .ok x := by
  simp [WireCodec.decodeJsonWith, WireCodec.encodeJsonWith,
    Schema.decodeJsonWith_encodeJsonWith opts inst.schema hwf, law.ofWire_toWire,
    bind, Except.bind]

theorem LawfulWireCodec.decodeJson_encodeJson {α : Type} [WireCodec α] [law : LawfulWireCodec α]
    (x : α) : WireCodec.decodeJson (WireCodec.encodeJson x) = .ok x :=
  LawfulWireCodec.decodeJsonWith_encodeJsonWith {} law.wf x

/-- Kernel-verified binary round-trip soundness for any `[LawfulWireCodec α]`. -/
@[simp] theorem LawfulWireCodec.decodeBinary_encodeBinary {α : Type} [WireCodec α]
    [hl : LawfulWireCodec α] (a : α) :
    WireCodec.decodeBinary (WireCodec.encodeBinary a) = .ok a := by
  simp [WireCodec.decodeBinary, WireCodec.encodeBinary, Except.bind, hl.ofWire_toWire]

theorem LawfulWireCodec.toWire_injective {α : Type} [inst : WireCodec α]
    [law : LawfulWireCodec α] : Function.Injective inst.toWire := by
  intro x y h
  have hx := law.ofWire_toWire x
  have hy := law.ofWire_toWire y
  rw [h] at hx; exact Except.ok.inj (hx.symm.trans hy)

end PolyFunServer.Schema
