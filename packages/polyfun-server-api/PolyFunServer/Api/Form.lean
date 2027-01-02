module

public import PolyFunServer.Api.Request

/-!
# Form URL-encoded request bodies

Provides pure codecs, lookup helpers, the `BodyCodec UrlEncodedForm` instance, and the
kernel-verified round-trip theorem `decodeFormUrlEncoded_encodeFormUrlEncoded` for
`application/x-www-form-urlencoded`, reusing `PolyFunServer.Schema`'s verified
`percentEncode` / `percentDecode`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-- Decoded `application/x-www-form-urlencoded` body preserving field order and duplicates. -/
structure UrlEncodedForm where
  /-- Ordered `(key, value)` form fields. -/
  fields : List (String × String)
  deriving DecidableEq, BEq, Repr

namespace UrlEncodedForm

/-- Look up the first value for field `name`. -/
def lookup (form : UrlEncodedForm) (name : String) : Option String :=
  (form.fields.find? fun p ↦ p.1 == name).map Prod.snd

/-- Look up all values for field `name`, preserving wire order. -/
def lookupAll (form : UrlEncodedForm) (name : String) : List String :=
  form.fields.filterMap fun p ↦ if p.1 == name then some p.2 else none

/-- Decode the first value for field `name` using a `ScalarCodec` instance. -/
def decodeField {α : Type} [ScalarCodec α] (form : UrlEncodedForm) (name : String) :
    Except DecodeError α :=
  match form.lookup name with
  | none => .error (.missingField name)
  | some raw => ScalarCodec.decodeText raw

end UrlEncodedForm

/-- Replace `'+'` with `' '` for `application/x-www-form-urlencoded` decoding. -/
def plusToSpace (s : String) : String :=
  String.ofList (s.toList.map fun c ↦ if c == '+' then ' ' else c)

/-- Encode a `UrlEncodedForm` as `application/x-www-form-urlencoded` UTF-8 bytes. -/
def encodeFormUrlEncoded (form : UrlEncodedForm) : ByteArray :=
  match form.fields with
  | [] => ByteArray.empty
  | fs =>
    let pairs := fs.map fun (k, v) ↦ percentEncode k ++ "=" ++ percentEncode v
    (String.intercalate "&" pairs).toUTF8

/-- Decode a single `k=v` form entry (`k` without `'='` is treated as `k=""`). -/
def decodeFormEntry (raw : List Char) : Except DecodeError (String × String) :=
  match splitFirstChar '=' raw with
  | none => (percentDecode (plusToSpace (String.ofList raw))).map (·, "")
  | some (kc, vc) => do
    let k ← percentDecode (plusToSpace (String.ofList kc))
    let v ← percentDecode (plusToSpace (String.ofList vc))
    pure (k, v)

/-- Decode `application/x-www-form-urlencoded` bytes into a `UrlEncodedForm`. -/
def decodeFormUrlEncoded (bytes : ByteArray) : Except DecodeError UrlEncodedForm :=
  match String.fromUTF8? bytes with
  | none => .error (.parse "UTF-8 form body" "invalid UTF-8")
  | some text =>
    if text.isEmpty then .ok ⟨[]⟩
    else ((splitCharsOn '&' text.toList).mapM decodeFormEntry).map UrlEncodedForm.mk

/-! ### Round-trip proof for `UrlEncodedForm` -/

private theorem plusToSpace_of_not_mem (s : String) (h : '+' ∉ s.toList) :
    plusToSpace s = s := by
  have hmap : s.toList.map (fun c ↦ if c == '+' then ' ' else c) = s.toList := by
    simpa using List.map_congr_left (f := fun c ↦ if c == '+' then ' ' else c) (g := id)
      (l := s.toList) fun c hc ↦ by
        have hne : c ≠ '+' := fun heq ↦ h (heq ▸ hc)
        simp [hne]
  simp only [plusToSpace, hmap, String.ofList_toList]

private theorem decodeFormEntry_encode (k v : String) :
    decodeFormEntry (percentEncode k ++ "=" ++ percentEncode v).toList = .ok (k, v) := by
  have hlist : (percentEncode k ++ "=" ++ percentEncode v).toList =
      (percentEncode k).toList ++ '=' :: (percentEncode v).toList := by
    simp [String.toList_append, List.append_assoc]
  unfold decodeFormEntry
  rw [hlist, splitFirstChar_append_sep '=' _ _ (char_not_mem_percentEncode '=' (by decide) k)]
  simp only [String.ofList_toList,
    plusToSpace_of_not_mem _ (char_not_mem_percentEncode '+' (by decide) k),
    plusToSpace_of_not_mem _ (char_not_mem_percentEncode '+' (by decide) v),
    percentDecode_percentEncode, bind, Except.bind, pure, Except.pure]

/-- Decoding an encoded `UrlEncodedForm` always recovers the exact original form. -/
theorem decodeFormUrlEncoded_encodeFormUrlEncoded (form : UrlEncodedForm) :
    decodeFormUrlEncoded (encodeFormUrlEncoded form) = .ok form := by
  rcases form with ⟨fields⟩
  cases fields with
  | nil => rfl
  | cons hd tl =>
    let pairs := (hd :: tl).map fun (k, v) ↦ percentEncode k ++ "=" ++ percentEncode v
    have hnonempty : (String.intercalate "&" pairs).isEmpty = false := by
      cases h : (String.intercalate "&" pairs).isEmpty with
      | false => rfl
      | true =>
        have hlen := congrArg (fun s ↦ s.toList.length) (String.isEmpty_iff.mp h)
        simp [pairs, String.toList_intercalate, String.toList_append] at hlen
    have hlist : (String.intercalate "&" pairs).toList =
        List.intercalate ['&'] (pairs.map String.toList) := by
      simp [String.toList_intercalate]
    have hnoAmp : ∀ xs ∈ pairs.map String.toList, '&' ∉ xs := by
      intro xs hxs; simp only [pairs, List.mem_map] at hxs
      rcases hxs with ⟨_, ⟨⟨k, v⟩, _, rfl⟩, rfl⟩
      simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨⟨char_not_mem_percentEncode '&' (by decide) k, by decide⟩,
        char_not_mem_percentEncode '&' (by decide) v⟩
    have hmap : ∀ (fs : List (String × String)),
        (fs.map fun (k, v) ↦ (percentEncode k ++ "=" ++ percentEncode v).toList).mapM
          decodeFormEntry = .ok fs := fun fs ↦ by
      induction fs with
      | nil => rfl
      | cons p rest ih =>
        simp only [List.map_cons, List.mapM_cons, decodeFormEntry_encode p.1 p.2, ih,
          bind, Except.bind, pure, Except.pure]
    have hnePairs : pairs.map String.toList ≠ [] := by simp [pairs]
    dsimp only [pairs] at hnonempty hlist hnoAmp hnePairs
    simp only [encodeFormUrlEncoded, decodeFormUrlEncoded, String.toUTF8_eq_toByteArray,
      fromUTF8?_toByteArray]
    rw [hnonempty, hlist, splitCharsOn_intercalate '&' _ hnePairs hnoAmp]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def, hmap (hd :: tl),
      Except.map]

/-- Lawful `BodyCodec` instance for `application/x-www-form-urlencoded` bodies. -/
instance (priority := high) instBodyCodecForm : BodyCodec UrlEncodedForm where
  encodeBody form := .raw "application/x-www-form-urlencoded" (encodeFormUrlEncoded form)
  decodeBody
    | .raw actualCt bs =>
      if mediaTypeEssence actualCt == "application/x-www-form-urlencoded" then
        decodeFormUrlEncoded bs
      else .error (.parse "application/x-www-form-urlencoded" actualCt)
    | .empty => .ok ⟨[]⟩
    | .json _ => .error (.parse "form body" "json")
  partMeta :=
    { body? := some { contentType := "application/x-www-form-urlencoded", required := false } }

instance (priority := high) instLawfulBodyCodecForm : LawfulBodyCodec UrlEncodedForm where
  decode_encode form := by
    have hct : mediaTypeEssence "application/x-www-form-urlencoded" ==
        "application/x-www-form-urlencoded" := by decide
    simp [BodyCodec.encodeBody, BodyCodec.decodeBody, hct,
      decodeFormUrlEncoded_encodeFormUrlEncoded]

end PolyFunServer.Api
