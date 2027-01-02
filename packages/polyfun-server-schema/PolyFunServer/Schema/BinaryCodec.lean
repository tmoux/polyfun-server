module

public import PolyFunServer.Schema.Schema
public import PolyFunServer.Schema.DecodeError
public import PolyFunServer.Schema.TextCodec

/-!
# Canonical kernel-verified binary codec for `Schema`

Provides a compact, deterministic binary wire format over `Schema` / `Entries` / `Scalar`
with kernel-verified round-trip soundness (`decodeBinary_encodeBinary`) requiring no
external axioms and no `Schema.WF` hypothesis:

* Unsigned LEB128 varints (`encodeVarNat` / `decodeVarNat`) rejecting non-canonical trailing zeros.
* ZigZag encoding for signed integers (`encodeZigZag` / `decodeZigZag`).
* Length-prefixed UTF-8 byte arrays for `String` and raw bytes for `ByteArray`.
* Tag-free sequential record fields and varint-discriminated tagged union variants.
* Unified decoder parameterized by `Option BinaryLimits`, enforcing varint, length, depth, and
  cumulative total-node budgets (`BinaryLimits.maxTotalNodes`) on untrusted wire inputs.
-/

@[expose] public section

namespace PolyFunServer.Schema

/-! ## Canonical unsigned LEB128 varints and ZigZag integers -/

/-- Limits applied by `decodeBinaryBounded` when decoding untrusted wire inputs. -/
structure BinaryLimits where
  /-- Maximum byte length of any single LEB128 varint (10 bytes covers all `UInt64` values). -/
  maxVarintBytes : Nat := 10
  /-- Maximum element count for arrays, lists, `.dict` maps, and `.dynamic` containers. -/
  maxCollectionSize : Nat := 65536
  /-- Maximum UTF-8 byte length for strings. -/
  maxStringBytes : Nat := 1024 * 1024
  /-- Maximum byte length for raw `ByteArray` scalars and `.dynamic` `WireVal` frames. -/
  maxBlobBytes : Nat := 16 * 1024 * 1024
  /-- Maximum nesting depth for recursive `WireVal` payloads. -/
  maxDepth : Nat := 64
  /-- Cumulative total node budget across all decoded elements and values (blocks amplification). -/
  maxTotalNodes : Nat := 100000
  deriving DecidableEq, Repr

/-- Encode a `Nat` as canonical unsigned LEB128 bytes. -/
def encodeVarNat (n : Nat) : List UInt8 :=
  if h : n < 128 then
    [n.toUInt8]
  else
    have : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
    (n % 128 + 128).toUInt8 :: encodeVarNat (n / 128)
termination_by n

namespace BinaryCodecInternal

/-- Unified accumulator loop for LEB128 varint decoding with optional byte-length cap. -/
def decodeVarNatWithAux (maxBytes : Option Nat) (shift acc : Nat) :
    List UInt8 → Except DecodeError (Nat × List UInt8)
  | [] => .error (.parse "varint" "unexpected end of input")
  | b :: rest =>
    if maxBytes == some 0 then
      .error (.parse "varint" "varint exceeds maximum byte length")
    else
      let val := b.toNat
      if val < 128 then
        if shift > 0 && val == 0 then
          .error (.parse "varint" "non-canonical trailing zero byte")
        else
          .ok (acc + (val <<< shift), rest)
      else
        decodeVarNatWithAux (maxBytes.map (· - 1)) (shift + 7) (acc + ((val - 128) <<< shift)) rest

/-- Decode a varint applying the optional `maxVarintBytes` cap from `lim`. -/
def decodeVarNatWith (lim : Option BinaryLimits) (bs : List UInt8) :
    Except DecodeError (Nat × List UInt8) :=
  decodeVarNatWithAux (lim.map (·.maxVarintBytes)) 0 0 bs

/-- Charge one node against `budget` when decoding under `some limits`. -/
def chargeNode (lim : Option BinaryLimits) (budget : Nat) :
    Except DecodeError Nat :=
  match lim with
  | none => .ok budget
  | some _ =>
    if budget == 0 then .error (.parse "binary" "decoded node budget exceeded")
    else .ok (budget - 1)

/-- Enforce a numeric limit from `lim` when bounded decoding is active. -/
def checkLimit (lim : Option BinaryLimits) (cap : BinaryLimits → Nat)
    (n : Nat) (tag msg : String) : Except DecodeError Unit :=
  match lim with
  | none => .ok ()
  | some l => if n > cap l then .error (.parse tag msg) else .ok ()

/-- Decode a length-prefixed byte slice with optional `BinaryLimits`. -/
def decodeRawBytes (lim : Option BinaryLimits) (cap : BinaryLimits → Nat)
    (tag msg : String) (bs : List UInt8) : Except DecodeError (ByteArray × List UInt8) := do
  let (len, rest) ← decodeVarNatWith lim bs
  checkLimit lim cap len tag msg
  if rest.length < len then
    .error (.parse tag "unexpected end of byte array")
  else
    pure (ByteArray.mk (rest.take len).toArray, rest.drop len)

/-- Validate that `xs` is strictly sorted by `compare` and wrap it as a `StringMap`. -/
def stringMapOfSorted {α : Type} (xs : List (String × α)) : Except DecodeError (StringMap α) :=
  match StringMap.ofSorted? xs with
  | some m => .ok m
  | none => .error (.parse "dict" "map keys are not strictly sorted")

/-- Tail-recursive list encoder helper. -/
def encodeListBinaryRev {α : Type} (enc : α → List UInt8) :
    List α → List UInt8 → List UInt8
  | [], acc => acc
  | x :: xs, acc => encodeListBinaryRev enc xs ((enc x).reverse ++ acc)

/-- Encode a list of elements consecutively using `enc` (tail-recursive). -/
def encodeListBinary {α : Type} (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  (encodeListBinaryRev enc xs []).reverse

/-- Tail-recursive decoder threading a cumulative node budget. -/
def decodeListBudgetAux {α : Type}
    (dec : Nat → List UInt8 → Except DecodeError (α × Nat × List UInt8)) :
    Nat → Nat → List UInt8 → List α → Except DecodeError (List α × Nat × List UInt8)
  | 0, budget, bs, acc => .ok (acc.reverse, budget, bs)
  | n + 1, budget, bs, acc => do
    let (x, budget1, rest1) ← dec budget bs
    decodeListBudgetAux dec n budget1 rest1 (x :: acc)

/-- Decode a `(String, α)` entry threading optional `BinaryLimits` and node budget. -/
def decodeEntryWith {α : Type} (lim : Option BinaryLimits)
    (valDec : Nat → List UInt8 → Except DecodeError (α × Nat × List UInt8))
    (budget : Nat) (bs : List UInt8) :
    Except DecodeError ((String × α) × Nat × List UInt8) := do
  let (k, r1) ← decodeRawBytes lim (·.maxStringBytes) "string" "string length exceeds limit" bs
  match String.fromUTF8? k with
  | none => .error (.parse "string" "invalid UTF-8 sequence")
  | some s =>
    let (v, b2, r2) ← valDec budget r1
    pure ((s, v), b2, r2)

end BinaryCodecInternal

/-- Decode a canonical unsigned LEB128 varint from the front of `bs`. -/
def decodeVarNat (bs : List UInt8) : Except DecodeError (Nat × List UInt8) :=
  BinaryCodecInternal.decodeVarNatWithAux none 0 0 bs

/-- Decode a bounded canonical unsigned LEB128 varint from the front of `bs`. -/
def decodeVarNatBounded (maxBytes : Nat) (bs : List UInt8) :
    Except DecodeError (Nat × List UInt8) :=
  BinaryCodecInternal.decodeVarNatWithAux (some maxBytes) 0 0 bs

private theorem decodeVarNatWith_none : BinaryCodecInternal.decodeVarNatWith none = decodeVarNat :=
  rfl

private theorem shiftLeft_add_step (n shift : Nat) :
    (n % 128) <<< shift + (n / 128) <<< (shift + 7) = n <<< shift := by
  simp only [Nat.shiftLeft_eq, Nat.pow_add, show (2 : Nat) ^ 7 = 128 by decide]
  rw [← show (n % 128 + n / 128 * 128) * 2 ^ shift =
      n % 128 * 2 ^ shift + n / 128 * (2 ^ shift * 128) by
    rw [Nat.add_mul, Nat.mul_comm (2 ^ shift) 128, Nat.mul_assoc]]
  rw [show n % 128 + n / 128 * 128 = n by omega]

private theorem decodeVarNatWithAux_none_encodeVarNat :
    ∀ (n shift acc : Nat) (rest : List UInt8), (shift = 0 ∨ 0 < n) →
      BinaryCodecInternal.decodeVarNatWithAux none shift acc (encodeVarNat n ++ rest) =
        .ok (acc + (n <<< shift), rest) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro shift acc rest hcanon
    rw [encodeVarNat]
    by_cases hlt : n < 128
    · have htn : n.toUInt8.toNat = n := by
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 256)]
      have hnc : (decide (shift > 0) && (n == 0)) = false :=
        hcanon.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [show n ≠ 0 by omega])
      rw [dite_eq_left hlt, List.singleton_append, BinaryCodecInternal.decodeVarNatWithAux]
      simp [htn, hlt, hnc]
    · have hdiv_lt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      have htn : (n % 128 + 128).toUInt8.toNat = n % 128 + 128 := by
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n % 128 + 128 < 256)]
      simp only [dite_eq_right hlt, List.cons_append, BinaryCodecInternal.decodeVarNatWithAux,
        Option.map_none, show (none == some 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        htn, show ¬(n % 128 + 128 < 128) by omega, Nat.add_sub_cancel]
      rw [ih (n / 128) hdiv_lt (shift + 7) (acc + (n % 128) <<< shift) rest (.inr (by omega)),
        Nat.add_assoc, shiftLeft_add_step]

/-- Decoding an encoded varint recovers the exact value and unconsumed suffix. -/
@[simp] theorem decodeVarNat_encodeVarNat (n : Nat) (rest : List UInt8) :
    decodeVarNat (encodeVarNat n ++ rest) = .ok (n, rest) := by
  simpa [decodeVarNat] using decodeVarNatWithAux_none_encodeVarNat n 0 0 rest (.inl rfl)

/-- ZigZag map embedding signed integers into natural numbers (`0 ↦ 0, -1 ↦ 1, 1 ↦ 2, ...`). -/
def encodeZigZag : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- Inverse ZigZag map decoding natural numbers back into signed integers. -/
def decodeZigZag (n : Nat) : Int :=
  if n % 2 = 0 then .ofNat (n / 2) else .negSucc (n / 2)

@[simp] theorem decodeZigZag_encodeZigZag (i : Int) : decodeZigZag (encodeZigZag i) = i := by
  cases i <;> simp [encodeZigZag, decodeZigZag] <;> omega

/-! ## Binary scalar codecs (UTF-8 strings) -/

/-- Encode a `Scalar` value to canonical bytes (length-prefixed UTF-8 for `.string`). -/
def Scalar.encodeBinaryBytes : (s : Scalar) → s.Denote → List UInt8
  | .unit, () => []
  | .bool, false => [0]
  | .bool, true => [1]
  | .nat, n => encodeVarNat n
  | .int, i => encodeVarNat (encodeZigZag i)
  | .string, str =>
    let bs := str.toByteArray
    encodeVarNat bs.size ++ bs.data.toList
  | .bytes, bs => encodeVarNat bs.size ++ bs.data.toList

/-- Decode a `Scalar` value with optional `BinaryLimits`. -/
def Scalar.decodeBinaryBytesWith (lim : Option BinaryLimits) :
    (s : Scalar) → List UInt8 → Except DecodeError (s.Denote × List UInt8)
  | .unit, bs => .ok ((), bs)
  | .bool, 0 :: rest => .ok (false, rest)
  | .bool, 1 :: rest => .ok (true, rest)
  | .bool, _ => .error (.parse "bool" "expected byte 0 or 1")
  | .nat, bs => BinaryCodecInternal.decodeVarNatWith lim bs
  | .int, bs => do
    let (z, rest) ← BinaryCodecInternal.decodeVarNatWith lim bs
    pure (decodeZigZag z, rest)
  | .string, bs => do
    let (raw, rest) ← BinaryCodecInternal.decodeRawBytes lim (·.maxStringBytes) "string"
      "string length exceeds limit" bs
    match String.fromUTF8? raw with
    | some str => pure (str, rest)
    | none => .error (.parse "string" "invalid UTF-8 sequence")
  | .bytes, bs =>
    BinaryCodecInternal.decodeRawBytes lim (·.maxBlobBytes) "bytes"
      "byte array length exceeds limit" bs

/-- Unbounded scalar binary decoder. -/
abbrev Scalar.decodeBinaryBytes := Scalar.decodeBinaryBytesWith none

private theorem decodeRawBytes_none_encode (cap : BinaryLimits → Nat) (tag msg : String)
    (bs : ByteArray) (rest : List UInt8) :
    BinaryCodecInternal.decodeRawBytes none cap tag msg
        (encodeVarNat bs.size ++ bs.data.toList ++ rest) =
      .ok (bs, rest) := by
  have hlen : bs.size = bs.data.toList.length := rfl
  rw [BinaryCodecInternal.decodeRawBytes, List.append_assoc, decodeVarNatWith_none,
    decodeVarNat_encodeVarNat]
  simp only [BinaryCodecInternal.checkLimit, bind, Except.bind, pure, Except.pure, hlen]
  rw [ite_eq_right (by rw [List.length_append]; omega)]
  simp only [List.take_left, List.drop_left]

/-- Decoding an encoded scalar value recovers the exact value and unconsumed suffix. -/
theorem Scalar.decodeBinaryBytes_encodeBinaryBytes :
    ∀ (s : Scalar) (v : s.Denote) (rest : List UInt8),
      s.decodeBinaryBytes (s.encodeBinaryBytes v ++ rest) = .ok (v, rest)
  | .unit, (), _ | .bool, false, _ | .bool, true, _ => rfl
  | .nat, _, _ => by
    simp [encodeBinaryBytes, decodeBinaryBytes, decodeBinaryBytesWith, decodeVarNatWith_none]
  | .int, _, _ => by
    simp [encodeBinaryBytes, decodeBinaryBytes, decodeBinaryBytesWith, decodeVarNatWith_none,
      bind, Except.bind, pure, Except.pure]
  | .string, str, rest => by
    simp only [encodeBinaryBytes, decodeBinaryBytes, decodeBinaryBytesWith,
      decodeRawBytes_none_encode, bind, Except.bind, pure, Except.pure, fromUTF8?_toByteArray]
  | .bytes, bs, rest => decodeRawBytes_none_encode _ _ _ bs rest

/-! ## List and map proof helpers -/

private theorem stringMapOfSorted_toList {α : Type} (m : StringMap α) :
    BinaryCodecInternal.stringMapOfSorted m.toList = .ok m := by
  simp [BinaryCodecInternal.stringMapOfSorted]

private theorem encodeListBinaryRev_eq {α : Type} (enc : α → List UInt8)
    (xs : List α) (acc : List UInt8) :
    (BinaryCodecInternal.encodeListBinaryRev enc xs acc).reverse = acc.reverse ++ xs.flatMap enc :=
  by
  induction xs generalizing acc with
  | nil => simp [BinaryCodecInternal.encodeListBinaryRev]
  | cons _ _ ih =>
    simp [BinaryCodecInternal.encodeListBinaryRev, ih, List.reverse_append, List.append_assoc]

private theorem encodeListBinary_cons {α : Type} (enc : α → List UInt8) (x : α) (xs : List α) :
    BinaryCodecInternal.encodeListBinary enc (x :: xs) =
      enc x ++ BinaryCodecInternal.encodeListBinary enc xs := by
  simp [BinaryCodecInternal.encodeListBinary, encodeListBinaryRev_eq]

private theorem decodeListBudgetAux_encode {α : Type}
    (enc : α → List UInt8)
    (dec : Nat → List UInt8 → Except DecodeError (α × Nat × List UInt8))
    {xs : List α} (hdec : ∀ x ∈ xs, ∀ budget rest,
      dec budget (enc x ++ rest) = .ok (x, budget, rest)) :
    ∀ (ys : List α) (budget : Nat) (acc : List α) (rest : List UInt8),
      (∀ y ∈ ys, y ∈ xs) →
      BinaryCodecInternal.decodeListBudgetAux dec ys.length budget
          (BinaryCodecInternal.encodeListBinary enc ys ++ rest) acc =
        .ok (acc.reverse ++ ys, budget, rest)
  | [], _, _, _, _ => by
    simp [BinaryCodecInternal.decodeListBudgetAux, BinaryCodecInternal.encodeListBinary,
      BinaryCodecInternal.encodeListBinaryRev]
  | y :: ys, budget, acc, rest, hsub => by
    rw [List.length_cons, encodeListBinary_cons, List.append_assoc]
    simp only [BinaryCodecInternal.decodeListBudgetAux, hdec y (hsub y List.mem_cons_self),
      bind, Except.bind]
    rw [decodeListBudgetAux_encode enc dec hdec ys budget (y :: acc) rest
      (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz))]
    simp [List.reverse_cons, List.append_assoc]

private theorem decodeListBudget_encode {α : Type}
    (enc : α → List UInt8)
    (dec : Nat → List UInt8 → Except DecodeError (α × Nat × List UInt8))
    (xs : List α) (budget : Nat) (rest : List UInt8)
    (hdec : ∀ x ∈ xs, ∀ b suf, dec b (enc x ++ suf) = .ok (x, b, suf)) :
    BinaryCodecInternal.decodeListBudgetAux dec xs.length budget
        (BinaryCodecInternal.encodeListBinary enc xs ++ rest) [] =
      .ok (xs, budget, rest) := by
  simpa using decodeListBudgetAux_encode enc dec hdec xs budget [] rest (fun _ h ↦ h)

/-! ## Binary codec for `WireVal.Raw` (unified bounded/unbounded with node budget) -/

/-- Encode a `WireVal.Raw` into canonical binary bytes
(`0=null, 1=bool, 2=int, 3=str, 4=arr, 5=obj`). -/
def WireVal.Raw.encodeBinaryBytes : WireVal.Raw → List UInt8
  | .null => [0]
  | .bool false => [1, 0]
  | .bool true => [1, 1]
  | .int n => 2 :: encodeVarNat (encodeZigZag n)
  | .str s => 3 :: Scalar.encodeBinaryBytes .string s
  | .arr items => 4 :: (encodeVarNat items.length ++ encodeList items)
  | .obj fields => 5 :: (encodeVarNat fields.length ++ encodeEntries fields)
where
  /-- Encode a list of `WireVal.Raw`s consecutively. -/
  encodeList : List WireVal.Raw → List UInt8
    | [] => []
    | x :: xs => encodeBinaryBytes x ++ encodeList xs
  /-- Encode a list of `(String, WireVal.Raw)` entries consecutively. -/
  encodeEntries : List (String × WireVal.Raw) → List UInt8
    | [] => []
    | (k, v) :: rest =>
      Scalar.encodeBinaryBytes .string k ++ encodeBinaryBytes v ++ encodeEntries rest

/-- Decode a `WireVal.Raw` enforcing optional `BinaryLimits`, nesting depth, and node budget. -/
def WireVal.Raw.decodeBinaryBytesWith (lim : Option BinaryLimits) :
    Nat → Nat → List UInt8 → Except DecodeError (WireVal.Raw × Nat × List UInt8)
  | 0, _, _ => .error (.parse "json" "WireVal exceeds maximum nesting depth")
  | _ + 1, budget, 0 :: rest => do
    let b' ← BinaryCodecInternal.chargeNode lim budget; pure (.null, b', rest)
  | _ + 1, budget, 1 :: 0 :: rest => do
    let b' ← BinaryCodecInternal.chargeNode lim budget; pure (.bool false, b', rest)
  | _ + 1, budget, 1 :: 1 :: rest => do
    let b' ← BinaryCodecInternal.chargeNode lim budget; pure (.bool true, b', rest)
  | _ + 1, _, 1 :: _ => .error (.parse "bool" "expected byte 0 or 1")
  | _ + 1, budget, 2 :: rest => do
    let b' ← BinaryCodecInternal.chargeNode lim budget
    let (z, rest') ← BinaryCodecInternal.decodeVarNatWith lim rest
    pure (.int (decodeZigZag z), b', rest')
  | _ + 1, budget, 3 :: rest => do
    let b' ← BinaryCodecInternal.chargeNode lim budget
    let (s, rest') ← Scalar.decodeBinaryBytesWith lim .string rest
    pure (.str s, b', rest')
  | fuel + 1, budget, 4 :: rest => do
    let b' ← BinaryCodecInternal.chargeNode lim budget
    let (len, rest1) ← BinaryCodecInternal.decodeVarNatWith lim rest
    BinaryCodecInternal.checkLimit lim (·.maxCollectionSize) len "array"
      "WireVal array length exceeds limit"
    let (items, b2, rest2) ← BinaryCodecInternal.decodeListBudgetAux
      (decodeBinaryBytesWith lim fuel) len b' rest1 []
    pure (.arr items, b2, rest2)
  | fuel + 1, budget, 5 :: rest => do
    let b' ← BinaryCodecInternal.chargeNode lim budget
    let (len, rest1) ← BinaryCodecInternal.decodeVarNatWith lim rest
    BinaryCodecInternal.checkLimit lim (·.maxCollectionSize) len "dict"
      "WireVal object length exceeds limit"
    let (es, b2, rest2) ← BinaryCodecInternal.decodeListBudgetAux
      (BinaryCodecInternal.decodeEntryWith lim (decodeBinaryBytesWith lim fuel)) len b' rest1 []
    pure (.obj es, b2, rest2)
  | _ + 1, _, _ => .error (.parse "json" "invalid WireVal tag byte")

private theorem encodeWireValList_eq (xs : List WireVal.Raw) :
    WireVal.Raw.encodeBinaryBytes.encodeList xs =
      BinaryCodecInternal.encodeListBinary WireVal.Raw.encodeBinaryBytes xs := by
  rw [show BinaryCodecInternal.encodeListBinary WireVal.Raw.encodeBinaryBytes xs =
      xs.flatMap WireVal.Raw.encodeBinaryBytes by
    simpa [BinaryCodecInternal.encodeListBinary] using
      encodeListBinaryRev_eq WireVal.Raw.encodeBinaryBytes xs []]
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [WireVal.Raw.encodeBinaryBytes.encodeList, ih]

private theorem encodeWireValEntries_eq (xs : List (String × WireVal.Raw)) :
    WireVal.Raw.encodeBinaryBytes.encodeEntries xs =
      BinaryCodecInternal.encodeListBinary
        (fun p ↦ Scalar.encodeBinaryBytes .string p.1 ++ WireVal.Raw.encodeBinaryBytes p.2) xs := by
  rw [show BinaryCodecInternal.encodeListBinary
      (fun p ↦ Scalar.encodeBinaryBytes .string p.1 ++ WireVal.Raw.encodeBinaryBytes p.2) xs =
      xs.flatMap (fun p ↦
        Scalar.encodeBinaryBytes .string p.1 ++ WireVal.Raw.encodeBinaryBytes p.2) by
    simpa [BinaryCodecInternal.encodeListBinary] using encodeListBinaryRev_eq _ xs []]
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [WireVal.Raw.encodeBinaryBytes.encodeEntries, ih, List.append_assoc]

private theorem len_le_encodeList_of_mem {α : Type} (f : α → List UInt8)
    {xs : List α} {x : α} (hm : x ∈ xs) :
    (f x).length ≤ (BinaryCodecInternal.encodeListBinary f xs).length := by
  rw [show BinaryCodecInternal.encodeListBinary f xs = xs.flatMap f by
    simpa [BinaryCodecInternal.encodeListBinary] using encodeListBinaryRev_eq f xs []]
  induction xs with
  | nil => cases hm
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append]
    exact (List.mem_cons.mp hm).elim (fun h ↦ h ▸ Nat.le_add_right _ _)
      (fun h ↦ Nat.le_trans (ih h) (Nat.le_add_left _ _))

private theorem decodeEntryWith_none_encode {α : Type}
    (valDec : Nat → List UInt8 → Except DecodeError (α × Nat × List UInt8))
    (k : String) (encV : List UInt8) (v : α) (b : Nat) (suf : List UInt8)
    (hv : valDec b (encV ++ suf) = .ok (v, b, suf)) :
    BinaryCodecInternal.decodeEntryWith none valDec b
        ((Scalar.encodeBinaryBytes .string k ++ encV) ++ suf) = .ok ((k, v), b, suf) := by
  rw [BinaryCodecInternal.decodeEntryWith, Scalar.encodeBinaryBytes, List.append_assoc,
    List.append_assoc, ← List.append_assoc (encodeVarNat k.toByteArray.size),
    decodeRawBytes_none_encode]
  simp only [fromUTF8?_toByteArray, hv, bind, Except.bind, pure, Except.pure]

private theorem decodeWireValBinaryObj_encode (fields : List (String × WireVal.Raw))
    (fuel budget : Nat) (rest : List UInt8)
    (ih : ∀ p ∈ fields, ∀ b suf,
      WireVal.Raw.decodeBinaryBytesWith none fuel b
          (WireVal.Raw.encodeBinaryBytes p.2 ++ suf) =
        .ok (p.2, b, suf)) :
    WireVal.Raw.decodeBinaryBytesWith none (fuel + 1) budget
        (WireVal.Raw.encodeBinaryBytes (.obj fields) ++ rest) = .ok (.obj fields, budget, rest) :=
  by
  have hent : ∀ p ∈ fields, ∀ b suf,
      BinaryCodecInternal.decodeEntryWith none (WireVal.Raw.decodeBinaryBytesWith none fuel) b
        ((Scalar.encodeBinaryBytes .string p.1 ++ WireVal.Raw.encodeBinaryBytes p.2) ++ suf) =
        .ok (p, b, suf) := fun p hp b suf ↦
    decodeEntryWith_none_encode _ p.1 _ p.2 b suf (ih p hp b suf)
  simp only [WireVal.Raw.encodeBinaryBytes, encodeWireValEntries_eq, List.cons_append,
    List.append_assoc, WireVal.Raw.decodeBinaryBytesWith, BinaryCodecInternal.chargeNode,
    decodeVarNatWith_none, decodeVarNat_encodeVarNat, BinaryCodecInternal.checkLimit,
    bind, Except.bind, pure, Except.pure]
  rw [decodeListBudget_encode _ _ fields budget rest hent]

private theorem decodeWireValBinaryWith_none_encode :
    ∀ (v : WireVal.Raw) (fuel budget : Nat) (rest : List UInt8),
      (WireVal.Raw.encodeBinaryBytes v).length ≤ fuel →
      WireVal.Raw.decodeBinaryBytesWith none fuel budget
          (WireVal.Raw.encodeBinaryBytes v ++ rest) =
        .ok (v, budget, rest)
  | v, 0, _, _, h => by
    cases v with
    | bool b => cases b <;> simp [WireVal.Raw.encodeBinaryBytes] at h
    | _ => simp [WireVal.Raw.encodeBinaryBytes] at h
  | .null, _ + 1, _, _, _ | .bool false, _ + 1, _, _, _ | .bool true, _ + 1, _, _, _ => rfl
  | .int _, _ + 1, _, _, _ => by
    simp [WireVal.Raw.encodeBinaryBytes, WireVal.Raw.decodeBinaryBytesWith,
      BinaryCodecInternal.chargeNode, decodeVarNatWith_none, bind, Except.bind, pure, Except.pure]
  | .str _, _ + 1, _, _, _ => by
    simp [WireVal.Raw.encodeBinaryBytes, WireVal.Raw.decodeBinaryBytesWith,
      BinaryCodecInternal.chargeNode, Scalar.decodeBinaryBytes_encodeBinaryBytes .string,
      bind, Except.bind, pure, Except.pure]
  | .arr items, fuel + 1, budget, rest, h => by
    have hitem : ∀ x ∈ items, ∀ b suf,
        WireVal.Raw.decodeBinaryBytesWith none fuel b (WireVal.Raw.encodeBinaryBytes x ++ suf) =
          .ok (x, b, suf) := fun x hx b suf ↦
      decodeWireValBinaryWith_none_encode x fuel b suf (by
        have := len_le_encodeList_of_mem WireVal.Raw.encodeBinaryBytes hx
        rw [← encodeWireValList_eq] at this
        simp only [WireVal.Raw.encodeBinaryBytes, List.length_cons, List.length_append] at h; omega)
    simp only [WireVal.Raw.encodeBinaryBytes, encodeWireValList_eq, List.cons_append,
      List.append_assoc, WireVal.Raw.decodeBinaryBytesWith, BinaryCodecInternal.chargeNode,
      decodeVarNatWith_none, decodeVarNat_encodeVarNat, BinaryCodecInternal.checkLimit,
      bind, Except.bind, pure, Except.pure]
    rw [decodeListBudget_encode _ _ items budget rest hitem]
  | .obj fields, fuel + 1, budget, rest, h =>
    decodeWireValBinaryObj_encode fields fuel budget rest fun p hp b suf ↦
      decodeWireValBinaryWith_none_encode p.2 fuel b suf (by
        have h1 := len_le_encodeList_of_mem
          (fun q : String × WireVal.Raw ↦
            Scalar.encodeBinaryBytes .string q.1 ++ WireVal.Raw.encodeBinaryBytes q.2) hp
        rw [← encodeWireValEntries_eq] at h1
        simp only [List.length_append] at h1
        simp only [WireVal.Raw.encodeBinaryBytes, List.length_cons, List.length_append] at h; omega)
termination_by v _ _ _ _ => sizeOf v
decreasing_by
  · have := List.sizeOf_lt_of_mem hx; simp_wf; omega
  · have h1 := List.sizeOf_lt_of_mem hp
    cases p; simp_wf; simp only [Prod.mk.sizeOf_spec] at h1; omega

/-! ## Binary schema and entry codecs (unified bounded/unbounded) -/

mutual
  /-- Encode a value denoted by `s` to canonical bytes. -/
  def Schema.encodeBinaryBytes : (s : Schema) → s.Denote → List UInt8
    | .scalar s _, v => s.encodeBinaryBytes v
    | .option _, none => [0]
    | .option inner, some v => 1 :: inner.encodeBinaryBytes v
    | .array elem, arr =>
      encodeVarNat arr.size ++
        BinaryCodecInternal.encodeListBinary elem.encodeBinaryBytes arr.toList
    | .dict val, mp =>
      encodeVarNat mp.toList.length ++
        BinaryCodecInternal.encodeListBinary
          (fun p ↦ Scalar.encodeBinaryBytes .string p.1 ++ val.encodeBinaryBytes p.2)
          mp.toList
    | .record fields, v => fields.encodeRecordBinaryBytes v
    | .tagged vars, v =>
      let (idx, payload) := vars.encodeTaggedBinaryBytes v
      encodeVarNat idx ++ payload
    | .dynamic _, v =>
      let payload := WireVal.Raw.encodeBinaryBytes v.val
      encodeVarNat payload.length ++ payload
    | .named _ body _, v => body.encodeBinaryBytes v

  /-- Encode a record payload sequentially without field-name overhead. -/
  def Entries.encodeRecordBinaryBytes : (es : Entries) → es.RecordDenote → List UInt8
    | .nil, () => []
    | .cons _ _ f r, (x, xs) => f.encodeBinaryBytes x ++ r.encodeRecordBinaryBytes xs

  /-- Compute the zero-based variant index and encoded payload for a tagged union value. -/
  def Entries.encodeTaggedBinaryBytes : (es : Entries) → es.TaggedDenote → Nat × List UInt8
    | .nil, e => nomatch e
    | .cons _ _ p _, .inl x => (0, p.encodeBinaryBytes x)
    | .cons _ _ _ r, .inr y =>
      let (k, bs) := r.encodeTaggedBinaryBytes y
      (k + 1, bs)
end

namespace BinaryCodecInternal

/-- Decode a length-framed `.dynamic` `WireVal` with optional `BinaryLimits` and node budget. -/
def decodeDynamicBinaryWith (lim : Option BinaryLimits) (budget : Nat)
    (bs : List UInt8) : Except DecodeError (WireVal × Nat × List UInt8) := do
  let (len, rest1) ← decodeVarNatWith lim bs
  checkLimit lim (·.maxBlobBytes) len "json" "WireVal payload exceeds limit"
  if rest1.length < len then
    .error (.parse "json" "unexpected end of WireVal payload")
  else
    let depth := match lim with | none => len | some l => l.maxDepth
    let (raw, b2, trailing) ← WireVal.Raw.decodeBinaryBytesWith lim depth budget (rest1.take len)
    if trailing.isEmpty then
      if h : raw.isCanonical = true then pure (⟨raw, h⟩, b2, rest1.drop len)
      else .error (.parse "json" "decoded WireVal is not canonical")
    else .error (.parse "json" "unexpected trailing bytes in WireVal payload")

end BinaryCodecInternal

mutual
  /-- Unified binary decoder with optional `BinaryLimits` and cumulative node budget. -/
  def Schema.decodeBinaryBytesWith (lim : Option BinaryLimits) :
      (s : Schema) → Nat → List UInt8 → Except DecodeError (s.Denote × Nat × List UInt8)
    | .scalar s _, budget, bs => do
      let b' ← BinaryCodecInternal.chargeNode lim budget
      let (v, rest) ← s.decodeBinaryBytesWith lim bs
      pure (v, b', rest)
    | .option _, budget, 0 :: rest => do
      let b' ← BinaryCodecInternal.chargeNode lim budget; pure (none, b', rest)
    | .option inner, budget, 1 :: rest => do
      let b' ← BinaryCodecInternal.chargeNode lim budget
      let (v, b2, rest') ← inner.decodeBinaryBytesWith lim b' rest
      pure (some v, b2, rest')
    | .option _, _, _ => .error (.parse "option" "expected tag byte 0 or 1")
    | .array elem, budget, bs => do
      let b' ← BinaryCodecInternal.chargeNode lim budget
      let (len, rest1) ← BinaryCodecInternal.decodeVarNatWith lim bs
      BinaryCodecInternal.checkLimit lim (·.maxCollectionSize) len "array"
        "array length exceeds limit"
      let (xs, b2, rest2) ← BinaryCodecInternal.decodeListBudgetAux
        (elem.decodeBinaryBytesWith lim) len b' rest1 []
      pure (xs.toArray, b2, rest2)
    | .dict val, budget, bs => do
      let b' ← BinaryCodecInternal.chargeNode lim budget
      let (len, rest1) ← BinaryCodecInternal.decodeVarNatWith lim bs
      BinaryCodecInternal.checkLimit lim (·.maxCollectionSize) len "dict"
        "dict length exceeds limit"
      let (es, b2, rest2) ← BinaryCodecInternal.decodeListBudgetAux
        (BinaryCodecInternal.decodeEntryWith lim (val.decodeBinaryBytesWith lim)) len b' rest1 []
      let mp ← BinaryCodecInternal.stringMapOfSorted es
      pure (mp, b2, rest2)
    | .record fields, budget, bs => do
      let b' ← BinaryCodecInternal.chargeNode lim budget
      fields.decodeRecordBinaryBytesWith lim b' bs
    | .tagged vars, budget, bs => do
      let b' ← BinaryCodecInternal.chargeNode lim budget
      let (idx, rest) ← BinaryCodecInternal.decodeVarNatWith lim bs
      vars.decodeTaggedBinaryBytesWith lim idx b' rest
    | .dynamic _, budget, bs => BinaryCodecInternal.decodeDynamicBinaryWith lim budget bs
    | .named _ body _, budget, bs => body.decodeBinaryBytesWith lim budget bs

  /-- Decode a record payload sequentially with optional `BinaryLimits` and node budget. -/
  def Entries.decodeRecordBinaryBytesWith (lim : Option BinaryLimits) :
      (es : Entries) → Nat → List UInt8 → Except DecodeError (es.RecordDenote × Nat × List UInt8)
    | .nil, budget, bs => .ok ((), budget, bs)
    | .cons _ _ f r, budget, bs => do
      let (x, b1, rest1) ← f.decodeBinaryBytesWith lim budget bs
      let (xs, b2, rest2) ← r.decodeRecordBinaryBytesWith lim b1 rest1
      pure ((x, xs), b2, rest2)

  /-- Decode a tagged union variant at index `idx` with optional `BinaryLimits` and node budget. -/
  def Entries.decodeTaggedBinaryBytesWith (lim : Option BinaryLimits) :
      (es : Entries) → Nat → Nat → List UInt8 →
        Except DecodeError (es.TaggedDenote × Nat × List UInt8)
    | .nil, _, _, _ => .error (.parse "tagged" "variant tag out of range")
    | .cons _ _ p _, 0, budget, bs => do
      let (x, b', rest) ← p.decodeBinaryBytesWith lim budget bs
      pure (.inl x, b', rest)
    | .cons _ _ _ r, k + 1, budget, bs => do
      let (y, b', rest) ← r.decodeTaggedBinaryBytesWith lim k budget bs
      pure (.inr y, b', rest)
end

mutual
  /-- Prefix round-trip soundness for unbounded `Schema.decodeBinaryBytesWith none`. -/
  theorem Schema.decodeBinaryBytesWith_none_encode :
      ∀ (s : Schema) (v : s.Denote) (budget : Nat) (rest : List UInt8),
        s.decodeBinaryBytesWith none budget (s.encodeBinaryBytes v ++ rest) = .ok (v, budget, rest)
    | .scalar s _, v, _, rest => by
      simp [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith, BinaryCodecInternal.chargeNode,
        s.decodeBinaryBytes_encodeBinaryBytes v rest, bind, Except.bind, pure, Except.pure]
    | .option _, none, _, _ => rfl
    | .option inner, some v, budget, rest => by
      simp [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith, BinaryCodecInternal.chargeNode,
        inner.decodeBinaryBytesWith_none_encode v budget rest,
        bind, Except.bind, pure, Except.pure]
    | .array elem, arr, budget, rest => by
      have hlen : arr.size = arr.toList.length := by simp
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith,
        BinaryCodecInternal.chargeNode, List.append_assoc, decodeVarNatWith_none,
        decodeVarNat_encodeVarNat, BinaryCodecInternal.checkLimit,
        bind, Except.bind, pure, Except.pure, hlen]
      rw [decodeListBudget_encode _ _ arr.toList budget rest
        fun x _ b suf ↦ elem.decodeBinaryBytesWith_none_encode x b suf]
    | .dict val, mp, budget, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith,
        BinaryCodecInternal.chargeNode, List.append_assoc, decodeVarNatWith_none,
        decodeVarNat_encodeVarNat, BinaryCodecInternal.checkLimit,
        bind, Except.bind, pure, Except.pure]
      rw [decodeListBudget_encode _ _ mp.toList budget rest fun p _ b suf ↦
        decodeEntryWith_none_encode _ p.1 _ p.2 b suf
          (val.decodeBinaryBytesWith_none_encode p.2 b suf)]
      simp [stringMapOfSorted_toList]
    | .record fields, v, budget, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith,
        BinaryCodecInternal.chargeNode, bind, Except.bind]
      exact fields.decodeRecordBinaryBytesWith_none_encode v budget rest
    | .tagged vars, v, budget, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith,
        BinaryCodecInternal.chargeNode, List.append_assoc, decodeVarNatWith_none,
        decodeVarNat_encodeVarNat, bind, Except.bind]
      exact vars.decodeTaggedBinaryBytesWith_none_encode v budget rest
    | .dynamic _, v, budget, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith,
        BinaryCodecInternal.decodeDynamicBinaryWith, List.append_assoc, decodeVarNatWith_none,
        decodeVarNat_encodeVarNat, BinaryCodecInternal.checkLimit,
        bind, Except.bind, pure, Except.pure]
      have hdec := decodeWireValBinaryWith_none_encode v.val
        (WireVal.Raw.encodeBinaryBytes v.val).length budget [] (Nat.le_refl _)
      simp only [List.append_nil] at hdec
      simp [hdec, v.property]
    | .named _ body _, v, budget, rest => body.decodeBinaryBytesWith_none_encode v budget rest

  /-- Prefix round-trip soundness for `Entries.decodeRecordBinaryBytesWith none`. -/
  theorem Entries.decodeRecordBinaryBytesWith_none_encode :
      ∀ (es : Entries) (v : es.RecordDenote) (budget : Nat) (rest : List UInt8),
        es.decodeRecordBinaryBytesWith none budget (es.encodeRecordBinaryBytes v ++ rest) =
          .ok (v, budget, rest)
    | .nil, (), _, _ => rfl
    | .cons _ _ f r, (x, xs), budget, rest => by
      simp [Entries.encodeRecordBinaryBytes, Entries.decodeRecordBinaryBytesWith, List.append_assoc,
        f.decodeBinaryBytesWith_none_encode x budget,
        r.decodeRecordBinaryBytesWith_none_encode xs budget,
        bind, Except.bind, pure, Except.pure]

  /-- Prefix round-trip soundness for `Entries.decodeTaggedBinaryBytesWith none`. -/
  theorem Entries.decodeTaggedBinaryBytesWith_none_encode :
      ∀ (es : Entries) (v : es.TaggedDenote) (budget : Nat) (rest : List UInt8),
        let (idx, payload) := es.encodeTaggedBinaryBytes v
        es.decodeTaggedBinaryBytesWith none idx budget (payload ++ rest) = .ok (v, budget, rest)
    | .nil, e, _, _ => nomatch e
    | .cons _ _ p _, .inl x, budget, rest => by
      simp [Entries.encodeTaggedBinaryBytes, Entries.decodeTaggedBinaryBytesWith,
        p.decodeBinaryBytesWith_none_encode x budget rest,
        bind, Except.bind, pure, Except.pure]
    | .cons _ _ _ r, .inr y, budget, rest => by
      have ih := r.decodeTaggedBinaryBytesWith_none_encode y budget rest
      simp only [Entries.encodeTaggedBinaryBytes] at ih ⊢
      cases h : r.encodeTaggedBinaryBytes y with
      | mk k bs =>
        simp only [h] at ih
        simp [Entries.decodeTaggedBinaryBytesWith, ih, bind, Except.bind, pure, Except.pure]
end

/-! ## `ByteArray` top-level wrappers -/

/-- Encode a value denoted by `s` into a canonical `ByteArray`. -/
def Schema.encodeBinary (s : Schema) (v : s.Denote) : ByteArray :=
  ByteArray.mk (s.encodeBinaryBytes v).toArray

/-- Unbounded prefix decoder returning the decoded value and unconsumed trailing bytes. -/
def Schema.decodeBinaryBytes (s : Schema) (bs : List UInt8) :
    Except DecodeError (s.Denote × List UInt8) :=
  (s.decodeBinaryBytesWith none 0 bs).map fun (v, _, rest) ↦ (v, rest)

/-- Prefix round-trip soundness for `Schema.decodeBinaryBytes`. -/
@[simp] theorem Schema.decodeBinaryBytes_encodeBinaryBytes (s : Schema) (v : s.Denote)
    (rest : List UInt8) : s.decodeBinaryBytes (s.encodeBinaryBytes v ++ rest) = .ok (v, rest) := by
  simp [Schema.decodeBinaryBytes, s.decodeBinaryBytesWith_none_encode v 0 rest, Except.map]

/-- Decode a `ByteArray` into `s.Denote` with optional `BinaryLimits`. -/
def Schema.decodeBinaryWith (s : Schema) (lim : Option BinaryLimits) (bs : ByteArray) :
    Except DecodeError s.Denote :=
  let budget := match lim with | none => 0 | some l => l.maxTotalNodes
  match s.decodeBinaryBytesWith lim budget bs.data.toList with
  | .ok (v, _, []) => .ok v
  | .ok (_, _, _ :: _) => .error (.parse "binary" "unexpected trailing bytes")
  | .error err => .error err

/-- Decode a value denoted by `s` from a `ByteArray`, rejecting trailing bytes. -/
abbrev Schema.decodeBinary (s : Schema) (bs : ByteArray) : Except DecodeError s.Denote :=
  s.decodeBinaryWith none bs

/-- Decode a value denoted by `s` from an untrusted `ByteArray`, enforcing `limits`. -/
abbrev Schema.decodeBinaryBounded (s : Schema) (bs : ByteArray) (limits : BinaryLimits := {}) :
    Except DecodeError s.Denote :=
  s.decodeBinaryWith (some limits) bs

/-- Kernel-verified binary round-trip soundness for every `Schema` (no `Schema.WF` required). -/
@[simp] theorem Schema.decodeBinary_encodeBinary (s : Schema) (v : s.Denote) :
    s.decodeBinary (s.encodeBinary v) = .ok v := by
  have h := s.decodeBinaryBytesWith_none_encode v 0 []
  simp only [List.append_nil] at h
  simp only [Schema.encodeBinary, Schema.decodeBinary, Schema.decodeBinaryWith,
    List.toList_toArray, h]

/-- `Schema.encodeBinary` is injective on every `Schema`. -/
theorem Schema.encodeBinary_injective (s : Schema) {v₁ v₂ : s.Denote}
    (h : s.encodeBinary v₁ = s.encodeBinary v₂) : v₁ = v₂ := by
  have h1 := congrArg s.decodeBinary h; simp at h1; exact h1

end PolyFunServer.Schema
