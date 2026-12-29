module

public import PolyFunServer.Schema.Classes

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
  maxCollectionLen : Nat := 65536
  /-- Maximum UTF-8 byte length for strings. -/
  maxStringLen : Nat := 1024 * 1024
  /-- Maximum byte length for raw `ByteArray` scalars and `.dynamic` `JsonVal` frames. -/
  maxBytesLen : Nat := 16 * 1024 * 1024
  /-- Maximum nesting depth for recursive `JsonVal` payloads. -/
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

/-- Unified accumulator loop for LEB128 varint decoding with optional byte-length cap. -/
def decodeVarNatWithAux (maxBytes : Option Nat) (shift acc : Nat) :
    List UInt8 → Except DecodeError (Nat × List UInt8)
  | [] => .error (.parseError "varint" "unexpected end of input")
  | b :: rest =>
    if maxBytes == some 0 then
      .error (.parseError "varint" "varint exceeds maximum byte length")
    else
      let val := b.toNat
      if val < 128 then
        if shift > 0 && val == 0 then
          .error (.parseError "varint" "non-canonical trailing zero byte")
        else
          .ok (acc + (val <<< shift), rest)
      else
        decodeVarNatWithAux (maxBytes.map (· - 1)) (shift + 7) (acc + ((val - 128) <<< shift)) rest

/-- Decode a canonical unsigned LEB128 varint from the front of `bs`. -/
def decodeVarNat (bs : List UInt8) : Except DecodeError (Nat × List UInt8) :=
  decodeVarNatWithAux none 0 0 bs

/-- Decode a bounded canonical unsigned LEB128 varint from the front of `bs`. -/
def decodeVarNatBounded (maxBytes : Nat) (bs : List UInt8) :
    Except DecodeError (Nat × List UInt8) :=
  decodeVarNatWithAux (some maxBytes) 0 0 bs

/-- Decode a varint applying the optional `maxVarintBytes` cap from `lim`. -/
def decodeVarNatOpt (lim : Option BinaryLimits) (bs : List UInt8) :
    Except DecodeError (Nat × List UInt8) :=
  decodeVarNatWithAux (lim.map (·.maxVarintBytes)) 0 0 bs

@[simp] theorem decodeVarNatOpt_none : decodeVarNatOpt none = decodeVarNat := rfl

/-- Charge one node against `budget` when decoding under `some limits`. -/
def chargeNode (lim : Option BinaryLimits) (budget : Nat) :
    Except DecodeError Nat :=
  match lim with
  | none => .ok budget
  | some _ =>
    if budget == 0 then .error (.parseError "binary" "decoded node budget exceeded")
    else .ok (budget - 1)

/-- Enforce a numeric limit from `lim` when bounded decoding is active. -/
def checkLimit (lim : Option BinaryLimits) (cap : BinaryLimits → Nat)
    (n : Nat) (tag msg : String) : Except DecodeError Unit :=
  match lim with
  | none => .ok ()
  | some l => if n > cap l then .error (.parseError tag msg) else .ok ()

private theorem shiftLeft_add_step (n shift : Nat) :
    (n % 128) <<< shift + (n / 128) <<< (shift + 7) = n <<< shift := by
  simp only [Nat.shiftLeft_eq, Nat.pow_add, show (2 : Nat) ^ 7 = 128 by decide]
  rw [← show (n % 128 + n / 128 * 128) * 2 ^ shift =
      n % 128 * 2 ^ shift + n / 128 * (2 ^ shift * 128) by
    rw [Nat.add_mul, Nat.mul_comm (2 ^ shift) 128, Nat.mul_assoc]]
  rw [show n % 128 + n / 128 * 128 = n by omega]

private theorem decodeVarNatWithAux_none_encodeVarNat :
    ∀ (n shift acc : Nat) (rest : List UInt8), (shift = 0 ∨ 0 < n) →
      decodeVarNatWithAux none shift acc (encodeVarNat n ++ rest) =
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
      rw [dite_eq_left hlt, List.singleton_append, decodeVarNatWithAux]
      simp [htn, hlt, hnc]
    · have hdiv_lt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      have htn : (n % 128 + 128).toUInt8.toNat = n % 128 + 128 := by
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n % 128 + 128 < 256)]
      simp only [dite_eq_right hlt, List.cons_append, decodeVarNatWithAux, Option.map_none,
        show (none == some 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, htn,
        show ¬(n % 128 + 128 < 128) by omega, Nat.add_sub_cancel]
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

/-- Decode a length-prefixed byte slice with optional `BinaryLimits`. -/
def decodeRawBytes (lim : Option BinaryLimits) (cap : BinaryLimits → Nat)
    (tag msg : String) (bs : List UInt8) : Except DecodeError (ByteArray × List UInt8) := do
  let (len, rest) ← decodeVarNatOpt lim bs
  checkLimit lim cap len tag msg
  if rest.length < len then
    .error (.parseError tag "unexpected end of byte array")
  else
    pure (ByteArray.mk (rest.take len).toArray, rest.drop len)

/-- Decode a `Scalar` value with optional `BinaryLimits`. -/
def Scalar.decodeBinaryBytesWith (lim : Option BinaryLimits) :
    (s : Scalar) → List UInt8 → Except DecodeError (s.Denote × List UInt8)
  | .unit, bs => .ok ((), bs)
  | .bool, 0 :: rest => .ok (false, rest)
  | .bool, 1 :: rest => .ok (true, rest)
  | .bool, _ => .error (.parseError "bool" "expected byte 0 or 1")
  | .nat, bs => decodeVarNatOpt lim bs
  | .int, bs => do
    let (z, rest) ← decodeVarNatOpt lim bs
    pure (decodeZigZag z, rest)
  | .string, bs => do
    let (raw, rest) ← decodeRawBytes lim (·.maxStringLen) "string" "string length exceeds limit" bs
    match String.fromUTF8? raw with
    | some str => pure (str, rest)
    | none => .error (.parseError "string" "invalid UTF-8 sequence")
  | .bytes, bs =>
    decodeRawBytes lim (·.maxBytesLen) "bytes" "byte array length exceeds limit" bs

/-- Unbounded scalar binary decoder. -/
abbrev Scalar.decodeBinaryBytes := Scalar.decodeBinaryBytesWith none

private theorem decodeRawBytes_none_encode (cap : BinaryLimits → Nat) (tag msg : String)
    (bs : ByteArray) (rest : List UInt8) :
    decodeRawBytes none cap tag msg (encodeVarNat bs.size ++ bs.data.toList ++ rest) =
      .ok (bs, rest) := by
  have hlen : bs.size = bs.data.toList.length := rfl
  rw [decodeRawBytes, List.append_assoc, decodeVarNatOpt_none, decodeVarNat_encodeVarNat]
  simp only [checkLimit, bind, Except.bind, pure, Except.pure, hlen]
  rw [ite_eq_right (by rw [List.length_append]; omega)]
  simp only [List.take_left, List.drop_left]

/-- Decoding an encoded scalar value recovers the exact value and unconsumed suffix. -/
theorem Scalar.decodeBinaryBytes_encodeBinaryBytes :
    ∀ (s : Scalar) (v : s.Denote) (rest : List UInt8),
      s.decodeBinaryBytes (s.encodeBinaryBytes v ++ rest) = .ok (v, rest)
  | .unit, (), _ | .bool, false, _ | .bool, true, _ => rfl
  | .nat, _, _ => by
    simp [encodeBinaryBytes, decodeBinaryBytes, decodeBinaryBytesWith, decodeVarNatOpt_none]
  | .int, _, _ => by
    simp [encodeBinaryBytes, decodeBinaryBytes, decodeBinaryBytesWith, decodeVarNatOpt_none,
      bind, Except.bind, pure, Except.pure]
  | .string, str, rest => by
    simp only [encodeBinaryBytes, decodeBinaryBytes, decodeBinaryBytesWith,
      decodeRawBytes_none_encode, bind, Except.bind, pure, Except.pure, fromUTF8?_toByteArray]
  | .bytes, bs, rest => decodeRawBytes_none_encode _ _ _ bs rest

/-! ## List and map helpers -/

/-- Validate that `xs` is strictly sorted by `compare` and wrap it as a `JsonMap`. -/
def jsonMapOfSorted? {α : Type} (xs : List (String × α)) : Except DecodeError (JsonMap α) :=
  match JsonMap.ofSorted? xs with
  | some m => .ok m
  | none => .error (.parseError "dict" "map keys are not strictly sorted")

@[simp] theorem jsonMapOfSorted?_toList {α : Type} (m : JsonMap α) :
    jsonMapOfSorted? m.toList = .ok m := by simp [jsonMapOfSorted?]

/-- Tail-recursive list encoder helper. -/
def encodeListBinaryRev {α : Type} (enc : α → List UInt8) :
    List α → List UInt8 → List UInt8
  | [], acc => acc
  | x :: xs, acc => encodeListBinaryRev enc xs ((enc x).reverse ++ acc)

/-- Encode a list of elements consecutively using `enc` (tail-recursive). -/
def encodeListBinary {α : Type} (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  (encodeListBinaryRev enc xs []).reverse

private theorem encodeListBinaryRev_eq {α : Type} (enc : α → List UInt8)
    (xs : List α) (acc : List UInt8) :
    (encodeListBinaryRev enc xs acc).reverse = acc.reverse ++ xs.flatMap enc := by
  induction xs generalizing acc with
  | nil => simp [encodeListBinaryRev]
  | cons _ _ ih => simp [encodeListBinaryRev, ih, List.reverse_append, List.append_assoc]

private theorem encodeListBinary_cons {α : Type} (enc : α → List UInt8) (x : α) (xs : List α) :
    encodeListBinary enc (x :: xs) = enc x ++ encodeListBinary enc xs := by
  simp [encodeListBinary, encodeListBinaryRev_eq]

/-- Tail-recursive decoder threading a cumulative node budget. -/
def decodeListBudgetAux {α : Type}
    (dec : Nat → List UInt8 → Except DecodeError (α × Nat × List UInt8)) :
    Nat → Nat → List UInt8 → List α → Except DecodeError (List α × Nat × List UInt8)
  | 0, budget, bs, acc => .ok (acc.reverse, budget, bs)
  | n + 1, budget, bs, acc => do
    let (x, budget1, rest1) ← dec budget bs
    decodeListBudgetAux dec n budget1 rest1 (x :: acc)

private theorem decodeListBudgetAux_encode {α : Type}
    (enc : α → List UInt8)
    (dec : Nat → List UInt8 → Except DecodeError (α × Nat × List UInt8))
    {xs : List α} (hdec : ∀ x ∈ xs, ∀ budget rest,
      dec budget (enc x ++ rest) = .ok (x, budget, rest)) :
    ∀ (ys : List α) (budget : Nat) (acc : List α) (rest : List UInt8),
      (∀ y ∈ ys, y ∈ xs) →
      decodeListBudgetAux dec ys.length budget (encodeListBinary enc ys ++ rest) acc =
        .ok (acc.reverse ++ ys, budget, rest)
  | [], _, _, _, _ => by simp [decodeListBudgetAux, encodeListBinary, encodeListBinaryRev]
  | y :: ys, budget, acc, rest, hsub => by
    rw [List.length_cons, encodeListBinary_cons, List.append_assoc]
    simp only [decodeListBudgetAux, hdec y (hsub y List.mem_cons_self), bind, Except.bind]
    rw [decodeListBudgetAux_encode enc dec hdec ys budget (y :: acc) rest
      (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz))]
    simp [List.reverse_cons, List.append_assoc]

private theorem decodeListBudget_encode {α : Type}
    (enc : α → List UInt8)
    (dec : Nat → List UInt8 → Except DecodeError (α × Nat × List UInt8))
    (xs : List α) (budget : Nat) (rest : List UInt8)
    (hdec : ∀ x ∈ xs, ∀ b suf, dec b (enc x ++ suf) = .ok (x, b, suf)) :
    decodeListBudgetAux dec xs.length budget (encodeListBinary enc xs ++ rest) [] =
      .ok (xs, budget, rest) := by
  simpa using decodeListBudgetAux_encode enc dec hdec xs budget [] rest (fun _ h ↦ h)

/-- Decode a `(String, α)` entry threading optional `BinaryLimits` and node budget. -/
def decodeEntryWith {α : Type} (lim : Option BinaryLimits)
    (valDec : Nat → List UInt8 → Except DecodeError (α × Nat × List UInt8))
    (budget : Nat) (bs : List UInt8) :
    Except DecodeError ((String × α) × Nat × List UInt8) := do
  let (k, r1) ← Scalar.decodeBinaryBytesWith lim .string bs
  let (v, b2, r2) ← valDec budget r1
  pure ((k, v), b2, r2)

/-! ## Binary codec for `JsonValRaw` (unified bounded/unbounded with node budget) -/

/-- Encode a `JsonValRaw` into canonical binary bytes
(`0=null, 1=bool, 2=int, 3=str, 4=arr, 5=obj`). -/
def encodeJsonValBinaryBytes : JsonValRaw → List UInt8
  | .null => [0]
  | .bool false => [1, 0]
  | .bool true => [1, 1]
  | .int n => 2 :: encodeVarNat (encodeZigZag n)
  | .str s => 3 :: Scalar.encodeBinaryBytes .string s
  | .arr items => 4 :: (encodeVarNat items.length ++ encodeList items)
  | .obj fields => 5 :: (encodeVarNat fields.length ++ encodeEntries fields)
where
  /-- Encode a list of `JsonValRaw`s consecutively. -/
  encodeList : List JsonValRaw → List UInt8
    | [] => []
    | x :: xs => encodeJsonValBinaryBytes x ++ encodeList xs
  /-- Encode a list of `(String, JsonValRaw)` entries consecutively. -/
  encodeEntries : List (String × JsonValRaw) → List UInt8
    | [] => []
    | (k, v) :: rest =>
      Scalar.encodeBinaryBytes .string k ++ encodeJsonValBinaryBytes v ++ encodeEntries rest

/-- Decode a `JsonValRaw` enforcing optional `BinaryLimits`, nesting depth, and node budget. -/
def decodeJsonValBinaryWith (lim : Option BinaryLimits) :
    Nat → Nat → List UInt8 → Except DecodeError (JsonValRaw × Nat × List UInt8)
  | 0, _, _ => .error (.parseError "json" "JsonVal exceeds maximum nesting depth")
  | _ + 1, budget, 0 :: rest => do
    let b' ← chargeNode lim budget; pure (.null, b', rest)
  | _ + 1, budget, 1 :: 0 :: rest => do
    let b' ← chargeNode lim budget; pure (.bool false, b', rest)
  | _ + 1, budget, 1 :: 1 :: rest => do
    let b' ← chargeNode lim budget; pure (.bool true, b', rest)
  | _ + 1, _, 1 :: _ => .error (.parseError "bool" "expected byte 0 or 1")
  | _ + 1, budget, 2 :: rest => do
    let b' ← chargeNode lim budget
    let (z, rest') ← decodeVarNatOpt lim rest
    pure (.int (decodeZigZag z), b', rest')
  | _ + 1, budget, 3 :: rest => do
    let b' ← chargeNode lim budget
    let (s, rest') ← Scalar.decodeBinaryBytesWith lim .string rest
    pure (.str s, b', rest')
  | fuel + 1, budget, 4 :: rest => do
    let b' ← chargeNode lim budget
    let (len, rest1) ← decodeVarNatOpt lim rest
    checkLimit lim (·.maxCollectionLen) len "array" "JsonVal array length exceeds limit"
    let (items, b2, rest2) ← decodeListBudgetAux (decodeJsonValBinaryWith lim fuel) len b' rest1 []
    pure (.arr items, b2, rest2)
  | fuel + 1, budget, 5 :: rest => do
    let b' ← chargeNode lim budget
    let (len, rest1) ← decodeVarNatOpt lim rest
    checkLimit lim (·.maxCollectionLen) len "dict" "JsonVal object length exceeds limit"
    let (es, b2, rest2) ← decodeListBudgetAux
      (decodeEntryWith lim (decodeJsonValBinaryWith lim fuel)) len b' rest1 []
    pure (.obj es, b2, rest2)
  | _ + 1, _, _ => .error (.parseError "json" "invalid JsonVal tag byte")

private theorem encodeJsonValList_eq (xs : List JsonValRaw) :
    encodeJsonValBinaryBytes.encodeList xs = encodeListBinary encodeJsonValBinaryBytes xs := by
  rw [show encodeListBinary encodeJsonValBinaryBytes xs =
      xs.flatMap encodeJsonValBinaryBytes by
    simpa [encodeListBinary] using encodeListBinaryRev_eq encodeJsonValBinaryBytes xs []]
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [encodeJsonValBinaryBytes.encodeList, ih]

private theorem encodeJsonValEntries_eq (xs : List (String × JsonValRaw)) :
    encodeJsonValBinaryBytes.encodeEntries xs =
      encodeListBinary
        (fun p ↦ Scalar.encodeBinaryBytes .string p.1 ++ encodeJsonValBinaryBytes p.2) xs := by
  rw [show encodeListBinary
      (fun p ↦ Scalar.encodeBinaryBytes .string p.1 ++ encodeJsonValBinaryBytes p.2) xs =
      xs.flatMap (fun p ↦
        Scalar.encodeBinaryBytes .string p.1 ++ encodeJsonValBinaryBytes p.2) by
    simpa [encodeListBinary] using encodeListBinaryRev_eq _ xs []]
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [encodeJsonValBinaryBytes.encodeEntries, ih, List.append_assoc]

private theorem len_le_encodeList_of_mem {α : Type} (f : α → List UInt8)
    {xs : List α} {x : α} (hm : x ∈ xs) : (f x).length ≤ (encodeListBinary f xs).length := by
  rw [show encodeListBinary f xs = xs.flatMap f by
    simpa [encodeListBinary] using encodeListBinaryRev_eq f xs []]
  induction xs with
  | nil => cases hm
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append]
    exact (List.mem_cons.mp hm).elim (fun h ↦ h ▸ Nat.le_add_right _ _)
      (fun h ↦ Nat.le_trans (ih h) (Nat.le_add_left _ _))

private theorem decodeJsonValBinaryObj_encode (fields : List (String × JsonValRaw))
    (fuel budget : Nat) (rest : List UInt8)
    (ih : ∀ p ∈ fields, ∀ b suf,
      decodeJsonValBinaryWith none fuel b (encodeJsonValBinaryBytes p.2 ++ suf) =
        .ok (p.2, b, suf)) :
    decodeJsonValBinaryWith none (fuel + 1) budget
        (encodeJsonValBinaryBytes (.obj fields) ++ rest) = .ok (.obj fields, budget, rest) := by
  have hent : ∀ p ∈ fields, ∀ b suf,
      decodeEntryWith none (decodeJsonValBinaryWith none fuel) b
        ((Scalar.encodeBinaryBytes .string p.1 ++ encodeJsonValBinaryBytes p.2) ++ suf) =
        .ok (p, b, suf) := fun p hp b suf ↦ by
    simp [decodeEntryWith, List.append_assoc,
      Scalar.decodeBinaryBytes_encodeBinaryBytes .string p.1, ih p hp b suf,
      bind, Except.bind, pure, Except.pure]
  simp only [encodeJsonValBinaryBytes, encodeJsonValEntries_eq, List.cons_append,
    List.append_assoc, decodeJsonValBinaryWith, chargeNode, decodeVarNatOpt_none,
    decodeVarNat_encodeVarNat, checkLimit, bind, Except.bind, pure, Except.pure]
  rw [decodeListBudget_encode _ _ fields budget rest hent]

private theorem decodeJsonValBinaryWith_none_encode :
    ∀ (v : JsonValRaw) (fuel budget : Nat) (rest : List UInt8),
      (encodeJsonValBinaryBytes v).length ≤ fuel →
      decodeJsonValBinaryWith none fuel budget (encodeJsonValBinaryBytes v ++ rest) =
        .ok (v, budget, rest)
  | v, 0, _, _, h => by
    cases v with
    | bool b => cases b <;> simp [encodeJsonValBinaryBytes] at h
    | _ => simp [encodeJsonValBinaryBytes] at h
  | .null, _ + 1, _, _, _ | .bool false, _ + 1, _, _, _ | .bool true, _ + 1, _, _, _ => rfl
  | .int _, _ + 1, _, _, _ => by
    simp [encodeJsonValBinaryBytes, decodeJsonValBinaryWith, chargeNode,
      bind, Except.bind, pure, Except.pure]
  | .str _, _ + 1, _, _, _ => by
    simp [encodeJsonValBinaryBytes, decodeJsonValBinaryWith, chargeNode,
      Scalar.decodeBinaryBytes_encodeBinaryBytes .string, bind, Except.bind, pure, Except.pure]
  | .arr items, fuel + 1, budget, rest, h => by
    have hitem : ∀ x ∈ items, ∀ b suf,
        decodeJsonValBinaryWith none fuel b (encodeJsonValBinaryBytes x ++ suf) =
          .ok (x, b, suf) := fun x hx b suf ↦
      decodeJsonValBinaryWith_none_encode x fuel b suf (by
        have := len_le_encodeList_of_mem encodeJsonValBinaryBytes hx
        rw [← encodeJsonValList_eq] at this
        simp only [encodeJsonValBinaryBytes, List.length_cons, List.length_append] at h; omega)
    simp only [encodeJsonValBinaryBytes, encodeJsonValList_eq, List.cons_append, List.append_assoc,
      decodeJsonValBinaryWith, chargeNode, decodeVarNatOpt_none, decodeVarNat_encodeVarNat,
      checkLimit, bind, Except.bind, pure, Except.pure]
    rw [decodeListBudget_encode _ _ items budget rest hitem]
  | .obj fields, fuel + 1, budget, rest, h =>
    decodeJsonValBinaryObj_encode fields fuel budget rest fun p hp b suf ↦
      decodeJsonValBinaryWith_none_encode p.2 fuel b suf (by
        have h1 := len_le_encodeList_of_mem
          (fun q : String × JsonValRaw ↦
            Scalar.encodeBinaryBytes .string q.1 ++ encodeJsonValBinaryBytes q.2) hp
        rw [← encodeJsonValEntries_eq] at h1
        simp only [List.length_append] at h1
        simp only [encodeJsonValBinaryBytes, List.length_cons, List.length_append] at h; omega)
termination_by v _ _ _ _ => sizeOf v
decreasing_by
  · have := List.sizeOf_lt_of_mem hx; simp_wf; omega
  · have h1 := List.sizeOf_lt_of_mem hp
    cases p; simp_wf; simp only [Prod.mk.sizeOf_spec] at h1; omega

/-! ## Binary schema and entry codecs (unified bounded/unbounded) -/

mutual
  /-- Encode a value denoted by `s` to canonical bytes. -/
  def Schema.encodeBinaryBytes : (s : Schema) → s.Denote → List UInt8
    | .scalar s, v => s.encodeBinaryBytes v
    | .option _, none => [0]
    | .option inner, some v => 1 :: inner.encodeBinaryBytes v
    | .array elem, arr =>
      encodeVarNat arr.size ++ encodeListBinary elem.encodeBinaryBytes arr.toList
    | .dict val, mp =>
      encodeVarNat mp.toList.length ++
        encodeListBinary (fun p ↦ Scalar.encodeBinaryBytes .string p.1 ++ val.encodeBinaryBytes p.2)
          mp.toList
    | .record fields, v => fields.encodeRecordBinaryBytes v
    | .tagged vars, v =>
      let (idx, payload) := vars.taggedPayloadBinary v
      encodeVarNat idx ++ payload
    | .dynamic _, v =>
      let payload := encodeJsonValBinaryBytes v.val
      encodeVarNat payload.length ++ payload
    | .named _ _ body _, v => body.encodeBinaryBytes v

  /-- Encode a record payload sequentially without field-name overhead. -/
  def Entries.encodeRecordBinaryBytes : (es : Entries) → es.RecordDenote → List UInt8
    | .nil, () => []
    | .cons _ _ f r, (x, xs) => f.encodeBinaryBytes x ++ r.encodeRecordBinaryBytes xs

  /-- Compute the zero-based variant index and encoded payload for a tagged union value. -/
  def Entries.taggedPayloadBinary : (es : Entries) → es.TaggedDenote → Nat × List UInt8
    | .nil, e => nomatch e
    | .cons _ _ p _, .inl x => (0, p.encodeBinaryBytes x)
    | .cons _ _ _ r, .inr y =>
      let (k, bs) := r.taggedPayloadBinary y
      (k + 1, bs)
end

/-- Decode a length-framed `.dynamic` `JsonVal` with optional `BinaryLimits` and node budget. -/
def decodeDynamicBinaryWith (lim : Option BinaryLimits) (budget : Nat)
    (bs : List UInt8) : Except DecodeError (JsonVal × Nat × List UInt8) := do
  let (len, rest1) ← decodeVarNatOpt lim bs
  checkLimit lim (·.maxBytesLen) len "json" "JsonVal payload exceeds limit"
  if rest1.length < len then
    .error (.parseError "json" "unexpected end of JsonVal payload")
  else
    let depth := match lim with | none => len | some l => l.maxDepth
    let (raw, b2, trailing) ← decodeJsonValBinaryWith lim depth budget (rest1.take len)
    if trailing.isEmpty then
      if h : raw.isCanonical = true then pure (⟨raw, h⟩, b2, rest1.drop len)
      else .error (.parseError "json" "decoded JsonVal is not canonical")
    else .error (.parseError "json" "unexpected trailing bytes in JsonVal payload")

mutual
  /-- Unified binary decoder with optional `BinaryLimits` and cumulative node budget. -/
  def Schema.decodeBinaryBytesWith (lim : Option BinaryLimits) :
      (s : Schema) → Nat → List UInt8 → Except DecodeError (s.Denote × Nat × List UInt8)
    | .scalar s, budget, bs => do
      let b' ← chargeNode lim budget
      let (v, rest) ← s.decodeBinaryBytesWith lim bs
      pure (v, b', rest)
    | .option _, budget, 0 :: rest => do
      let b' ← chargeNode lim budget; pure (none, b', rest)
    | .option inner, budget, 1 :: rest => do
      let b' ← chargeNode lim budget
      let (v, b2, rest') ← inner.decodeBinaryBytesWith lim b' rest
      pure (some v, b2, rest')
    | .option _, _, _ => .error (.parseError "option" "expected tag byte 0 or 1")
    | .array elem, budget, bs => do
      let b' ← chargeNode lim budget
      let (len, rest1) ← decodeVarNatOpt lim bs
      checkLimit lim (·.maxCollectionLen) len "array" "array length exceeds limit"
      let (xs, b2, rest2) ← decodeListBudgetAux (elem.decodeBinaryBytesWith lim) len b' rest1 []
      pure (xs.toArray, b2, rest2)
    | .dict val, budget, bs => do
      let b' ← chargeNode lim budget
      let (len, rest1) ← decodeVarNatOpt lim bs
      checkLimit lim (·.maxCollectionLen) len "dict" "dict length exceeds limit"
      let (es, b2, rest2) ← decodeListBudgetAux
        (decodeEntryWith lim (val.decodeBinaryBytesWith lim)) len b' rest1 []
      let mp ← jsonMapOfSorted? es
      pure (mp, b2, rest2)
    | .record fields, budget, bs => do
      let b' ← chargeNode lim budget
      fields.decodeRecordBinaryBytesWith lim b' bs
    | .tagged vars, budget, bs => do
      let b' ← chargeNode lim budget
      let (idx, rest) ← decodeVarNatOpt lim bs
      vars.decodeTaggedAtBinaryWith lim idx b' rest
    | .dynamic _, budget, bs => decodeDynamicBinaryWith lim budget bs
    | .named _ _ body _, budget, bs => body.decodeBinaryBytesWith lim budget bs

  /-- Decode a record payload sequentially with optional `BinaryLimits` and node budget. -/
  def Entries.decodeRecordBinaryBytesWith (lim : Option BinaryLimits) :
      (es : Entries) → Nat → List UInt8 → Except DecodeError (es.RecordDenote × Nat × List UInt8)
    | .nil, budget, bs => .ok ((), budget, bs)
    | .cons _ _ f r, budget, bs => do
      let (x, b1, rest1) ← f.decodeBinaryBytesWith lim budget bs
      let (xs, b2, rest2) ← r.decodeRecordBinaryBytesWith lim b1 rest1
      pure ((x, xs), b2, rest2)

  /-- Decode a tagged union variant at index `idx` with optional `BinaryLimits` and node budget. -/
  def Entries.decodeTaggedAtBinaryWith (lim : Option BinaryLimits) :
      (es : Entries) → Nat → Nat → List UInt8 →
        Except DecodeError (es.TaggedDenote × Nat × List UInt8)
    | .nil, _, _, _ => .error (.parseError "tagged" "variant tag out of range")
    | .cons _ _ p _, 0, budget, bs => do
      let (x, b', rest) ← p.decodeBinaryBytesWith lim budget bs
      pure (.inl x, b', rest)
    | .cons _ _ _ r, k + 1, budget, bs => do
      let (y, b', rest) ← r.decodeTaggedAtBinaryWith lim k budget bs
      pure (.inr y, b', rest)
end

mutual
  /-- Prefix round-trip soundness for unbounded `Schema.decodeBinaryBytesWith none`. -/
  theorem Schema.decodeBinaryBytesWith_none_encode :
      ∀ (s : Schema) (v : s.Denote) (budget : Nat) (rest : List UInt8),
        s.decodeBinaryBytesWith none budget (s.encodeBinaryBytes v ++ rest) = .ok (v, budget, rest)
    | .scalar s, v, _, rest => by
      simp [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith, chargeNode,
        s.decodeBinaryBytes_encodeBinaryBytes v rest, bind, Except.bind, pure, Except.pure]
    | .option _, none, _, _ => rfl
    | .option inner, some v, budget, rest => by
      simp [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith, chargeNode,
        inner.decodeBinaryBytesWith_none_encode v budget rest,
        bind, Except.bind, pure, Except.pure]
    | .array elem, arr, budget, rest => by
      have hlen : arr.size = arr.toList.length := by simp
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith, chargeNode,
        List.append_assoc, decodeVarNatOpt_none, decodeVarNat_encodeVarNat, checkLimit,
        bind, Except.bind, pure, Except.pure, hlen]
      rw [decodeListBudget_encode _ _ arr.toList budget rest
        fun x _ b suf ↦ elem.decodeBinaryBytesWith_none_encode x b suf]
    | .dict val, mp, budget, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith, chargeNode,
        List.append_assoc, decodeVarNatOpt_none, decodeVarNat_encodeVarNat, checkLimit,
        bind, Except.bind, pure, Except.pure]
      rw [decodeListBudget_encode _ _ mp.toList budget rest fun p _ b suf ↦ by
        simp [decodeEntryWith, List.append_assoc,
          Scalar.decodeBinaryBytes_encodeBinaryBytes .string p.1,
          val.decodeBinaryBytesWith_none_encode p.2 b suf,
          bind, Except.bind, pure, Except.pure]]
      simp
    | .record fields, v, budget, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith, chargeNode,
        bind, Except.bind]
      exact fields.decodeRecordBinaryBytesWith_none_encode v budget rest
    | .tagged vars, v, budget, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith, chargeNode,
        List.append_assoc, decodeVarNatOpt_none, decodeVarNat_encodeVarNat, bind, Except.bind]
      exact vars.decodeTaggedAtBinaryWith_none_encode v budget rest
    | .dynamic _, v, budget, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytesWith, decodeDynamicBinaryWith,
        List.append_assoc, decodeVarNatOpt_none, decodeVarNat_encodeVarNat, checkLimit,
        bind, Except.bind, pure, Except.pure]
      have hdec := decodeJsonValBinaryWith_none_encode v.val
        (encodeJsonValBinaryBytes v.val).length budget [] (Nat.le_refl _)
      simp only [List.append_nil] at hdec
      simp [hdec, v.property]
    | .named _ _ body _, v, budget, rest => body.decodeBinaryBytesWith_none_encode v budget rest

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

  /-- Prefix round-trip soundness for `Entries.decodeTaggedAtBinaryWith none`. -/
  theorem Entries.decodeTaggedAtBinaryWith_none_encode :
      ∀ (es : Entries) (v : es.TaggedDenote) (budget : Nat) (rest : List UInt8),
        let (idx, payload) := es.taggedPayloadBinary v
        es.decodeTaggedAtBinaryWith none idx budget (payload ++ rest) = .ok (v, budget, rest)
    | .nil, e, _, _ => nomatch e
    | .cons _ _ p _, .inl x, budget, rest => by
      simp [Entries.taggedPayloadBinary, Entries.decodeTaggedAtBinaryWith,
        p.decodeBinaryBytesWith_none_encode x budget rest,
        bind, Except.bind, pure, Except.pure]
    | .cons _ _ _ r, .inr y, budget, rest => by
      have ih := r.decodeTaggedAtBinaryWith_none_encode y budget rest
      simp only [Entries.taggedPayloadBinary] at ih ⊢
      cases h : r.taggedPayloadBinary y with
      | mk k bs =>
        simp only [h] at ih
        simp [Entries.decodeTaggedAtBinaryWith, ih, bind, Except.bind, pure, Except.pure]
end

/-! ## `ByteArray` top-level wrappers and `HasSchema` integration -/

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
  | .ok (_, _, _ :: _) => .error (.parseError "binary" "unexpected trailing bytes")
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

/-- Encode any `[HasSchema α]` value into canonical binary bytes. -/
def HasSchema.encodeBinary {α : Type} [inst : HasSchema α] (a : α) : ByteArray :=
  inst.schema.encodeBinary (inst.toWire a)

/-- Decode any `[HasSchema α]` value from canonical binary bytes, rejecting trailing bytes. -/
def HasSchema.decodeBinary {α : Type} [inst : HasSchema α] (bs : ByteArray) :
    Except DecodeError α :=
  (inst.schema.decodeBinary bs).bind inst.ofWire

/-- Decode any `[HasSchema α]` value from untrusted binary bytes, enforcing `limits`. -/
def HasSchema.decodeBinaryBounded {α : Type} [inst : HasSchema α] (bs : ByteArray)
    (limits : BinaryLimits := {}) : Except DecodeError α :=
  (inst.schema.decodeBinaryBounded bs limits).bind inst.ofWire

/-- Kernel-verified binary round-trip soundness for any `[LawfulHasSchema α]`. -/
@[simp] theorem LawfulHasSchema.decodeBinary_encodeBinary {α : Type} [HasSchema α]
    [hl : LawfulHasSchema α] (a : α) :
    HasSchema.decodeBinary (HasSchema.encodeBinary a) = .ok a := by
  simp [HasSchema.decodeBinary, HasSchema.encodeBinary, Except.bind, hl.ofWire_toWire]

end PolyFunServer.Schema
