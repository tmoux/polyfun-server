module

public import PolyFunServer.Schema.Classes

/-!
# Canonical kernel-verified binary codec for `Schema`

Provides a compact, deterministic binary wire format over `Schema` / `Entries` / `Scalar`
with **100% kernel-verified** round-trip soundness (`decodeBinary_encodeBinary`) requiring no
external axioms and no `Schema.WF` hypothesis:

* Unsigned LEB128 varints (`encodeVarNat` / `decodeVarNat`) rejecting non-canonical trailing zero
  bytes.
* ZigZag encoding for signed integers (`encodeZigZag` / `decodeZigZag`).
* Length-prefixed Unicode scalar lists for `String` (preserving `String.ofList_toList` round-trips
  directly inside Lean's kernel).
* Length-prefixed raw byte arrays for `ByteArray` and arrays.
* Tag-free sequential record fields and varint-discriminated tagged union variants.

Also lifts the binary codec to any `[HasSchema α]` (`HasSchema.encodeBinary` /
`HasSchema.decodeBinary`) with `LawfulHasSchema.decodeBinary_encodeBinary`.
-/

@[expose] public section

namespace PolyFunServer.Schema

/-! ## Canonical unsigned LEB128 varints and ZigZag integers -/

/-- Encode a `Nat` as canonical unsigned LEB128 bytes. -/
def encodeVarNat (n : Nat) : List UInt8 :=
  if h : n < 128 then
    [n.toUInt8]
  else
    have : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
    ((n % 128) ||| 128).toUInt8 :: encodeVarNat (n / 128)
termination_by n

/-- Internal accumulator loop for `decodeVarNat`, rejecting non-canonical trailing zero bytes
when `shift > 0`. -/
def decodeVarNatAux (shift acc : Nat) : List UInt8 → Except DecodeError (Nat × List UInt8)
  | [] => .error (.parseError "varint" "unexpected end of input")
  | b :: rest =>
    let val := b.toNat
    if val < 128 then
      if shift > 0 && val == 0 then
        .error (.parseError "varint" "non-canonical trailing zero byte")
      else
        .ok (acc + (val <<< shift), rest)
    else
      decodeVarNatAux (shift + 7) (acc + ((val &&& 127) <<< shift)) rest

/-- Limits applied by `decodeBinaryBounded` when decoding untrusted wire inputs. -/
structure BinaryLimits where
  /-- Maximum byte length of any single LEB128 varint (10 bytes covers all `UInt64` values). -/
  maxVarintBytes : Nat := 10
  /-- Maximum element count for arrays, lists, `.dict` maps, and `.dynamic` `JsonVal`
  arrays/objects (prevents zero-byte element DoS). -/
  maxCollectionLen : Nat := 65536
  /-- Maximum character count for strings. -/
  maxStringLen : Nat := 1024 * 1024
  /-- Maximum byte length for raw `ByteArray` scalars and `.dynamic` `JsonVal` frames. -/
  maxBytesLen : Nat := 16 * 1024 * 1024
  /-- Maximum nesting depth for recursive `JsonVal` payloads. -/
  maxDepth : Nat := 64
  deriving DecidableEq, Repr

/-- Decode a canonical unsigned LEB128 varint enforcing a byte-length cap (preventing quadratic
bignum allocation on hostile streams of `0xff` bytes). -/
def decodeVarNatBoundedAux (maxBytes shift acc : Nat) :
    List UInt8 → Except DecodeError (Nat × List UInt8)
  | [] => .error (.parseError "varint" "unexpected end of input")
  | b :: rest =>
    if maxBytes == 0 then
      .error (.parseError "varint" "varint exceeds maximum byte length")
    else
      let val := b.toNat
      if val < 128 then
        if shift > 0 && val == 0 then
          .error (.parseError "varint" "non-canonical trailing zero byte")
        else
          .ok (acc + (val <<< shift), rest)
      else
        decodeVarNatBoundedAux (maxBytes - 1) (shift + 7) (acc + ((val &&& 127) <<< shift)) rest

/-- Decode a bounded canonical unsigned LEB128 varint from the front of `bs`. -/
def decodeVarNatBounded (maxBytes : Nat) (bs : List UInt8) :
    Except DecodeError (Nat × List UInt8) :=
  decodeVarNatBoundedAux maxBytes 0 0 bs

/-- Decode a canonical unsigned LEB128 varint from the front of `bs`. -/
def decodeVarNat (bs : List UInt8) : Except DecodeError (Nat × List UInt8) :=
  decodeVarNatAux 0 0 bs

private theorem toNat_or_128_lt (k : Nat) (hk : k < 128) :
    ((k ||| 128).toUInt8).toNat = k ||| 128 := by
  have h1 : ∀ m : Fin 128, ((m.val ||| 128).toUInt8).toNat = m.val ||| 128 := by decide
  exact h1 ⟨k, hk⟩

private theorem and_127_or_128 (k : Nat) (hk : k < 128) :
    (k ||| 128) &&& 127 = k := by
  have h1 : ∀ m : Fin 128, (m.val ||| 128) &&& 127 = m.val := by decide
  exact h1 ⟨k, hk⟩

private theorem or_128_ge_128 (k : Nat) (hk : k < 128) : 128 ≤ k ||| 128 := by
  have h1 : ∀ m : Fin 128, 128 ≤ m.val ||| 128 := by decide
  exact h1 ⟨k, hk⟩

private theorem shiftLeft_add_step (n shift : Nat) :
    (n % 128) <<< shift + (n / 128) <<< (shift + 7) = n <<< shift := by
  simp only [Nat.shiftLeft_eq, Nat.pow_add]
  have h2 : (2 : Nat) ^ 7 = 128 := by decide
  rw [h2]
  have h1 : n % 128 * 2 ^ shift + n / 128 * (2 ^ shift * 128) =
      (n % 128 + n / 128 * 128) * 2 ^ shift := by
    rw [Nat.add_mul, Nat.mul_comm (2 ^ shift) 128, Nat.mul_assoc]
  rw [h1, show n % 128 + n / 128 * 128 = n by omega]

private theorem decodeVarNatAux_encodeVarNat :
    ∀ (n shift acc : Nat) (rest : List UInt8),
      (shift = 0 ∨ 0 < n) →
      decodeVarNatAux shift acc (encodeVarNat n ++ rest) =
        .ok (acc + (n <<< shift), rest) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro shift acc rest hcanon
    rw [encodeVarNat]
    by_cases hlt : n < 128
    · rw [dite_eq_left hlt]
      simp only [List.cons_append, List.nil_append, decodeVarNatAux]
      have htn : n.toUInt8.toNat = n := by
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 256)]
      rw [htn, ite_eq_left hlt]
      have hnc : (decide (shift > 0) && (n == 0)) = false := by
        rcases hcanon with rfl | hpos
        · simp
        · have : n ≠ 0 := by omega
          simp [this]
      simp [hnc]
    · rw [dite_eq_right hlt]
      have hdiv_lt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      have hdiv_pos : 0 < n / 128 := by omega
      have hmod_lt : n % 128 < 128 := Nat.mod_lt _ (by decide)
      simp only [List.cons_append, decodeVarNatAux]
      rw [toNat_or_128_lt (n % 128) hmod_lt]
      rw [ite_eq_right (by have := or_128_ge_128 (n % 128) hmod_lt; omega)]
      rw [and_127_or_128 (n % 128) hmod_lt]
      rw [ih (n / 128) hdiv_lt (shift + 7) (acc + (n % 128) <<< shift) rest (.inr hdiv_pos)]
      rw [Nat.add_assoc, shiftLeft_add_step]

/-- Decoding an encoded varint recovers the exact value and unconsumed suffix. -/
@[simp] theorem decodeVarNat_encodeVarNat (n : Nat) (rest : List UInt8) :
    decodeVarNat (encodeVarNat n ++ rest) = .ok (n, rest) := by
  have := decodeVarNatAux_encodeVarNat n 0 0 rest (.inl rfl)
  simpa [decodeVarNat] using this

/-- ZigZag map embedding signed integers into natural numbers (`0 ↦ 0, -1 ↦ 1, 1 ↦ 2, ...`). -/
def encodeZigZag : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- Inverse ZigZag map decoding natural numbers back into signed integers. -/
def decodeZigZag (n : Nat) : Int :=
  if n % 2 = 0 then .ofNat (n / 2) else .negSucc (n / 2)

@[simp] theorem decodeZigZag_encodeZigZag (i : Int) :
    decodeZigZag (encodeZigZag i) = i := by
  cases i <;> simp [encodeZigZag, decodeZigZag] <;> omega

/-! ## Binary scalar codecs -/

/-- Tail-recursive helper for `encodeCharsBinary`. -/
def encodeCharsBinaryRev : List Char → List UInt8 → List UInt8
  | [], acc => acc
  | c :: cs, acc => encodeCharsBinaryRev cs ((encodeVarNat c.val.toNat).reverse ++ acc)

/-- Encode a list of characters as consecutive varint Unicode scalar values (tail-recursive). -/
def encodeCharsBinary (cs : List Char) : List UInt8 :=
  (encodeCharsBinaryRev cs []).reverse

private theorem encodeCharsBinaryRev_eq (cs : List Char) (acc : List UInt8) :
    (encodeCharsBinaryRev cs acc).reverse =
      acc.reverse ++ cs.flatMap (fun c ↦ encodeVarNat c.val.toNat) := by
  induction cs generalizing acc with
  | nil => simp [encodeCharsBinaryRev]
  | cons c cs ih =>
    simp [encodeCharsBinaryRev, ih, List.reverse_append, List.append_assoc]

private theorem encodeCharsBinary_cons (c : Char) (cs : List Char) :
    encodeCharsBinary (c :: cs) = encodeVarNat c.val.toNat ++ encodeCharsBinary cs := by
  simp [encodeCharsBinary, encodeCharsBinaryRev_eq]

/-- Tail-recursive helper for `decodeCharsBinary`. -/
def decodeCharsBinaryAux (maxVarintBytes : Option Nat) :
    Nat → List UInt8 → List Char → Except DecodeError (List Char × List UInt8)
  | 0, bs, acc => .ok (acc.reverse, bs)
  | n + 1, bs, acc => do
    let (code, rest1) ←
      match maxVarintBytes with
      | none => decodeVarNat bs
      | some cap => decodeVarNatBounded cap bs
    if h : code.isValidChar then
      decodeCharsBinaryAux maxVarintBytes n rest1 (Char.ofNatAux code h :: acc)
    else
      .error (.parseError "char" "invalid Unicode scalar value")

/-- Decode `n` varint Unicode scalar values into a list of characters (tail-recursive). -/
def decodeCharsBinary (n : Nat) (bs : List UInt8) :
    Except DecodeError (List Char × List UInt8) :=
  decodeCharsBinaryAux none n bs []

private theorem char_ofNatAux_val (c : Char) :
    Char.ofNatAux c.val.toNat c.valid = c := by
  cases c
  rfl

private theorem decodeCharsBinaryAux_encodeCharsBinary :
    ∀ (cs : List Char) (acc : List Char) (rest : List UInt8),
      decodeCharsBinaryAux none cs.length (encodeCharsBinary cs ++ rest) acc =
        .ok (acc.reverse ++ cs, rest)
  | [], acc, rest => by simp [decodeCharsBinaryAux, encodeCharsBinary, encodeCharsBinaryRev]
  | c :: cs, acc, rest => by
    rw [List.length_cons, encodeCharsBinary_cons, List.append_assoc]
    simp only [decodeCharsBinaryAux, decodeVarNat_encodeVarNat, c.valid, ↓reduceDIte,
      char_ofNatAux_val, bind, Except.bind]
    rw [decodeCharsBinaryAux_encodeCharsBinary cs (c :: acc) rest]
    simp [List.reverse_cons, List.append_assoc]

private theorem decodeCharsBinary_encodeCharsBinary (cs : List Char) (rest : List UInt8) :
    decodeCharsBinary cs.length (encodeCharsBinary cs ++ rest) = .ok (cs, rest) := by
  simpa [decodeCharsBinary] using decodeCharsBinaryAux_encodeCharsBinary cs [] rest

/-- Encode a `Scalar` value to canonical bytes. -/
def Scalar.encodeBinaryBytes : (s : Scalar) → s.Denote → List UInt8
  | .unit, () => []
  | .bool, false => [0]
  | .bool, true => [1]
  | .nat, n => encodeVarNat n
  | .int, i => encodeVarNat (encodeZigZag i)
  | .string, str =>
    let cs := str.toList
    encodeVarNat cs.length ++ encodeCharsBinary cs
  | .bytes, bs => encodeVarNat bs.size ++ bs.data.toList

/-- Decode a `Scalar` value from the front of `bs`, returning the remaining bytes. -/
def Scalar.decodeBinaryBytes :
    (s : Scalar) → List UInt8 → Except DecodeError (s.Denote × List UInt8)
  | .unit, bs => .ok ((), bs)
  | .bool, 0 :: rest => .ok (false, rest)
  | .bool, 1 :: rest => .ok (true, rest)
  | .bool, _ => .error (.parseError "bool" "expected byte 0 or 1")
  | .nat, bs => decodeVarNat bs
  | .int, bs => do
    let (z, rest) ← decodeVarNat bs
    pure (decodeZigZag z, rest)
  | .string, bs => do
    let (len, rest1) ← decodeVarNat bs
    let (cs, rest2) ← decodeCharsBinary len rest1
    pure (String.ofList cs, rest2)
  | .bytes, bs => do
    let (len, rest) ← decodeVarNat bs
    if rest.length < len then
      .error (.parseError "bytes" "unexpected end of byte array")
    else
      pure (ByteArray.mk (rest.take len).toArray, rest.drop len)

theorem Scalar.decodeBinaryBytes_encodeBinaryBytes :
    ∀ (s : Scalar) (v : s.Denote) (rest : List UInt8),
      s.decodeBinaryBytes (s.encodeBinaryBytes v ++ rest) = .ok (v, rest)
  | .unit, (), _ => rfl
  | .bool, false, _ => rfl
  | .bool, true, _ => rfl
  | .nat, n, rest => by simp [encodeBinaryBytes, decodeBinaryBytes]
  | .int, i, rest => by
    simp [encodeBinaryBytes, decodeBinaryBytes, bind, Except.bind, pure, Except.pure]
  | .string, str, rest => by
    simp [encodeBinaryBytes, decodeBinaryBytes, List.append_assoc,
      decodeCharsBinary_encodeCharsBinary, bind, Except.bind, pure, Except.pure]
  | .bytes, bs, rest => by
    have hlen : bs.size = bs.data.toList.length := by rfl
    simp only [encodeBinaryBytes, decodeBinaryBytes, List.append_assoc, decodeVarNat_encodeVarNat,
      bind, Except.bind, pure, Except.pure]
    have hnot : ¬(bs.data.toList ++ rest).length < bs.size := by
      rw [List.length_append, hlen]; omega
    rw [ite_eq_right hnot]
    have htake : (bs.data.toList ++ rest).take bs.size = bs.data.toList := by
      rw [hlen, List.take_left]
    have hdrop : (bs.data.toList ++ rest).drop bs.size = rest := by
      rw [hlen, List.drop_left]
    rw [htake, hdrop]

/-- Decode a `Scalar` value from the front of `bs`, enforcing `limits` on untrusted input. -/
def Scalar.decodeBinaryBytesBounded (limits : BinaryLimits) :
    (s : Scalar) → List UInt8 → Except DecodeError (s.Denote × List UInt8)
  | .unit, bs => .ok ((), bs)
  | .bool, 0 :: rest => .ok (false, rest)
  | .bool, 1 :: rest => .ok (true, rest)
  | .bool, _ => .error (.parseError "bool" "expected byte 0 or 1")
  | .nat, bs => decodeVarNatBounded limits.maxVarintBytes bs
  | .int, bs => do
    let (z, rest) ← decodeVarNatBounded limits.maxVarintBytes bs
    pure (decodeZigZag z, rest)
  | .string, bs => do
    let (len, rest1) ← decodeVarNatBounded limits.maxVarintBytes bs
    if len > limits.maxStringLen then
      .error (.parseError "string" "string length exceeds limit")
    else
      let (cs, rest2) ← decodeCharsBinaryAux (some limits.maxVarintBytes) len rest1 []
      pure (String.ofList cs, rest2)
  | .bytes, bs => do
    let (len, rest) ← decodeVarNatBounded limits.maxVarintBytes bs
    if len > limits.maxBytesLen then
      .error (.parseError "bytes" "byte array length exceeds limit")
    else if rest.length < len then
      .error (.parseError "bytes" "unexpected end of byte array")
    else
      pure (ByteArray.mk (rest.take len).toArray, rest.drop len)

/-! ## Binary codecs for `JsonValRaw`, `JsonVal`, and `JsonMap` -/

/-- Validate that `xs` is strictly sorted by `compare` and wrap it as a `JsonMap`. -/
def jsonMapOfSorted? {α : Type} (xs : List (String × α)) : Except DecodeError (JsonMap α) :=
  match JsonMap.ofSorted? xs with
  | some m => .ok m
  | none => .error (.parseError "dict" "map keys are not strictly sorted")

/-- `jsonMapOfSorted?` always succeeds on the canonical entry list of an existing `JsonMap`. -/
@[simp]
theorem jsonMapOfSorted?_entries {α : Type} (m : JsonMap α) :
    jsonMapOfSorted? m.entries = .ok m := by
  simp [jsonMapOfSorted?]

/-! ## Binary schema and entry codecs -/

/-- Tail-recursive helper for `encodeListBinary`. -/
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
  | cons x xs ih =>
    simp [encodeListBinaryRev, ih, List.reverse_append, List.append_assoc]

private theorem encodeListBinary_cons {α : Type} (enc : α → List UInt8) (x : α) (xs : List α) :
    encodeListBinary enc (x :: xs) = enc x ++ encodeListBinary enc xs := by
  simp [encodeListBinary, encodeListBinaryRev_eq]

/-- Tail-recursive helper for `decodeListBinary`. -/
def decodeListBinaryAux {α : Type}
    (dec : List UInt8 → Except DecodeError (α × List UInt8)) :
    Nat → List UInt8 → List α → Except DecodeError (List α × List UInt8)
  | 0, bs, acc => .ok (acc.reverse, bs)
  | n + 1, bs, acc => do
    let (x, rest1) ← dec bs
    decodeListBinaryAux dec n rest1 (x :: acc)

/-- Decode `n` consecutive elements using `dec` (tail-recursive). -/
def decodeListBinary {α : Type} (dec : List UInt8 → Except DecodeError (α × List UInt8))
    (n : Nat) (bs : List UInt8) : Except DecodeError (List α × List UInt8) :=
  decodeListBinaryAux dec n bs []

private theorem decodeListBinaryAux_encodeListBinary {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Except DecodeError (α × List UInt8))
    (hdec : ∀ x rest, dec (enc x ++ rest) = .ok (x, rest)) :
    ∀ (xs acc : List α) (rest : List UInt8),
      decodeListBinaryAux dec xs.length (encodeListBinary enc xs ++ rest) acc =
        .ok (acc.reverse ++ xs, rest)
  | [], acc, _ => by simp [decodeListBinaryAux, encodeListBinary, encodeListBinaryRev]
  | x :: xs, acc, rest => by
    rw [List.length_cons, encodeListBinary_cons, List.append_assoc]
    simp only [decodeListBinaryAux, hdec, bind, Except.bind]
    rw [decodeListBinaryAux_encodeListBinary enc dec hdec xs (x :: acc) rest]
    simp [List.reverse_cons, List.append_assoc]

private theorem decodeListBinary_encodeListBinary {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Except DecodeError (α × List UInt8))
    (hdec : ∀ x rest, dec (enc x ++ rest) = .ok (x, rest))
    (xs : List α) (rest : List UInt8) :
    decodeListBinary dec xs.length (encodeListBinary enc xs ++ rest) = .ok (xs, rest) := by
  simpa [decodeListBinary] using decodeListBinaryAux_encodeListBinary enc dec hdec xs [] rest

/-- Encode a `JsonValRaw` into canonical binary bytes
(`0=null, 1=bool, 2=int, 3=str, 4=arr, 5=obj`). -/
def encodeJsonValBinaryBytes : JsonValRaw → List UInt8
  | .null => [0]
  | .bool false => [1, 0]
  | .bool true => [1, 1]
  | .int n => 2 :: encodeVarNat (encodeZigZag n)
  | .str s =>
    let cs := s.toList
    3 :: (encodeVarNat cs.length ++ encodeCharsBinary cs)
  | .arr items => 4 :: (encodeVarNat items.length ++ encodeJsonValList items)
  | .obj fields =>
    5 :: (encodeVarNat fields.length ++ encodeJsonValEntries fields)
where
  /-- Encode a list of `JsonValRaw`s consecutively. -/
  encodeJsonValList : List JsonValRaw → List UInt8
    | [] => []
    | x :: xs => encodeJsonValBinaryBytes x ++ encodeJsonValList xs
  /-- Encode a list of `(String, JsonValRaw)` entries consecutively. -/
  encodeJsonValEntries : List (String × JsonValRaw) → List UInt8
    | [] => []
    | (k, v) :: rest =>
      Scalar.encodeBinaryBytes .string k ++ encodeJsonValBinaryBytes v ++ encodeJsonValEntries rest

/-- Decode a `(String, α)` entry from the front of `bs` using `valDec`. -/
def decodeEntryBytes {α : Type} (valDec : List UInt8 → Except DecodeError (α × List UInt8))
    (bs : List UInt8) : Except DecodeError ((String × α) × List UInt8) := do
  let (k, r1) ← Scalar.decodeBinaryBytes .string bs
  let (v, r2) ← valDec r1
  pure ((k, v), r2)

/-- Bounded decoder for a `(String, α)` entry enforcing `limits` on the string key. -/
def decodeEntryBytesBounded {α : Type} (limits : BinaryLimits)
    (valDec : List UInt8 → Except DecodeError (α × List UInt8))
    (bs : List UInt8) : Except DecodeError ((String × α) × List UInt8) := do
  let (k, r1) ← Scalar.decodeBinaryBytesBounded limits .string bs
  let (v, r2) ← valDec r1
  pure ((k, v), r2)

/-- Decode a `JsonValRaw` from `bs` using structural recursion fuel. -/
def decodeJsonValBinaryAux : Nat → List UInt8 → Except DecodeError (JsonValRaw × List UInt8)
  | 0, _ => .error (.parseError "json" "unexpected nesting depth or end of input")
  | _ + 1, 0 :: rest => .ok (.null, rest)
  | _ + 1, 1 :: 0 :: rest => .ok (.bool false, rest)
  | _ + 1, 1 :: 1 :: rest => .ok (.bool true, rest)
  | _ + 1, 1 :: _ => .error (.parseError "bool" "expected byte 0 or 1")
  | _ + 1, 2 :: rest => do
    let (z, rest') ← decodeVarNat rest
    pure (.int (decodeZigZag z), rest')
  | _ + 1, 3 :: rest => do
    let (len, rest1) ← decodeVarNat rest
    let (cs, rest2) ← decodeCharsBinary len rest1
    pure (.str (String.ofList cs), rest2)
  | fuel + 1, 4 :: rest => do
    let (len, rest1) ← decodeVarNat rest
    let (items, rest2) ← decodeListBinary (decodeJsonValBinaryAux fuel) len rest1
    pure (.arr items, rest2)
  | fuel + 1, 5 :: rest => do
    let (len, rest1) ← decodeVarNat rest
    let (es, rest2) ← decodeListBinary (decodeEntryBytes (decodeJsonValBinaryAux fuel)) len rest1
    pure (.obj es, rest2)
  | _ + 1, _ => .error (.parseError "json" "invalid JsonVal tag byte")

private theorem len_le_flatMap_of_mem {α β : Type} (f : α → List β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → (f x).length ≤ (xs.flatMap f).length
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | hrest
    · omega
    · have := len_le_flatMap_of_mem f hrest; omega

private theorem encodeJsonValList_eq_flatMap (xs : List JsonValRaw) :
    encodeJsonValBinaryBytes.encodeJsonValList xs = xs.flatMap encodeJsonValBinaryBytes := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [encodeJsonValBinaryBytes.encodeJsonValList, ih]

private theorem encodeJsonValEntries_eq_flatMap (xs : List (String × JsonValRaw)) :
    encodeJsonValBinaryBytes.encodeJsonValEntries xs =
      xs.flatMap fun p ↦
        Scalar.encodeBinaryBytes .string p.1 ++ encodeJsonValBinaryBytes p.2 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [encodeJsonValBinaryBytes.encodeJsonValEntries, ih, List.append_assoc]

private theorem decodeJsonValBinaryAux_encode :
    ∀ (v : JsonValRaw) (fuel : Nat) (rest : List UInt8),
      (encodeJsonValBinaryBytes v).length ≤ fuel →
      decodeJsonValBinaryAux fuel (encodeJsonValBinaryBytes v ++ rest) = .ok (v, rest)
  | v, 0, _, h => by
    cases v with
    | bool b => cases b <;> simp [encodeJsonValBinaryBytes] at h
    | _ => simp [encodeJsonValBinaryBytes] at h
  | .null, _ + 1, _, _ => rfl
  | .bool false, _ + 1, _, _ => rfl
  | .bool true, _ + 1, _, _ => rfl
  | .int n, _ + 1, rest, _ => by
    simp [encodeJsonValBinaryBytes, decodeJsonValBinaryAux, bind, Except.bind, pure, Except.pure]
  | .str s, _ + 1, rest, _ => by
    simp [encodeJsonValBinaryBytes, decodeJsonValBinaryAux, List.append_assoc,
      decodeCharsBinary_encodeCharsBinary, bind, Except.bind, pure, Except.pure]
  | .arr items, fuel + 1, rest, h => by
    have hitem : ∀ x ∈ items, (encodeJsonValBinaryBytes x).length ≤ fuel := by
      intro x hx
      have hsub : (encodeJsonValBinaryBytes x).length ≤
          (encodeJsonValBinaryBytes.encodeJsonValList items).length := by
        rw [encodeJsonValList_eq_flatMap]
        exact len_le_flatMap_of_mem encodeJsonValBinaryBytes hx
      simp only [encodeJsonValBinaryBytes, List.length_cons, List.length_append] at h
      omega
    have hdecList : ∀ (xs acc : List JsonValRaw) (suf : List UInt8),
        (∀ x ∈ xs, x ∈ items ∧ (encodeJsonValBinaryBytes x).length ≤ fuel) →
        decodeListBinaryAux (decodeJsonValBinaryAux fuel) xs.length
          (encodeJsonValBinaryBytes.encodeJsonValList xs ++ suf) acc =
          .ok (acc.reverse ++ xs, suf) := by
      intro xs
      induction xs with
      | nil =>
        intro acc suf _; simp [decodeListBinaryAux, encodeJsonValBinaryBytes.encodeJsonValList]
      | cons x xs ih =>
        intro acc suf hxs
        have ⟨hxmem, hxlen⟩ := hxs x List.mem_cons_self
        have hdec := decodeJsonValBinaryAux_encode x fuel
          (encodeJsonValBinaryBytes.encodeJsonValList xs ++ suf) hxlen
        simp only [List.length_cons, encodeJsonValBinaryBytes.encodeJsonValList, List.append_assoc,
          decodeListBinaryAux, hdec, bind, Except.bind]
        rw [ih (x :: acc) suf (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy))]
        simp [List.reverse_cons, List.append_assoc]
    simp only [encodeJsonValBinaryBytes, List.cons_append, List.append_assoc,
      decodeJsonValBinaryAux, decodeVarNat_encodeVarNat, bind, Except.bind, pure, Except.pure,
      decodeListBinary]
    rw [hdecList items [] rest (fun x hx ↦ ⟨hx, hitem x hx⟩)]
    simp
  | .obj fields, fuel + 1, rest, h => by
    have hent : ∀ p ∈ fields, (encodeJsonValBinaryBytes p.2).length ≤ fuel := by
      intro p hp
      have hsub : (encodeJsonValBinaryBytes p.2).length ≤
          (encodeJsonValBinaryBytes.encodeJsonValEntries fields).length := by
        rw [encodeJsonValEntries_eq_flatMap]
        have h1 := len_le_flatMap_of_mem
          (fun q : String × JsonValRaw ↦
            Scalar.encodeBinaryBytes .string q.1 ++ encodeJsonValBinaryBytes q.2) hp
        simp only [List.length_append] at h1
        omega
      simp only [encodeJsonValBinaryBytes, List.length_cons, List.length_append] at h
      omega
    have hdecEnt : ∀ (xs acc : List (String × JsonValRaw)) (suf : List UInt8),
        (∀ p ∈ xs, p ∈ fields ∧ (encodeJsonValBinaryBytes p.2).length ≤ fuel) →
        decodeListBinaryAux (decodeEntryBytes (decodeJsonValBinaryAux fuel)) xs.length
          (encodeJsonValBinaryBytes.encodeJsonValEntries xs ++ suf) acc =
          .ok (acc.reverse ++ xs, suf) := by
      intro xs
      induction xs with
      | nil =>
        intro acc suf _; simp [decodeListBinaryAux, encodeJsonValBinaryBytes.encodeJsonValEntries]
      | cons p xs ih =>
        rcases p with ⟨k, v⟩
        intro acc suf hxs
        have ⟨hpmem, hplen⟩ := hxs (k, v) List.mem_cons_self
        have hv := decodeJsonValBinaryAux_encode v fuel
          (encodeJsonValBinaryBytes.encodeJsonValEntries xs ++ suf) hplen
        simp only [List.length_cons, encodeJsonValBinaryBytes.encodeJsonValEntries,
          List.append_assoc, decodeListBinaryAux, decodeEntryBytes,
          Scalar.decodeBinaryBytes_encodeBinaryBytes .string k, hv,
          bind, Except.bind, pure, Except.pure]
        rw [ih ((k, v) :: acc) suf (fun q hq ↦ hxs q (List.mem_cons_of_mem _ hq))]
        simp [List.reverse_cons, List.append_assoc]
    simp only [encodeJsonValBinaryBytes, List.cons_append, List.append_assoc,
      decodeJsonValBinaryAux, decodeVarNat_encodeVarNat, bind, Except.bind, pure, Except.pure,
      decodeListBinary]
    rw [hdecEnt fields [] rest (fun p hp ↦ ⟨hp, hent p hp⟩)]
    simp
termination_by v _ _ _ => sizeOf v
decreasing_by
  · simp_wf
    have h := List.sizeOf_lt_of_mem hxmem
    omega
  · simp_wf
    have h := List.sizeOf_lt_of_mem hpmem
    have hs : sizeOf (k, v) = 1 + sizeOf k + sizeOf v := Prod.mk.sizeOf_spec ..
    omega

/-- Bounded binary decoder for `JsonValRaw` enforcing `limits.maxDepth` and collection limits. -/
def decodeJsonValBinaryBounded (limits : BinaryLimits) :
    Nat → List UInt8 → Except DecodeError (JsonValRaw × List UInt8)
  | 0, _ => .error (.parseError "json" "JsonVal exceeds maximum nesting depth")
  | _ + 1, 0 :: rest => .ok (.null, rest)
  | _ + 1, 1 :: 0 :: rest => .ok (.bool false, rest)
  | _ + 1, 1 :: 1 :: rest => .ok (.bool true, rest)
  | _ + 1, 1 :: _ => .error (.parseError "bool" "expected byte 0 or 1")
  | _ + 1, 2 :: rest => do
    let (z, rest') ← decodeVarNatBounded limits.maxVarintBytes rest
    pure (.int (decodeZigZag z), rest')
  | _ + 1, 3 :: rest => do
    let (s, rest') ← Scalar.decodeBinaryBytesBounded limits .string rest
    pure (.str s, rest')
  | fuel + 1, 4 :: rest => do
    let (len, rest1) ← decodeVarNatBounded limits.maxVarintBytes rest
    if len > limits.maxCollectionLen then
      .error (.parseError "array" "JsonVal array length exceeds limit")
    else
      let (items, rest2) ← decodeListBinary (decodeJsonValBinaryBounded limits fuel) len rest1
      pure (.arr items, rest2)
  | fuel + 1, 5 :: rest => do
    let (len, rest1) ← decodeVarNatBounded limits.maxVarintBytes rest
    if len > limits.maxCollectionLen then
      .error (.parseError "dict" "JsonVal object length exceeds limit")
    else
      let (es, rest2) ← decodeListBinary
        (decodeEntryBytesBounded limits (decodeJsonValBinaryBounded limits fuel)) len rest1
      pure (.obj es, rest2)
  | _ + 1, _ => .error (.parseError "json" "invalid JsonVal tag byte")

mutual
  /-- Encode a value denoted by `s` to canonical bytes. -/
  def Schema.encodeBinaryBytes : (s : Schema) → s.Denote → List UInt8
    | .scalar s, v => s.encodeBinaryBytes v
    | .option _, none => [0]
    | .option inner, some v => 1 :: inner.encodeBinaryBytes v
    | .array elem, arr =>
      encodeVarNat arr.size ++ encodeListBinary elem.encodeBinaryBytes arr.toList
    | .dict val, mp =>
      encodeVarNat mp.entries.length ++
        encodeListBinary (fun p ↦ Scalar.encodeBinaryBytes .string p.1 ++ val.encodeBinaryBytes p.2)
          mp.entries
    | .record fields, v => fields.encodeRecordBinaryBytes v
    | .tagged vars, v =>
      let (idx, payload) := vars.taggedPayloadBinary v
      encodeVarNat idx ++ payload
    | .dynamic _, v =>
      let payload := encodeJsonValBinaryBytes v.val
      encodeVarNat payload.length ++ payload
    | .named _ _ body, v => body.encodeBinaryBytes v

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

mutual
  /-- Decode a value denoted by `s` from the front of `bs`, returning unconsumed bytes. -/
  def Schema.decodeBinaryBytes :
      (s : Schema) → List UInt8 → Except DecodeError (s.Denote × List UInt8)
    | .scalar s, bs => s.decodeBinaryBytes bs
    | .option _, 0 :: rest => .ok (none, rest)
    | .option inner, 1 :: rest => do
      let (v, rest') ← inner.decodeBinaryBytes rest
      pure (some v, rest')
    | .option _, _ => .error (.parseError "option" "expected tag byte 0 or 1")
    | .array elem, bs => do
      let (len, rest1) ← decodeVarNat bs
      let (xs, rest2) ← decodeListBinary elem.decodeBinaryBytes len rest1
      pure (xs.toArray, rest2)
    | .dict val, bs => do
      let (len, rest1) ← decodeVarNat bs
      let (es, rest2) ← decodeListBinary (decodeEntryBytes val.decodeBinaryBytes) len rest1
      let mp ← jsonMapOfSorted? es
      pure (mp, rest2)
    | .record fields, bs => fields.decodeRecordBinaryBytes bs
    | .tagged vars, bs => do
      let (idx, rest) ← decodeVarNat bs
      vars.decodeTaggedAtBinary idx rest
    | .dynamic _, bs => do
      let (len, rest1) ← decodeVarNat bs
      if rest1.length < len then
        .error (.parseError "json" "unexpected end of JsonVal payload")
      else
        let (raw, trailing) ← decodeJsonValBinaryAux len (rest1.take len)
        if trailing.isEmpty then
          if h : raw.isCanonical = true then
            pure (⟨raw, h⟩, rest1.drop len)
          else
            .error (.parseError "json" "decoded JsonVal is not canonical")
        else
          .error (.parseError "json" "unexpected trailing bytes in JsonVal payload")
    | .named _ _ body, bs => body.decodeBinaryBytes bs

  /-- Decode a record payload sequentially from the front of `bs`. -/
  def Entries.decodeRecordBinaryBytes :
      (es : Entries) → List UInt8 → Except DecodeError (es.RecordDenote × List UInt8)
    | .nil, bs => .ok ((), bs)
    | .cons _ _ f r, bs => do
      let (x, rest1) ← f.decodeBinaryBytes bs
      let (xs, rest2) ← r.decodeRecordBinaryBytes rest1
      pure ((x, xs), rest2)

  /-- Decode a tagged union variant at index `idx` from the front of `bs`. -/
  def Entries.decodeTaggedAtBinary :
      (es : Entries) → Nat → List UInt8 → Except DecodeError (es.TaggedDenote × List UInt8)
    | .nil, _, _ => .error (.parseError "tagged" "variant tag out of range")
    | .cons _ _ p _, 0, bs => do
      let (x, rest) ← p.decodeBinaryBytes bs
      pure (.inl x, rest)
    | .cons _ _ _ r, k + 1, bs => do
      let (y, rest) ← r.decodeTaggedAtBinary k bs
      pure (.inr y, rest)
end

mutual
  /-- Prefix round-trip soundness for `Schema.decodeBinaryBytes` (no `Schema.WF` required). -/
  theorem Schema.decodeBinaryBytes_encodeBinaryBytes :
      ∀ (s : Schema) (v : s.Denote) (rest : List UInt8),
        s.decodeBinaryBytes (s.encodeBinaryBytes v ++ rest) = .ok (v, rest)
    | .scalar s, v, rest => s.decodeBinaryBytes_encodeBinaryBytes v rest
    | .option _, none, _ => rfl
    | .option inner, some v, rest => by
      simp [Schema.encodeBinaryBytes, Schema.decodeBinaryBytes,
        inner.decodeBinaryBytes_encodeBinaryBytes v rest, bind, Except.bind, pure, Except.pure]
    | .array elem, arr, rest => by
      have hlen : arr.size = arr.toList.length := by simp
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytes, List.append_assoc,
        decodeVarNat_encodeVarNat, bind, Except.bind, pure, Except.pure, hlen]
      rw [decodeListBinary_encodeListBinary elem.encodeBinaryBytes elem.decodeBinaryBytes
        (fun x r ↦ elem.decodeBinaryBytes_encodeBinaryBytes x r) arr.toList rest]
    | .dict val, mp, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytes, List.append_assoc,
        decodeVarNat_encodeVarNat, bind, Except.bind, pure, Except.pure]
      rw [decodeListBinary_encodeListBinary
        (fun p : String × val.Denote ↦
          Scalar.encodeBinaryBytes .string p.1 ++ val.encodeBinaryBytes p.2)
        (decodeEntryBytes val.decodeBinaryBytes)
        (fun p r ↦ by
          simp [decodeEntryBytes, List.append_assoc,
            Scalar.decodeBinaryBytes_encodeBinaryBytes .string p.1,
            val.decodeBinaryBytes_encodeBinaryBytes p.2, bind, Except.bind, pure, Except.pure])
        mp.entries rest]
      simp
    | .record fields, v, rest => fields.decodeRecordBinaryBytes_encodeRecordBinaryBytes v rest
    | .tagged vars, v, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytes, List.append_assoc,
        decodeVarNat_encodeVarNat, bind, Except.bind]
      exact vars.decodeTaggedAtBinary_taggedPayloadBinary v rest
    | .dynamic _, v, rest => by
      simp only [Schema.encodeBinaryBytes, Schema.decodeBinaryBytes, List.append_assoc,
        decodeVarNat_encodeVarNat, bind, Except.bind, pure, Except.pure]
      have hnot : ¬(encodeJsonValBinaryBytes v.val ++ rest).length <
          (encodeJsonValBinaryBytes v.val).length := by
        rw [List.length_append]; omega
      rw [ite_eq_right hnot, List.take_left, List.drop_left]
      have hdec := decodeJsonValBinaryAux_encode v.val (encodeJsonValBinaryBytes v.val).length []
        (Nat.le_refl _)
      simp only [List.append_nil] at hdec
      simp [hdec, v.property]
    | .named _ _ body, v, rest => body.decodeBinaryBytes_encodeBinaryBytes v rest

  /-- Prefix round-trip soundness for `Entries.decodeRecordBinaryBytes`. -/
  theorem Entries.decodeRecordBinaryBytes_encodeRecordBinaryBytes :
      ∀ (es : Entries) (v : es.RecordDenote) (rest : List UInt8),
        es.decodeRecordBinaryBytes (es.encodeRecordBinaryBytes v ++ rest) = .ok (v, rest)
    | .nil, (), _ => rfl
    | .cons _ _ f r, (x, xs), rest => by
      simp [Entries.encodeRecordBinaryBytes, Entries.decodeRecordBinaryBytes, List.append_assoc,
        f.decodeBinaryBytes_encodeBinaryBytes x,
        r.decodeRecordBinaryBytes_encodeRecordBinaryBytes xs,
        bind, Except.bind, pure, Except.pure]

  /-- Prefix round-trip soundness for `Entries.decodeTaggedAtBinary`. -/
  theorem Entries.decodeTaggedAtBinary_taggedPayloadBinary :
      ∀ (es : Entries) (v : es.TaggedDenote) (rest : List UInt8),
        let (idx, payload) := es.taggedPayloadBinary v
        es.decodeTaggedAtBinary idx (payload ++ rest) = .ok (v, rest)
    | .nil, e, _ => nomatch e
    | .cons _ _ p _, .inl x, rest => by
      simp [Entries.taggedPayloadBinary, Entries.decodeTaggedAtBinary,
        p.decodeBinaryBytes_encodeBinaryBytes x rest, bind, Except.bind, pure, Except.pure]
    | .cons _ _ _ r, .inr y, rest => by
      have ih := r.decodeTaggedAtBinary_taggedPayloadBinary y rest
      simp only [Entries.taggedPayloadBinary] at ih ⊢
      cases h : r.taggedPayloadBinary y with
      | mk k bs =>
        simp only [h] at ih
        simp [Entries.decodeTaggedAtBinary, ih, bind, Except.bind, pure, Except.pure]
end

/-! ## Bounded decoding for untrusted wire inputs -/

mutual
  /-- Decode a value denoted by `s` enforcing `limits` (rejecting oversized varints, strings,
  byte arrays, and zero-byte-element arrays before looping). -/
  def Schema.decodeBinaryBytesBounded (limits : BinaryLimits) :
      (s : Schema) → List UInt8 → Except DecodeError (s.Denote × List UInt8)
    | .scalar s, bs => s.decodeBinaryBytesBounded limits bs
    | .option _, 0 :: rest => .ok (none, rest)
    | .option inner, 1 :: rest => do
      let (v, rest') ← inner.decodeBinaryBytesBounded limits rest
      pure (some v, rest')
    | .option _, _ => .error (.parseError "option" "expected tag byte 0 or 1")
    | .array elem, bs => do
      let (len, rest1) ← decodeVarNatBounded limits.maxVarintBytes bs
      if len > limits.maxCollectionLen then
        .error (.parseError "array" "array length exceeds limit")
      else
        let (xs, rest2) ← decodeListBinary (elem.decodeBinaryBytesBounded limits) len rest1
        pure (xs.toArray, rest2)
    | .dict val, bs => do
      let (len, rest1) ← decodeVarNatBounded limits.maxVarintBytes bs
      if len > limits.maxCollectionLen then
        .error (.parseError "dict" "dict length exceeds limit")
      else
        let (es, rest2) ← decodeListBinary
          (decodeEntryBytesBounded limits (val.decodeBinaryBytesBounded limits)) len rest1
        let mp ← jsonMapOfSorted? es
        pure (mp, rest2)
    | .record fields, bs => fields.decodeRecordBinaryBytesBounded limits bs
    | .tagged vars, bs => do
      let (idx, rest) ← decodeVarNatBounded limits.maxVarintBytes bs
      vars.decodeTaggedAtBinaryBounded limits idx rest
    | .dynamic _, bs => do
      let (len, rest1) ← decodeVarNatBounded limits.maxVarintBytes bs
      if len > limits.maxBytesLen then
        .error (.parseError "json" "JsonVal payload exceeds limit")
      else if rest1.length < len then
        .error (.parseError "json" "unexpected end of JsonVal payload")
      else
        let (raw, trailing) ← decodeJsonValBinaryBounded limits limits.maxDepth (rest1.take len)
        if trailing.isEmpty then
          if h : raw.isCanonical = true then
            pure (⟨raw, h⟩, rest1.drop len)
          else
            .error (.parseError "json" "decoded JsonVal is not canonical")
        else
          .error (.parseError "json" "unexpected trailing bytes in JsonVal payload")
    | .named _ _ body, bs => body.decodeBinaryBytesBounded limits bs

  /-- Bounded decoder for record payloads. -/
  def Entries.decodeRecordBinaryBytesBounded (limits : BinaryLimits) :
      (es : Entries) → List UInt8 → Except DecodeError (es.RecordDenote × List UInt8)
    | .nil, bs => .ok ((), bs)
    | .cons _ _ f r, bs => do
      let (x, rest1) ← f.decodeBinaryBytesBounded limits bs
      let (xs, rest2) ← r.decodeRecordBinaryBytesBounded limits rest1
      pure ((x, xs), rest2)

  /-- Bounded decoder for tagged union payloads. -/
  def Entries.decodeTaggedAtBinaryBounded (limits : BinaryLimits) :
      (es : Entries) → Nat → List UInt8 → Except DecodeError (es.TaggedDenote × List UInt8)
    | .nil, _, _ => .error (.parseError "tagged" "variant tag out of range")
    | .cons _ _ p _, 0, bs => do
      let (x, rest) ← p.decodeBinaryBytesBounded limits bs
      pure (.inl x, rest)
    | .cons _ _ _ r, k + 1, bs => do
      let (y, rest) ← r.decodeTaggedAtBinaryBounded limits k bs
      pure (.inr y, rest)
end

/-! ## `ByteArray` top-level wrappers and `HasSchema` integration -/

/-- Encode a value denoted by `s` into a canonical `ByteArray`. Intended for compact structured
payloads and sealed tokens. -/
def Schema.encodeBinary (s : Schema) (v : s.Denote) : ByteArray :=
  ByteArray.mk (s.encodeBinaryBytes v).toArray

/-- Decode a value denoted by `s` from a `ByteArray`, rejecting trailing bytes. -/
def Schema.decodeBinary (s : Schema) (bs : ByteArray) : Except DecodeError s.Denote :=
  match s.decodeBinaryBytes bs.data.toList with
  | .ok (v, []) => .ok v
  | .ok (_, _ :: _) => .error (.parseError "binary" "unexpected trailing bytes")
  | .error err => .error err

/-- Decode a value denoted by `s` from an untrusted `ByteArray`, enforcing `limits` and rejecting
trailing bytes. -/
def Schema.decodeBinaryBounded (s : Schema) (bs : ByteArray) (limits : BinaryLimits := {}) :
    Except DecodeError s.Denote :=
  match s.decodeBinaryBytesBounded limits bs.data.toList with
  | .ok (v, []) => .ok v
  | .ok (_, _ :: _) => .error (.parseError "binary" "unexpected trailing bytes")
  | .error err => .error err

/-- Kernel-verified binary round-trip soundness for every `Schema` (no `Schema.WF` required). -/
@[simp] theorem Schema.decodeBinary_encodeBinary (s : Schema) (v : s.Denote) :
    s.decodeBinary (s.encodeBinary v) = .ok v := by
  have h := s.decodeBinaryBytes_encodeBinaryBytes v []
  simp only [List.append_nil] at h
  simp only [Schema.encodeBinary, Schema.decodeBinary, List.toList_toArray, h]

/-- `Schema.encodeBinary` is injective on every `Schema`. -/
theorem Schema.encodeBinary_injective (s : Schema) {v₁ v₂ : s.Denote}
    (h : s.encodeBinary v₁ = s.encodeBinary v₂) : v₁ = v₂ := by
  have h1 := congrArg s.decodeBinary h
  simp at h1
  exact h1

/-- Encode any `[HasSchema α]` value into canonical binary bytes. -/
def HasSchema.encodeBinary {α : Type} [inst : HasSchema α] (a : α) : ByteArray :=
  inst.schema.encodeBinary (inst.toWire a)

/-- Decode any `[HasSchema α]` value from canonical binary bytes, rejecting trailing bytes. -/
def HasSchema.decodeBinary {α : Type} [inst : HasSchema α] (bs : ByteArray) :
    Except DecodeError α :=
  (inst.schema.decodeBinary bs).bind inst.ofWire

/-- Decode any `[HasSchema α]` value from untrusted binary bytes, enforcing `limits` and
rejecting trailing bytes. -/
def HasSchema.decodeBinaryBounded {α : Type} [inst : HasSchema α] (bs : ByteArray)
    (limits : BinaryLimits := {}) : Except DecodeError α :=
  (inst.schema.decodeBinaryBounded bs limits).bind inst.ofWire

/-- Kernel-verified binary round-trip soundness for any `[LawfulHasSchema α]`. -/
@[simp] theorem LawfulHasSchema.decodeBinary_encodeBinary {α : Type} [HasSchema α]
    [hl : LawfulHasSchema α] (a : α) :
    HasSchema.decodeBinary (HasSchema.encodeBinary a) = .ok a := by
  simp [HasSchema.decodeBinary, HasSchema.encodeBinary, Except.bind, hl.ofWire_toWire]

end PolyFunServer.Schema
