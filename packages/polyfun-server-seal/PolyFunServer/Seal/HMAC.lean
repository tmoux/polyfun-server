module

public import PolyFunServer.Seal.SHA256

/-!
# HMAC-SHA256 in pure Lean

HMAC (RFC 2104) instantiated with the pure-Lean `SHA256.hash`. Checked against the RFC 4231
test vectors in the test driver.

## Main definitions

* `PolyFunServer.Seal.PureHmac.hmacSha256 key msg`: the 32-byte authentication tag of `msg`
  under `key`.
* `PolyFunServer.Seal.PureHmac.constantTimeEq a b`: constant-time byte-array equality
  (`constantTimeEq_eq_true_iff`).
-/

public section

namespace PolyFunServer.Seal.PureHmac

/-- XOR every byte of `bytes` with `pad`. -/
private def xorBytes (bytes : ByteArray) (pad : UInt8) : ByteArray :=
  ⟨bytes.data.map (· ^^^ pad)⟩

/-- Bring a key to exactly one SHA-256 block: hash it if it is longer, then pad with zeros. -/
private def hmacBlockKey (key : ByteArray) : ByteArray := Id.run do
  let mut k := if key.size > SHA256.blockSize then SHA256.hash key else key
  while k.size < SHA256.blockSize do
    k := k.push 0
  return k

/-- HMAC-SHA256: `H((K ⊕ opad) ‖ H((K ⊕ ipad) ‖ msg))`. -/
def hmacSha256 (key msg : ByteArray) : ByteArray :=
  let k := hmacBlockKey key
  SHA256.hash (xorBytes k 0x5c ++ SHA256.hash (xorBytes k 0x36 ++ msg))

/-- Accumulate bytewise XOR differences across all remaining indices without early exit. -/
private def constantTimeXor (a b : ByteArray) (hsz : a.size = b.size) (i : Nat)
    (acc : UInt8) : UInt8 :=
  if h : i < a.size then
    constantTimeXor a b hsz (i + 1) (acc ||| (a[i] ^^^ b[i]'(hsz ▸ h)))
  else
    acc
termination_by a.size - i

/-- Constant-time equality for equal-length byte arrays (accumulates XOR across every byte without
short-circuiting on mismatches). -/
def constantTimeEq (a b : ByteArray) : Bool :=
  if h : a.size = b.size then
    constantTimeXor a b h 0 0 == 0
  else
    false

private theorem uint8_or_eq_zero_iff (x y : UInt8) :
    (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hbv : x.toBitVec ||| y.toBitVec = 0#8 := congrArg UInt8.toBitVec h
    have hbit (k : Nat) (hk : k < 8) : x.toBitVec[k] = false ∧ y.toBitVec[k] = false := by
      have := congrArg (·[k]) hbv
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at this
      exact this
    exact
      ⟨UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getElem_eq fun k hk ↦ by simpa using (hbit k hk).1),
       UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getElem_eq fun k hk ↦ by simpa using (hbit k hk).2)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem uint8_xor_eq_zero_iff (x y : UInt8) :
    (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    have hbv : x.toBitVec ^^^ y.toBitVec = 0#8 := congrArg UInt8.toBitVec h
    exact UInt8.eq_of_toBitVec_eq (BitVec.xor_eq_zero_iff.mp hbv)
  · rintro rfl
    exact UInt8.eq_of_toBitVec_eq BitVec.xor_self

private theorem constantTimeXor_eq_zero_iff (a b : ByteArray) (hsz : a.size = b.size)
    (i : Nat) (acc : UInt8) :
    constantTimeXor a b hsz i acc = 0 ↔
      acc = 0 ∧ ∀ j, i ≤ j → (hj : j < a.size) → a[j] = b[j]'(hsz ▸ hj) := by
  fun_induction constantTimeXor a b hsz i acc with
  | case1 i acc h ih =>
    rw [ih, uint8_or_eq_zero_iff, uint8_xor_eq_zero_iff]
    constructor
    · rintro ⟨⟨hacc, hi⟩, hrest⟩
      refine ⟨hacc, fun j hij hj ↦ ?_⟩
      by_cases hjeq : j = i
      · subst hjeq; exact hi
      · exact hrest j (by omega) hj
    · rintro ⟨hacc, hall⟩
      exact ⟨⟨hacc, hall i (Nat.le_refl i) h⟩, fun j hij hj ↦ hall j (by omega) hj⟩
  | case2 i acc h =>
    exact ⟨fun hacc ↦ ⟨hacc, fun _ _ hj ↦ by omega⟩, fun ⟨hacc, _⟩ ↦ hacc⟩

/-- `constantTimeEq` agrees identically with propositional equality on `ByteArray`. -/
@[simp] theorem constantTimeEq_eq_true_iff (a b : ByteArray) :
    constantTimeEq a b = true ↔ a = b := by
  unfold constantTimeEq
  split
  case isTrue hsz =>
    rw [beq_iff_eq, constantTimeXor_eq_zero_iff]
    constructor
    · rintro ⟨_, hall⟩
      cases a with | mk ad =>
      cases b with | mk bd =>
      congr 1
      apply Array.ext
      · exact hsz
      · intro j hj1 _
        exact hall j (Nat.zero_le j) hj1
    · rintro rfl
      exact ⟨rfl, fun _ _ _ ↦ rfl⟩
  case isFalse hsz =>
    constructor
    · intro h; cases h
    · rintro rfl; exact (hsz rfl).elim

end PolyFunServer.Seal.PureHmac
