module

/-!
# SHA-256 in pure Lean

A straightforward implementation of SHA-256 (FIPS 180-4) over `ByteArray`, used by the HMAC
sealer. It is a reference implementation: correct on the standard test vectors (see the test
driver), with no claims about speed or side-channel resistance.

## Main definitions

* `PolyFunServer.Seal.SHA256.hash`: the 32-byte digest of a message.
-/

public section

namespace PolyFunServer.Seal.SHA256

/-- The SHA-256 block size in bytes. -/
def blockSize : Nat := 64

/-- The 64 round constants: the first 32 bits of the fractional parts of the cube roots of the
first 64 primes. -/
private def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value: the first 32 bits of the fractional parts of the square roots of
the first 8 primes. -/
private def H0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Rotate a 32-bit word right by `n` bits (`0 < n < 32`). -/
@[inline] private def rotr (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- Pad a message to a multiple of `blockSize` bytes: a `1` bit, zeros, and the 64-bit big-endian
bit length. -/
private def pad (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := (msg.size.toUInt64) * 8
  let mut out := msg.push 0x80
  while out.size % blockSize != blockSize - 8 do
    out := out.push 0
  for i in [0:8] do
    out := out.push ((bitLen >>> (UInt64.ofNat (8 * (7 - i)))).toUInt8)
  return out

/-- Bounds-checked byte read returning `0` past the end of `bytes`. -/
@[inline] private def byteAt (bytes : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bytes.size then bytes[i] else 0

/-- Read the big-endian 32-bit word at byte offset `off`. -/
@[inline] private def readWord (bytes : ByteArray) (off : Nat) : UInt32 :=
  (byteAt bytes off).toUInt32 <<< 24 ||| (byteAt bytes (off + 1)).toUInt32 <<< 16 |||
    (byteAt bytes (off + 2)).toUInt32 <<< 8 ||| (byteAt bytes (off + 3)).toUInt32

/-- Process one `blockSize`-byte block starting at byte offset `off`. -/
private def compress (h : Array UInt32) (bytes : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty blockSize
  for i in [0:16] do
    w := w.push (readWord bytes (off + 4 * i))
  for i in [16:blockSize] do
    let w15 := w.getD (i - 15) 0
    let w2 := w.getD (i - 2) 0
    let s0 := rotr w15 7 ^^^ rotr w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr w2 17 ^^^ rotr w2 19 ^^^ (w2 >>> 10)
    w := w.push (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1)
  let mut a := h.getD 0 0
  let mut b := h.getD 1 0
  let mut c := h.getD 2 0
  let mut d := h.getD 3 0
  let mut e := h.getD 4 0
  let mut f := h.getD 5 0
  let mut g := h.getD 6 0
  let mut hh := h.getD 7 0
  for i in [0:blockSize] do
    let S1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := hh + S1 + ch + K.getD i 0 + w.getD i 0
    let S0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := S0 + maj
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[h.getD 0 0 + a, h.getD 1 0 + b, h.getD 2 0 + c, h.getD 3 0 + d,
    h.getD 4 0 + e, h.getD 5 0 + f, h.getD 6 0 + g, h.getD 7 0 + hh]

/-- Serialize the hash state as 32 big-endian bytes. -/
private def digestBytes (h : Array UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for word in h do
    out := out.push (word >>> 24).toUInt8
    out := out.push (word >>> 16).toUInt8
    out := out.push (word >>> 8).toUInt8
    out := out.push word.toUInt8
  return out

/-- The SHA-256 digest of a message (32 bytes). -/
def hash (msg : ByteArray) : ByteArray := Id.run do
  let padded := pad msg
  let mut h := H0
  for i in [0:padded.size / blockSize] do
    h := compress h padded (blockSize * i)
  return digestBytes h

end PolyFunServer.Seal.SHA256
