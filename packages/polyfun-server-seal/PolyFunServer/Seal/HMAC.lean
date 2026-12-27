module

public import PolyFunServer.Seal.SHA256

/-!
# HMAC-SHA256 in pure Lean

HMAC (RFC 2104) instantiated with the pure-Lean `SHA256.hash`. Checked against the RFC 4231
test vectors in the test driver.

## Main definitions

* `PolyFunServer.Seal.hmacSha256 key msg`: the 32-byte authentication tag of `msg` under `key`.
-/

@[expose] public section

namespace PolyFunServer.Seal

/-- XOR every byte of `bytes` with `pad`. -/
def xorBytes (bytes : ByteArray) (pad : UInt8) : ByteArray :=
  ⟨bytes.data.map (· ^^^ pad)⟩

/-- Bring a key to exactly one SHA-256 block: hash it if it is longer, then pad with zeros. -/
def hmacBlockKey (key : ByteArray) : ByteArray := Id.run do
  let mut k := if key.size > SHA256.blockSize then SHA256.hash key else key
  while k.size < SHA256.blockSize do
    k := k.push 0
  return k

/-- HMAC-SHA256: `H((K ⊕ opad) ‖ H((K ⊕ ipad) ‖ msg))`. -/
def hmacSha256 (key msg : ByteArray) : ByteArray :=
  let k := hmacBlockKey key
  SHA256.hash (xorBytes k 0x5c ++ SHA256.hash (xorBytes k 0x36 ++ msg))

end PolyFunServer.Seal
