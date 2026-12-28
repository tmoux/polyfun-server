/-!
# Native `libsodium` SHA-256, HMAC-SHA256, and constant-time equality bindings

Provides constant-time native primitives backed by `libsodium` (`c/polyfun_crypto.c`):

* `sha256`: `crypto_hash_sha256` (32-byte digest).
* `hmacSha256`: RFC 2104 HMAC-SHA256 via streaming `crypto_auth_hmacsha256_{init,update,final}`
  (handles arbitrary key lengths including keys longer than 64 bytes, and zeroes state memory
  with `sodium_memzero`).
* `constantTimeEq`: `sodium_memcmp` comparison (returns `false` when byte lengths differ).
-/

namespace PolyFunServer.Crypto.Sodium

/-- Compute the 32-byte SHA-256 digest of `input` using `libsodium`. -/
@[extern "polyfun_sodium_sha256"]
opaque sha256 (input : @& ByteArray) : ByteArray

/-- Compute the 32-byte RFC 2104 HMAC-SHA256 tag for `msg` under arbitrary-length `key`
using `libsodium` (zeroing internal state via `sodium_memzero`). -/
@[extern "polyfun_sodium_hmac_sha256"]
opaque hmacSha256 (key : @& ByteArray) (msg : @& ByteArray) : ByteArray

/-- Compare two byte arrays for equality using `libsodium`'s `sodium_memcmp`
(returns `false` if their lengths differ). -/
@[extern "polyfun_sodium_ct_eq"]
opaque constantTimeEq (a : @& ByteArray) (b : @& ByteArray) : Bool

end PolyFunServer.Crypto.Sodium
