module

/-!
# Native `libsodium` SHA-256, HMAC-SHA256, Argon2id, and constant-time equality bindings

Provides constant-time native primitives backed by `libsodium` (`c/polyfun_crypto.c`):

* `sha256`: `crypto_hash_sha256` (32-byte digest).
* `hmacSha256`: RFC 2104 HMAC-SHA256 via streaming `crypto_auth_hmacsha256_{init,update,final}`.
* `constantTimeEq`: `sodium_memcmp` comparison (returns `false` when byte lengths differ).
* `Argon2Params`, `hashPassword`, `verifyPassword`, `passwordNeedsRehash`: Argon2id password
  hashing (`crypto_pwhash_ALG_ARGON2ID13`).
-/

public section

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

/-- Cost parameters for libsodium Argon2id password hashing. -/
structure Argon2Params where
  /-- Iteration / operation count (`crypto_pwhash_argon2id_OPSLIMIT_*`). -/
  opsLimit : UInt64
  /-- Memory cost in bytes (`crypto_pwhash_argon2id_MEMLIMIT_*`). -/
  memLimit : UInt64
  deriving DecidableEq, Repr

namespace Argon2Params

/-- Minimal libsodium parameters intended solely for fast unit tests. -/
def testFast : Argon2Params := ⟨1, 8192⟩

/-- Recommended interactive login cost parameters (64 MiB). -/
def interactive : Argon2Params := ⟨2, 67108864⟩

/-- Moderate cost parameters (256 MiB). -/
def moderate : Argon2Params := ⟨3, 268435456⟩

/-- Sensitive offline-secret cost parameters (1 GiB). -/
def sensitive : Argon2Params := ⟨4, 1073741824⟩

end Argon2Params

/-- Low-level Argon2id password hash binding returning a PHC string. -/
@[extern "polyfun_sodium_pwhash_str"]
private opaque pwhashStrRaw (password : @& String) (opsLimit memLimit : UInt64) : IO String

/-- Low-level Argon2id PHC hash verification binding (returns `false` on malformed hashes). -/
@[extern "polyfun_sodium_pwhash_str_verify"]
private opaque pwhashStrVerify (storedHash password : @& String) : IO Bool

/-- Low-level Argon2id rehash check binding (returns `true` if malformed or parameters differ). -/
@[extern "polyfun_sodium_pwhash_str_needs_rehash"]
private opaque pwhashStrNeedsRehashRaw (storedHash : @& String)
    (opsLimit memLimit : UInt64) : IO Bool

/-- Hash `password` with Argon2id using `params` (defaults to `.interactive`). -/
def hashPassword (password : String) (params : Argon2Params := .interactive) : IO String :=
  pwhashStrRaw password params.opsLimit params.memLimit

/-- Verify `password` against an Argon2id PHC string `storedHash` in constant time. -/
def verifyPassword (storedHash password : String) : IO Bool :=
  pwhashStrVerify storedHash password

/-- Return `true` iff `storedHash` should be rehashed under `params` (or is malformed). -/
def passwordNeedsRehash (storedHash : String) (params : Argon2Params := .interactive) : IO Bool :=
  pwhashStrNeedsRehashRaw storedHash params.opsLimit params.memLimit

end PolyFunServer.Crypto.Sodium
