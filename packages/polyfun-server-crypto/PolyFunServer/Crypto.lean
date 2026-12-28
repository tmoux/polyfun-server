module

public import PolyFunServer.Crypto.Sodium
public import PolyFunServer.Crypto.Sealer

/-!
# `PolyFunServer.Crypto`

Optional native `libsodium` cryptography package providing constant-time SHA-256, HMAC-SHA256,
Argon2id password hashing, byte comparison, and `MacBackend`-backed sealers wire-compatible with
`PolyFunServer.Seal`.
-/
