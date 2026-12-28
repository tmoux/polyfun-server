module

public import PolyFunServer.Seal
public import PolyFunServer.Crypto.Sodium

/-!
# `libsodium`-backed HMAC-SHA256 `Sealer.MacBackend` and sealers

Drop-in native replacements for `PolyFunServer.Seal.Sealer.hmac` and
`PolyFunServer.Seal.Sealer.hmacKeyRing` via `PolyFunServer.Seal.Sealer.MacBackend`, preserving
exact wire compatibility with pure-Lean `PolyFunServer.Seal`. `MacBackend.Lawful` is intentionally
omitted here because `Sodium.constantTimeEq` is an opaque native binding; compatibility is
exercised in `CryptoTest`.
-/

@[expose] public section

universe u v

namespace PolyFunServer.Crypto

open PolyFunServer.Seal

/-- Native `libsodium` `Sealer.MacBackend` using `Sodium.hmacSha256` and `Sodium.constantTimeEq`. -/
def sodiumMacBackend : Sealer.MacBackend where
  mac := Sodium.hmacSha256
  eqTag := Sodium.constantTimeEq

/-- Native `libsodium` HMAC-SHA256 sealer wire-compatible with `Sealer.hmac`. -/
def sodiumHmacSealer {C : Type u} {E : Type v} (key : ByteArray) (codec : ByteCodec C E) :
    Sealer C SealedToken Unit (SealError E) :=
  Sealer.ofMac sodiumMacBackend key codec

/-- Native `libsodium` key-ring HMAC-SHA256 sealer wire-compatible with `Sealer.hmacKeyRing`. -/
def sodiumKeyRingSealer {C : Type u} {E : Type v} (kr : KeyRing) (codec : ByteCodec C E) :
    Sealer C KeyedToken Unit (SealError E) :=
  Sealer.ofMacKeyRing sodiumMacBackend kr codec

end PolyFunServer.Crypto
