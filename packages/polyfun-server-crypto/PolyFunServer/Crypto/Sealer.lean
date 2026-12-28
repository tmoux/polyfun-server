import PolyFunServer.Seal
import PolyFunServer.Crypto.Sodium

/-!
# `libsodium`-backed HMAC-SHA256 sealers

Drop-in native replacements for `PolyFunServer.Seal.Sealer.hmac` and
`PolyFunServer.Seal.Sealer.hmacKeyRing` producing and verifying the exact same wire format
(`SealedToken` and `KeyedToken` with `Sealer.macInput` / `KeyedToken.macInput` domain separation).
Tokens minted by pure-Lean `PolyFunServer.Seal` verify under `PolyFunServer.Crypto` and vice versa.
-/

universe u v

namespace PolyFunServer.Crypto

open PolyFunServer.Seal

/-- Native `libsodium` HMAC-SHA256 sealer wire-compatible with `PolyFunServer.Seal.Sealer.hmac`.
Deterministic (`Seed := Unit`). Tags are verified with `Sodium.constantTimeEq`.
Intentionally omits a `Sealer.Lawful` instance because `Sodium.*` are opaque native bindings. -/
def sodiumHmacSealer {C : Type u} {E : Type v} (key : ByteArray) (codec : ByteCodec C E) :
    Sealer C SealedToken Unit (SealError E) where
  mint c _ :=
    let payload := codec.encode c
    ⟨payload, Sodium.hmacSha256 key (Sealer.macInput payload)⟩
  verify t :=
    if Sodium.constantTimeEq t.tag (Sodium.hmacSha256 key (Sealer.macInput t.payload)) then
      (codec.decode t.payload).mapError .badPayload
    else
      .error .badTag

/-- Native `libsodium` key-ring HMAC-SHA256 sealer wire-compatible with
`PolyFunServer.Seal.Sealer.hmacKeyRing`. Authenticates `(kid, payload)` via
`KeyedToken.macInput`, unconditionally evaluates `Sodium.hmacSha256` and `Sodium.constantTimeEq`
(falling back to `activeKey` on unknown `kid`) before branching on whether `kid` was found so
unknown `kid` verification is not dead-code-eliminated.
Intentionally omits a `Sealer.Lawful` instance because `Sodium.*` are opaque native bindings. -/
def sodiumKeyRingSealer {C : Type u} {E : Type v} (kr : KeyRing) (codec : ByteCodec C E) :
    Sealer C KeyedToken Unit (SealError E) where
  mint c _ :=
    let payload := codec.encode c
    let tag := Sodium.hmacSha256 kr.activeKey (KeyedToken.macInput kr.activeKid payload)
    ⟨kr.activeKid, payload, tag⟩
  verify t :=
    let macInput := KeyedToken.macInput t.kid t.payload
    let (found, key) := match kr.lookup t.kid with
      | some k => (true, k)
      | none => (false, kr.activeKey)
    let tagOk := Sodium.constantTimeEq t.tag (Sodium.hmacSha256 key macInput)
    if tagOk && found then
      (codec.decode t.payload).mapError .badPayload
    else
      .error .badTag

end PolyFunServer.Crypto
