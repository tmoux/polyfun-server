import LSpec
import PolyFunServer.Auth.Reference
import PolyFunServer.AuthTest.Checkout

/-!
# Concurrency contention tests for `PolyFunServer.Auth`

Exercises `AuthInfra.concurrentRef`, `VerifierInfra.concurrentRef`, and `mkConcurrentRefBackend`
through the compiled stateless server under concurrent `IO.asTask` calls sharing a `Std.Mutex`.
-/

namespace PolyFunServer.AuthTest.Concurrency

open LSpec PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth
open PolyFunServer.AuthTest.Checkout

private def testSealer :
    Sealer (TokenClaims Unit Nat Nat) SealedToken Unit (SealError DecodeError) :=
  Sealer.hmac "concurrency-secret".toUTF8 (ByteCodec.json (TokenClaims Unit Nat Nat))

private def burnRaceSpec : Spec :=
  describe "Nullifier burn contention" do
    it "allows exactly one of 16 concurrent burns on the same token id" do
      let store ← Std.Mutex.new ({} : RefNullifierState)
      let infra := AuthInfra.concurrentRef store (pure 10) testSealer (fun _ ↦ ())
      let tasks ← (List.range 16).mapM fun _ ↦
        (IO.asTask (infra.nullifier (.burn 42 none)) :
          IO (Task (Except IO.Error NullifierStatus)))
      let mut freshCount := 0
      let mut spentCount := 0
      for t in tasks do
        match ← IO.wait t with
        | .ok .fresh => freshCount := freshCount + 1
        | .ok .spent => spentCount := spentCount + 1
        | .error e => fail s!"unexpected task failure: {e}"
      shouldBe freshCount 1
      shouldBe spentCount 15

private def issueAndVerifierSpec : Spec :=
  describe "Issue uniqueness and verifier consistency" do
    it "mints distinct revocation ids across 16 concurrent issue calls" do
      let store ← Std.Mutex.new ({} : RefNullifierState)
      let infra := AuthInfra.concurrentRef store (pure 10) testSealer (fun _ ↦ ())
      let tasks ← (List.range 16).mapM fun _ ↦
        (IO.asTask (infra.issue ((), some 99)) : IO (Task (Except IO.Error SealedToken)))
      let mut ids : List Nat := []
      for t in tasks do
        match ← IO.wait t with
        | .ok tok =>
          match ← infra.verify tok with
          | .ok claims => ids := claims.id :: ids
          | .error e => fail s!"verify failed: {repr e}"
        | .error e => fail s!"unexpected task failure: {e}"
      shouldBe ids.length 16
      shouldBe ids.eraseDups.length 16
    it "observes burned ids via VerifierInfra.concurrentRef" do
      let store ← Std.Mutex.new ({} : RefNullifierState)
      let full := AuthInfra.concurrentRef store (pure 10) testSealer (fun _ ↦ ())
      let ver := VerifierInfra.concurrentRef store (pure 10) testSealer
      let before ← ver.nullifierCheck 7
      let burnRes ← full.nullifier (.burn 7 none)
      let checks ← (List.range 8).mapM fun _ ↦
        (IO.asTask (ver.nullifierCheck 7) : IO (Task (Except IO.Error NullifierStatus)))
      shouldBe before .fresh
      shouldBe burnRes .fresh
      for t in checks do
        match ← IO.wait t with
        | .ok st => shouldBe st .spent
        | .error e => fail s!"unexpected task failure: {e}"

private abbrev CompiledPayRes :=
  Except (AuthError (SealError DecodeError) DecodeError) (TokenReply SealedToken Lean.Json)

private def compiledPayRaceSpec : Spec :=
  describe "Compiled server consume contention" do
    it "accepts exactly one of 16 concurrent pay requests for the same cart token" do
      let ioSrv : checkoutProtocol.Server IO := ⟨fun req ↦ pure (checkoutServer.toFun req)⟩
      let backend ← mkConcurrentRefBackend ioSrv (pure 100) checkoutSealer (fun _ ↦ ())
      let wire := (compile checkoutCfg checkoutCodec).wrap backend
      let loginEnv : TokenEnvelope SealedToken Lean.Json :=
        ⟨none, checkoutCodec.encodeReq .anon (.login "alice")⟩
      match ← wire loginEnv with
      | .ok ⟨_, some cartTok⟩ =>
        let payEnv : TokenEnvelope SealedToken Lean.Json :=
          ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .pay⟩
        let tasks ← (List.range 16).mapM fun _ ↦
          (IO.asTask (wire payEnv) : IO (Task (Except IO.Error CompiledPayRes)))
        let mut okCount := 0
        let mut replayCount := 0
        for t in tasks do
          match ← IO.wait t with
          | .ok (.ok _) => okCount := okCount + 1
          | .ok (.error .replayed) => replayCount := replayCount + 1
          | .ok (.error e) => fail s!"unexpected auth error: {repr e}"
          | .error e => fail s!"unexpected task failure: {e}"
        shouldBe okCount 1
        shouldBe replayCount 15
      | .ok ⟨_, none⟩ => fail "login returned no cart token"
      | .error _ => fail "login returned auth error"

/-- `LSpec` concurrency suite for `PolyFunServer.Auth`. -/
def spec : Spec :=
  describe "Auth Concurrency" do
    burnRaceSpec
    issueAndVerifierSpec
    compiledPayRaceSpec

end PolyFunServer.AuthTest.Concurrency
