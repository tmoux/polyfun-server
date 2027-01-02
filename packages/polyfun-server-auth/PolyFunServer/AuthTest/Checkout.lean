import LSpec
import PolyFunServer.Auth

/-!
# End-to-end checkout protocol test for `polyfun-server-auth`

Exercises the full stateless compilation pipeline on a checkout workflow:
* `login` (`.consume` from `.anon` to `.cart`)
* `viewCart` (`.borrow` at `.cart`)
* `addItem` (`.spawn` at `.cart`, non-consuming)
* `pay` (`.consume` from `.cart` to `.paid`)
* `receipt` (`.borrow` at `.paid`)

Checks session equivalence, replay rejection, borrow returning no token, tampered token
rejection, expiry rejection, wrong-state request rejection, spawn reuse, and proof
instantiations of `runSessionExcept_authBridge`, `compile_atMostOneAppCall`, and
`Safety.safeGhost_runIdealTrace`.
-/

namespace PolyFunServer.AuthTest.Checkout

open LSpec PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth

/-- Protocol states for the checkout workflow. -/
inductive CheckoutState : Type where
  /-- Unauthenticated visitor. -/
  | anon
  /-- Active shopping cart belonging to `user`. -/
  | cart (user : String) (items : List String)
  /-- Completed order belonging to `user` with total `total`. -/
  | paid (user : String) (total : Nat)
  deriving DecidableEq, Repr

/-- Encoding `CheckoutState` into a sum of products for `WireCodec`. -/
def CheckoutState.toWireSum : CheckoutState → Unit ⊕ (String × List String) ⊕ (String × Nat)
  | .anon => .inl ()
  | .cart u items => .inr (.inl (u, items))
  | .paid u total => .inr (.inr (u, total))

/-- Decoding `CheckoutState` from a sum of products. -/
def CheckoutState.ofWireSum : Unit ⊕ (String × List String) ⊕ (String × Nat) → CheckoutState
  | .inl () => .anon
  | .inr (.inl (u, items)) => .cart u items
  | .inr (.inr (u, total)) => .paid u total

instance : WireCodec CheckoutState :=
  WireCodec.ofRetraction CheckoutState.toWireSum CheckoutState.ofWireSum

instance : LawfulWireCodec CheckoutState :=
  LawfulWireCodec.ofRetraction CheckoutState.toWireSum CheckoutState.ofWireSum fun
    | .anon => rfl
    | .cart _ _ => rfl
    | .paid _ _ => rfl

/-- Requests available in each checkout state. -/
inductive CheckoutReq : CheckoutState → Type where
  /-- Log in as `user` (`.consume`). -/
  | login (user : String) : CheckoutReq .anon
  /-- Read the items in the cart (`.borrow`). -/
  | viewCart {u : String} {items : List String} : CheckoutReq (.cart u items)
  /-- Add an item to the cart without consuming the old cart token (`.spawn`). -/
  | addItem (item : String) {u : String} {items : List String} : CheckoutReq (.cart u items)
  /-- Pay for the cart, consuming the cart token (`.consume`). -/
  | pay {u : String} {items : List String} : CheckoutReq (.cart u items)
  /-- Read the receipt total (`.borrow`). -/
  | receipt {u : String} {total : Nat} : CheckoutReq (.paid u total)
  deriving DecidableEq, Repr

/-- Wire encoding of `CheckoutReq .anon`. -/
def encodeAnonReq : CheckoutReq .anon → String
  | .login u => u

/-- Wire decoding of `CheckoutReq .anon`. -/
def decodeAnonReq (u : String) : CheckoutReq .anon := .login u

instance : WireCodec (CheckoutReq .anon) :=
  WireCodec.ofRetraction encodeAnonReq decodeAnonReq

instance : LawfulWireCodec (CheckoutReq .anon) :=
  LawfulWireCodec.ofRetraction encodeAnonReq decodeAnonReq fun | .login _ => rfl

/-- Wire encoding of `CheckoutReq (.cart u items)`. -/
def encodeCartReq {u : String} {items : List String} :
    CheckoutReq (.cart u items) → Unit ⊕ String ⊕ Unit
  | .viewCart => .inl ()
  | .addItem item => .inr (.inl item)
  | .pay => .inr (.inr ())

/-- Wire decoding of `CheckoutReq (.cart u items)`. -/
def decodeCartReq {u : String} {items : List String} :
    Unit ⊕ String ⊕ Unit → CheckoutReq (.cart u items)
  | .inl () => .viewCart
  | .inr (.inl item) => .addItem item
  | .inr (.inr ()) => .pay

instance (u : String) (items : List String) : WireCodec (CheckoutReq (.cart u items)) :=
  WireCodec.ofRetraction encodeCartReq decodeCartReq

instance (u : String) (items : List String) : LawfulWireCodec (CheckoutReq (.cart u items)) :=
  LawfulWireCodec.ofRetraction encodeCartReq decodeCartReq fun
    | .viewCart => rfl
    | .addItem _ => rfl
    | .pay => rfl

/-- Wire encoding of `CheckoutReq (.paid u total)`. -/
def encodePaidReq {u : String} {total : Nat} : CheckoutReq (.paid u total) → Unit
  | .receipt => ()

/-- Wire decoding of `CheckoutReq (.paid u total)`. -/
def decodePaidReq {u : String} {total : Nat} (_ : Unit) : CheckoutReq (.paid u total) :=
  .receipt

instance (u : String) (total : Nat) : WireCodec (CheckoutReq (.paid u total)) :=
  WireCodec.ofRetraction encodePaidReq decodePaidReq

instance (u : String) (total : Nat) : LawfulWireCodec (CheckoutReq (.paid u total)) :=
  LawfulWireCodec.ofRetraction encodePaidReq decodePaidReq fun | .receipt => rfl

instance (s : CheckoutState) : WireCodec (CheckoutReq s) := by
  cases s with
  | anon => exact inferInstance
  | cart u items => exact inferInstance
  | paid u total => exact inferInstance

instance (s : CheckoutState) : LawfulWireCodec (CheckoutReq s) := by
  cases s with
  | anon => exact inferInstance
  | cart u items => exact inferInstance
  | paid u total => exact inferInstance

/-- Response type for each checkout request. -/
@[reducible] def checkoutResp : (s : CheckoutState) → CheckoutReq s → Type
  | .anon, .login _ => String
  | .cart _ _, .viewCart => List String
  | .cart _ _, .addItem _ => Nat
  | .cart _ _, .pay => Nat
  | .paid _ _, .receipt => Nat

instance (s : CheckoutState) (r : CheckoutReq s) : WireCodec (checkoutResp s r) := by
  cases r with
  | login _ => exact inferInstanceAs (WireCodec String)
  | viewCart => exact inferInstanceAs (WireCodec (List String))
  | addItem _ => exact inferInstanceAs (WireCodec Nat)
  | pay => exact inferInstanceAs (WireCodec Nat)
  | receipt => exact inferInstanceAs (WireCodec Nat)

instance (s : CheckoutState) (r : CheckoutReq s) : LawfulWireCodec (checkoutResp s r) := by
  cases r with
  | login _ => exact inferInstanceAs (LawfulWireCodec String)
  | viewCart => exact inferInstanceAs (LawfulWireCodec (List String))
  | addItem _ => exact inferInstanceAs (LawfulWireCodec Nat)
  | pay => exact inferInstanceAs (LawfulWireCodec Nat)
  | receipt => exact inferInstanceAs (LawfulWireCodec Nat)

/-- The checkout session protocol. -/
abbrev checkoutProtocol : Protocol CheckoutState where
  init := .anon
  toIPFunctor := {
    A := CheckoutReq
    B := checkoutResp
    src := fun
      | .anon, .login u, _ => .cart u []
      | .cart u items, .viewCart, _ => .cart u items
      | .cart u items, .addItem item, _ => .cart u (items ++ [item])
      | .cart u items, .pay, _ => .paid u (items.length * 10)
      | .paid u total, .receipt, _ => .paid u total
  }
  usage := fun
    | .anon, .login _ => .consume
    | .cart _ _, .viewCart => .borrow
    | .cart _ _, .addItem _ => .spawn
    | .cart _ _, .pay => .consume
    | .paid _ _, .receipt => .borrow
  next_eq_of_borrow := by
    intro s r resp hu
    cases r <;> simp_all [OpenProtocol.next]

/-- Application server implementing the checkout protocol. -/
def checkoutServer : checkoutProtocol.Server Id where
  toFun
    | ⟨.anon, .login u⟩ => pure s!"hello {u}"
    | ⟨.cart _ items, .viewCart⟩ => pure items
    | ⟨.cart _ items, .addItem _⟩ => pure (items.length + 1)
    | ⟨.cart _ items, .pay⟩ => pure (items.length * 10)
    | ⟨.paid _ total, .receipt⟩ => pure total

/-- Codec encoding requests and responses as JSON through `WireCodec`. -/
abbrev checkoutCodec : ProtocolCodec checkoutProtocol Lean.Json Lean.Json DecodeError :=
  ProtocolCodec.json checkoutProtocol

/-- Token sealer using pure-Lean HMAC-SHA256 over JSON-encoded claims. -/
def checkoutSealer :
    Sealer (TokenClaims CheckoutState Nat Nat) SealedToken Unit (SealError DecodeError) :=
  Sealer.hmac "checkout-secret".toUTF8 (ByteCodec.json (TokenClaims CheckoutState Nat Nat))

/-- Auth configuration issuing tokens valid for 60 time units. -/
def checkoutCfg : TokenPolicy CheckoutState Nat :=
  TokenPolicy.ofTtl fun _ ↦ some 60

/-- A full client session: login → addItem → viewCart → addItem → pay → receipt. -/
def checkoutClient : Session checkoutProtocol .anon (List String × Nat) :=
  IPFunctor.IFreeM.liftBind (.login "alice") fun _ ↦
    IPFunctor.IFreeM.liftBind (.addItem "book") fun _ ↦
      IPFunctor.IFreeM.liftBind .viewCart fun items ↦
        IPFunctor.IFreeM.liftBind (.addItem "pen") fun _ ↦
          IPFunctor.IFreeM.liftBind .pay fun _ ↦
            IPFunctor.IFreeM.liftBind .receipt fun total ↦
              IPFunctor.IFreeM.pure (items, total)

/-- Helper running a single wire envelope against `checkoutCfg` at time `now`. -/
def callWire (now : Nat) (env : TokenEnvelope SealedToken Lean.Json) (st : RefNullifierState) :
    Except (AuthError (SealError DecodeError) DecodeError) (TokenReply SealedToken Lean.Json) ×
      RefNullifierState :=
  Id.run <| ((compile checkoutCfg checkoutCodec).wrap
    (refBackend checkoutServer (pure now) checkoutSealer (fun _ ↦ ())) env).run st

/-- Helper running the full client session remotely through `authBridge`. -/
def remoteResult :
    Except (ProtocolClientError (SealError DecodeError) DecodeError)
      (Σ _ : CheckoutState, List String × Nat) :=
  Prod.fst <| Id.run <|
    (ISession.runExcept
      ((authBridge checkoutCfg checkoutCodec).link
        (refBackend checkoutServer (pure 100) checkoutSealer (fun _ ↦ ())))
      checkoutClient).run (none, {})

private def loginAndCart (now : Nat := 100) : Option (SealedToken × RefNullifierState) :=
  let loginEnv : TokenEnvelope SealedToken Lean.Json :=
    ⟨none, checkoutCodec.encodeReq .anon (.login "alice")⟩
  let (r1, st1) := callWire now loginEnv {}
  match r1 with
  | .ok ⟨_, some cartTok⟩ => some (cartTok, st1)
  | _ => none

private def checkoutCoreSpec : Spec :=
  describe "Session equivalence, replay, borrow, tamper, and expiry" do
    it "matches local ISession.run result" do
      expect (match remoteResult, Id.run (ISession.run checkoutServer checkoutClient) with
        | .ok ⟨s₁, v₁⟩, ⟨s₂, v₂⟩ => s₁ == s₂ && v₁ == v₂
        | _, _ => false)
    it "rejects replayed pay with .replayed and returns none on borrow" do
      match loginAndCart with
      | none => fail "login failed"
      | some (cartTok, st1) =>
        let payEnv : TokenEnvelope SealedToken Lean.Json :=
          ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .pay⟩
        let (r2, st2) := callWire 105 payEnv st1
        let (r3, _) := callWire 106 payEnv st2
        expect ((r2 matches .ok _) && (r3 matches .error .replayed))
        let viewEnv : TokenEnvelope SealedToken Lean.Json :=
          ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .viewCart⟩
        let (rv, _) := callWire 105 viewEnv st1
        expect (rv matches .ok ⟨_, none⟩)
    it "rejects tampered, expired, and missing-token wrong-state requests" do
      match loginAndCart with
      | none => fail "login failed"
      | some (cartTok, st1) =>
        let badTok : SealedToken := { cartTok with payload := "tampered".toUTF8 }
        let badEnv : TokenEnvelope SealedToken Lean.Json :=
          ⟨some badTok, checkoutCodec.encodeReq (.cart "alice" []) .viewCart⟩
        expect ((callWire 105 badEnv st1).1 matches .error (.badToken .badTag))
        let expEnv : TokenEnvelope SealedToken Lean.Json :=
          ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .viewCart⟩
        expect ((callWire 160 expEnv st1).1 matches .error .expired)
        let payEnv : TokenEnvelope SealedToken Lean.Json :=
          ⟨none, checkoutCodec.encodeReq (.cart "alice" []) .pay⟩
        expect ((callWire 100 payEnv {}).1 matches .error (.requestError _))

private def checkoutLifecycleSpec : Spec :=
  describe "Spawn reuse and borrow/spawn revocation checks" do
    it "allows repeated spawn calls with the same cart token" do
      match loginAndCart with
      | none => fail "login failed"
      | some (cartTok, st1) =>
        let addEnv1 : TokenEnvelope SealedToken Lean.Json :=
          ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) (.addItem "book")⟩
        let addEnv2 : TokenEnvelope SealedToken Lean.Json :=
          ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) (.addItem "pen")⟩
        let (r2, st2) := callWire 105 addEnv1 st1
        let (r3, _) := callWire 106 addEnv2 st2
        expect ((r2 matches .ok ⟨_, some _⟩) && (r3 matches .ok ⟨_, some _⟩))
    it "enforces checkRevocationOnBorrow for borrow and spawn after consume" do
      match loginAndCart with
      | none => fail "login failed"
      | some (cartTok, st1) =>
        let payEnv : TokenEnvelope SealedToken Lean.Json :=
          ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .pay⟩
        let (r2, st2) := callWire 105 payEnv st1
        let viewEnv : TokenEnvelope SealedToken Lean.Json :=
          ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .viewCart⟩
        let spawnEnv : TokenEnvelope SealedToken Lean.Json :=
          ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) (.addItem "post-pay")⟩
        let (rBorrowStrict, _) := callWire 106 viewEnv st2
        let (rSpawnStrict, _) := callWire 106 spawnEnv st2
        let looseCfg : TokenPolicy CheckoutState Nat :=
          TokenPolicy.ofTtl (fun _ ↦ some 60) (checkRevocationOnBorrow := false)
        let runLoose (env : TokenEnvelope SealedToken Lean.Json) :=
          (Id.run <| ((compile looseCfg checkoutCodec).wrap
            (refBackend checkoutServer (pure 106) checkoutSealer (fun _ ↦ ())) env).run st2).1
        expect ((r2 matches .ok _) && (rBorrowStrict matches .error .replayed) &&
          (rSpawnStrict matches .error .replayed) &&
          (runLoose viewEnv matches .ok _) && (runLoose spawnEnv matches .ok _))

/-- `LSpec` suite for the checkout protocol. -/
def spec : Spec :=
  describe "Checkout" do
    checkoutCoreSpec
    checkoutLifecycleSpec

-- Proof instantiation: round-trip correctness for any lawful sealer on `checkoutProtocol`.
example {Tok Seed TokErr : Type}
    (B : Sealer (TokenClaims CheckoutState Nat Nat) Tok Seed TokErr) [B.Lawful]
    (seed : Nat → Seed) (now : Nat) :
    Prod.fst <$> (ISession.runExcept
        ((authBridge checkoutCfg checkoutCodec).link
          (refBackend checkoutServer (pure now) B seed))
        checkoutClient).run (none, {}) =
      Except.ok <$> ISession.run checkoutServer checkoutClient :=
  runSessionExcept_authBridge checkoutServer checkoutCfg checkoutCodec B seed now
    (fun _ e he ↦ by
      simp only [checkoutCfg, TokenPolicy.ofTtl_expiry, Option.map_some, Option.some.injEq] at he
      omega)
    checkoutClient

-- Proof instantiation: at most one application call per wire request.
example :
    (compile (Id := Nat) (Tok := SealedToken) (TokErr := SealError DecodeError)
      checkoutCfg checkoutCodec).WithinCharge Compile.appCallCharge (fun _ ↦ 1) :=
  compile_atMostOneAppCall checkoutCfg checkoutCodec

-- Proof instantiation: ideal-world safety across any sequence of envelopes.
example (oracle : Safety.IdealOracle checkoutProtocol Nat Nat SealedToken (SealError DecodeError))
    (envs : List (TokenEnvelope SealedToken Lean.Json)) :
    Safety.SafeGhost checkoutCfg.checkRevocationOnBorrow
      (Safety.runIdealTrace checkoutCfg checkoutCodec oracle envs {}) :=
  Safety.safeGhost_runIdealTrace checkoutCfg checkoutCodec oracle envs

/-- Minimal `.borrow`-only protocol exercising `compileVerifier` and zero-charge bounds. -/
abbrev readOnlyProto : Protocol PUnit where
  init := PUnit.unit
  toIPFunctor := { A := fun _ ↦ String, B := fun _ _ ↦ String, src := fun _ _ _ ↦ PUnit.unit }
  usage _ _ := .borrow
  next_eq_of_borrow _ _ _ _ := rfl

theorem readOnlyProto_allBorrow : readOnlyProto.AllBorrow := fun _ _ ↦ rfl

abbrev readOnlyCodec : ProtocolCodec readOnlyProto String String String where
  encodeReq _ r := r
  decodeReq _ s := .ok s
  encodeResp _ _ b := b
  decodeResp _ _ s := .ok s

example (cfg : TokenPolicy PUnit Nat) :
    (compile (Id := Nat) (Tok := SealedToken) (TokErr := SealError DecodeError)
      cfg readOnlyCodec).WithinCharge Compile.issueCallCharge (fun _ ↦ 0) :=
  compile_noIssue_of_allBorrow readOnlyProto_allBorrow cfg readOnlyCodec

example (cfg : TokenPolicy PUnit Nat) :
    (compile (Id := Nat) (Tok := SealedToken) (TokErr := SealError DecodeError)
      cfg readOnlyCodec).WithinCharge Compile.burnCallCharge (fun _ ↦ 0) :=
  compile_noBurn_of_allBorrow readOnlyProto_allBorrow cfg readOnlyCodec

example (cfg : TokenPolicy PUnit Nat) :
    (compileVerifier (Id := Nat) (Tok := SealedToken) (TokErr := SealError DecodeError)
      readOnlyProto_allBorrow cfg readOnlyCodec).WithinCharge
      Compile.verifierAppCallCharge (fun _ ↦ 1) :=
  compileVerifier_atMostOneAppCall readOnlyProto_allBorrow cfg readOnlyCodec

example (cfg : TokenPolicy PUnit Nat)
    (app : Handler Id (readOnlyProto.toIPFunctor.sigmaPFunctor.withContext
      (Option (TokenClaims PUnit Nat Nat))))
    (vInfra : VerifierInfra Id PUnit Nat Nat SealedToken (SealError DecodeError))
    (fullInfra : AuthInfra Id PUnit Nat Nat SealedToken (SealError DecodeError))
    (hClock : fullInfra.clock PUnit.unit = vInfra.clock PUnit.unit)
    (hCheck : ∀ id, fullInfra.nullifier (.check id) = vInfra.nullifierCheck id)
    (hVerify : ∀ tok, fullInfra.verify tok = vInfra.verify tok)
    (env : TokenEnvelope SealedToken String) :
    (compileVerifier readOnlyProto_allBorrow cfg readOnlyCodec).wrap (vInfra.withApp app) env =
      (compile cfg readOnlyCodec).wrap (fullInfra.withApp app) env :=
  compileVerifier_wrap_eq readOnlyProto_allBorrow cfg readOnlyCodec app vInfra fullInfra
    hClock hCheck hVerify env

-- Typecheck relocated concurrentRef / VerifierInfra.concurrentRef in pure Auth package.
def makeConcurrentBackends (store : Std.Mutex RefNullifierState)
    (B : Sealer (TokenClaims CheckoutState Nat Nat) SealedToken Unit (SealError DecodeError)) :
    AuthInfra IO CheckoutState Nat Nat SealedToken (SealError DecodeError) ×
      VerifierInfra IO CheckoutState Nat Nat SealedToken (SealError DecodeError) :=
  (AuthInfra.concurrentRef store (pure 10) B (fun _ ↦ ()),
   VerifierInfra.concurrentRef store (pure 10) B)

end PolyFunServer.AuthTest.Checkout
