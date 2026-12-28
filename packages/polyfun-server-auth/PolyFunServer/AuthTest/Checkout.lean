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
instantiations of `runRemote_compile`, `compile_atMostOneAppCall`, and `ideal_run_safe`.
-/

namespace PolyFunServer.AuthTest.Checkout

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal PolyFunServer.Auth

set_option linter.hashCommand false

/-- Protocol states for the checkout workflow. -/
inductive CheckoutState : Type where
  /-- Unauthenticated visitor. -/
  | anon
  /-- Active shopping cart belonging to `user`. -/
  | cart (user : String) (items : List String)
  /-- Completed order belonging to `user` with total `total`. -/
  | paid (user : String) (total : Nat)
  deriving DecidableEq, Repr

/-- Encoding `CheckoutState` into a sum of products for `HasSchema`. -/
def CheckoutState.toWireSum : CheckoutState → Unit ⊕ (String × List String) ⊕ (String × Nat)
  | .anon => .inl ()
  | .cart u items => .inr (.inl (u, items))
  | .paid u total => .inr (.inr (u, total))

/-- Decoding `CheckoutState` from a sum of products. -/
def CheckoutState.ofWireSum : Unit ⊕ (String × List String) ⊕ (String × Nat) → CheckoutState
  | .inl () => .anon
  | .inr (.inl (u, items)) => .cart u items
  | .inr (.inr (u, total)) => .paid u total

instance : HasSchema CheckoutState :=
  HasSchema.ofRetraction CheckoutState.toWireSum CheckoutState.ofWireSum

instance : LawfulHasSchema CheckoutState :=
  LawfulHasSchema.ofRetraction CheckoutState.toWireSum CheckoutState.ofWireSum fun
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

instance : HasSchema (CheckoutReq .anon) :=
  HasSchema.ofRetraction encodeAnonReq decodeAnonReq

instance : LawfulHasSchema (CheckoutReq .anon) :=
  LawfulHasSchema.ofRetraction encodeAnonReq decodeAnonReq fun | .login _ => rfl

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

instance (u : String) (items : List String) : HasSchema (CheckoutReq (.cart u items)) :=
  HasSchema.ofRetraction encodeCartReq decodeCartReq

instance (u : String) (items : List String) : LawfulHasSchema (CheckoutReq (.cart u items)) :=
  LawfulHasSchema.ofRetraction encodeCartReq decodeCartReq fun
    | .viewCart => rfl
    | .addItem _ => rfl
    | .pay => rfl

/-- Wire encoding of `CheckoutReq (.paid u total)`. -/
def encodePaidReq {u : String} {total : Nat} : CheckoutReq (.paid u total) → Unit
  | .receipt => ()

/-- Wire decoding of `CheckoutReq (.paid u total)`. -/
def decodePaidReq {u : String} {total : Nat} (_ : Unit) : CheckoutReq (.paid u total) :=
  .receipt

instance (u : String) (total : Nat) : HasSchema (CheckoutReq (.paid u total)) :=
  HasSchema.ofRetraction encodePaidReq decodePaidReq

instance (u : String) (total : Nat) : LawfulHasSchema (CheckoutReq (.paid u total)) :=
  LawfulHasSchema.ofRetraction encodePaidReq decodePaidReq fun | .receipt => rfl

instance (s : CheckoutState) : HasSchema (CheckoutReq s) := by
  cases s with
  | anon => exact inferInstance
  | cart u items => exact inferInstance
  | paid u total => exact inferInstance

instance (s : CheckoutState) : LawfulHasSchema (CheckoutReq s) := by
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

instance (s : CheckoutState) (r : CheckoutReq s) : HasSchema (checkoutResp s r) := by
  cases r with
  | login _ => exact inferInstanceAs (HasSchema String)
  | viewCart => exact inferInstanceAs (HasSchema (List String))
  | addItem _ => exact inferInstanceAs (HasSchema Nat)
  | pay => exact inferInstanceAs (HasSchema Nat)
  | receipt => exact inferInstanceAs (HasSchema Nat)

instance (s : CheckoutState) (r : CheckoutReq s) : LawfulHasSchema (checkoutResp s r) := by
  cases r with
  | login _ => exact inferInstanceAs (LawfulHasSchema String)
  | viewCart => exact inferInstanceAs (LawfulHasSchema (List String))
  | addItem _ => exact inferInstanceAs (LawfulHasSchema Nat)
  | pay => exact inferInstanceAs (LawfulHasSchema Nat)
  | receipt => exact inferInstanceAs (LawfulHasSchema Nat)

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
  borrow_stays := by
    intro s r resp hu
    cases r <;> simp_all

/-- Application server implementing the checkout protocol. -/
def checkoutServer : checkoutProtocol.Server Id where
  toFun
    | ⟨.anon, .login u⟩ => pure s!"hello {u}"
    | ⟨.cart _ items, .viewCart⟩ => pure items
    | ⟨.cart _ items, .addItem _⟩ => pure (items.length + 1)
    | ⟨.cart _ items, .pay⟩ => pure (items.length * 10)
    | ⟨.paid _ total, .receipt⟩ => pure total

/-- Codec encoding requests and responses as JSON through `HasSchema`. -/
abbrev checkoutCodec : ProtocolCodec checkoutProtocol Lean.Json Lean.Json DecodeError :=
  ProtocolCodec.json checkoutProtocol

/-- Token sealer using pure-Lean HMAC-SHA256 over JSON-encoded claims. -/
def checkoutSealer :
    Sealer (TokenClaims CheckoutState Nat Nat) SealedToken Unit (SealError DecodeError) :=
  Sealer.hmac "checkout-secret".toUTF8 (ByteCodec.json (TokenClaims CheckoutState Nat Nat))

/-- Auth configuration issuing tokens valid for 60 time units. -/
def checkoutCfg : AuthConfig CheckoutState Nat :=
  AuthConfig.ofTtl fun _ ↦ some 60

/-- A full client session: login → addItem → viewCart → addItem → pay → receipt. -/
def checkoutClient : Client checkoutProtocol .anon (List String × Nat) :=
  IPFunctor.IFreeM.liftBind (.login "alice") fun _ ↦
    IPFunctor.IFreeM.liftBind (.addItem "book") fun _ ↦
      IPFunctor.IFreeM.liftBind .viewCart fun items ↦
        IPFunctor.IFreeM.liftBind (.addItem "pen") fun _ ↦
          IPFunctor.IFreeM.liftBind .pay fun _ ↦
            IPFunctor.IFreeM.liftBind .receipt fun total ↦
              IPFunctor.IFreeM.pure (items, total)

/-- Helper running a single wire envelope against `checkoutCfg` at time `now`. -/
def callWire (now : Nat) (env : Envelope SealedToken Lean.Json) (st : RefStore) :
    Except (AuthError (SealError DecodeError) DecodeError) (Accepted SealedToken Lean.Json) ×
      RefStore :=
  Id.run <| ((compile checkoutCfg checkoutCodec).apply
    (refBackend checkoutServer (pure now) checkoutSealer (fun _ ↦ ())) env).run st

/-- Helper running the full client session remotely through `authAdapter`. -/
def remoteResult :
    Except (RemoteError (SealError DecodeError) DecodeError)
      (Σ _ : CheckoutState, List String × Nat) :=
  Prod.fst <| Id.run <|
    (runSessionExcept
      ((authAdapter checkoutCfg checkoutCodec).link
        (refBackend checkoutServer (pure 100) checkoutSealer (fun _ ↦ ())))
      checkoutClient).run (none, {})

-- 1. Remote run matches local `runSession` result.
#guard
  match remoteResult, Id.run (runSession checkoutServer checkoutClient) with
  | .ok ⟨s₁, v₁⟩, ⟨s₂, v₂⟩ => s₁ == s₂ && v₁ == v₂
  | _, _ => false

-- 2. Replaying `pay` with the same cart token returns `.error .replayed`.
#guard
  let loginEnv : Envelope SealedToken Lean.Json :=
    ⟨none, checkoutCodec.encodeReq .anon (.login "alice")⟩
  let (r1, st1) := callWire 100 loginEnv {}
  match r1 with
  | .ok ⟨_, some cartTok⟩ =>
    let payEnv : Envelope SealedToken Lean.Json :=
      ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .pay⟩
    let (r2, st2) := callWire 105 payEnv st1
    let (r3, _) := callWire 106 payEnv st2
    (r2 matches .ok _) && (r3 matches .error .replayed)
  | _ => false

-- 3. Calling `viewCart` (`.borrow`) succeeds and returns `newToken = none`.
#guard
  let loginEnv : Envelope SealedToken Lean.Json :=
    ⟨none, checkoutCodec.encodeReq .anon (.login "alice")⟩
  let (r1, st1) := callWire 100 loginEnv {}
  match r1 with
  | .ok ⟨_, some cartTok⟩ =>
    let viewEnv : Envelope SealedToken Lean.Json :=
      ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .viewCart⟩
    let (r2, _) := callWire 105 viewEnv st1
    match r2 with
    | .ok ⟨_, none⟩ => true
    | _ => false
  | _ => false

-- 4. A tampered token returns `.error (.badToken .badTag)`.
#guard
  let loginEnv : Envelope SealedToken Lean.Json :=
    ⟨none, checkoutCodec.encodeReq .anon (.login "alice")⟩
  let (r1, st1) := callWire 100 loginEnv {}
  match r1 with
  | .ok ⟨_, some cartTok⟩ =>
    let badTok : SealedToken := { cartTok with payload := "tampered".toUTF8 }
    let viewEnv : Envelope SealedToken Lean.Json :=
      ⟨some badTok, checkoutCodec.encodeReq (.cart "alice" []) .viewCart⟩
    let (r2, _) := callWire 105 viewEnv st1
    (r2 matches .error (.badToken .badTag))
  | _ => false

-- 5. Presenting a token at `now ≥ exp` (issued at 100, ttl 60 → exp 160) returns `.error .expired`.
#guard
  let loginEnv : Envelope SealedToken Lean.Json :=
    ⟨none, checkoutCodec.encodeReq .anon (.login "alice")⟩
  let (r1, st1) := callWire 100 loginEnv {}
  match r1 with
  | .ok ⟨_, some cartTok⟩ =>
    let viewEnv : Envelope SealedToken Lean.Json :=
      ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .viewCart⟩
    let (r2, _) := callWire 160 viewEnv st1
    (r2 matches .error .expired)
  | _ => false

-- 6. Sending a `pay` body with `token := none` (expected `.anon` request) returns `.badRequest`.
#guard
  let payEnv : Envelope SealedToken Lean.Json :=
    ⟨none, checkoutCodec.encodeReq (.cart "alice" []) .pay⟩
  let (r, _) := callWire 100 payEnv {}
  r matches .error (.badRequest _)

-- 7. Calling `addItem` (`.spawn`) twice with the same cart token succeeds both times.
#guard
  let loginEnv : Envelope SealedToken Lean.Json :=
    ⟨none, checkoutCodec.encodeReq .anon (.login "alice")⟩
  let (r1, st1) := callWire 100 loginEnv {}
  match r1 with
  | .ok ⟨_, some cartTok⟩ =>
    let addEnv1 : Envelope SealedToken Lean.Json :=
      ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) (.addItem "book")⟩
    let addEnv2 : Envelope SealedToken Lean.Json :=
      ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) (.addItem "pen")⟩
    let (r2, st2) := callWire 105 addEnv1 st1
    let (r3, _) := callWire 106 addEnv2 st2
    (r2 matches .ok ⟨_, some _⟩) && (r3 matches .ok ⟨_, some _⟩)
  | _ => false

-- 8. After `pay` (`.consume`), both `.borrow` (`viewCart`) and `.spawn` (`addItem`) with the
--    consumed cart token are rejected with `.replayed` when `checkRevocationOnBorrow = true`,
--    and allowed when `false`.
#guard
  let loginEnv : Envelope SealedToken Lean.Json :=
    ⟨none, checkoutCodec.encodeReq .anon (.login "alice")⟩
  let (r1, st1) := callWire 100 loginEnv {}
  match r1 with
  | .ok ⟨_, some cartTok⟩ =>
    let payEnv : Envelope SealedToken Lean.Json :=
      ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .pay⟩
    let (r2, st2) := callWire 105 payEnv st1
    let viewEnv : Envelope SealedToken Lean.Json :=
      ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) .viewCart⟩
    let spawnEnv : Envelope SealedToken Lean.Json :=
      ⟨some cartTok, checkoutCodec.encodeReq (.cart "alice" []) (.addItem "post-pay")⟩
    let (rBorrowStrict, _) := callWire 106 viewEnv st2
    let (rSpawnStrict, _) := callWire 106 spawnEnv st2
    let looseCfg : AuthConfig CheckoutState Nat :=
      AuthConfig.ofTtl (fun _ ↦ some 60) (checkRevocationOnBorrow := false)
    let (rBorrowLoose, _) :=
      Id.run <| ((compile looseCfg checkoutCodec).apply
        (refBackend checkoutServer (pure 106) checkoutSealer (fun _ ↦ ())) viewEnv).run st2
    let (rSpawnLoose, _) :=
      Id.run <| ((compile looseCfg checkoutCodec).apply
        (refBackend checkoutServer (pure 106) checkoutSealer (fun _ ↦ ())) spawnEnv).run st2
    (r2 matches .ok _) && (rBorrowStrict matches .error .replayed) &&
      (rSpawnStrict matches .error .replayed) &&
      (rBorrowLoose matches .ok _) && (rSpawnLoose matches .ok _)
  | _ => false

-- Proof instantiation: round-trip correctness for any lawful sealer on `checkoutProtocol`.
example {Tok Seed TokErr : Type}
    (B : Sealer (TokenClaims CheckoutState Nat Nat) Tok Seed TokErr) [B.Lawful]
    (seed : Nat → Seed) (now : Nat) :
    Prod.fst <$> (runSessionExcept
        ((authAdapter checkoutCfg checkoutCodec).link
          (refBackend checkoutServer (pure now) B seed))
        checkoutClient).run (none, {}) =
      Except.ok <$> runSession checkoutServer checkoutClient :=
  runRemote_compile checkoutServer checkoutCfg checkoutCodec B seed now
    (fun _ e he ↦ by
      simp only [checkoutCfg, AuthConfig.ofTtl_expiry, Option.map_some, Option.some.injEq] at he
      omega)
    checkoutClient

-- Proof instantiation: at most one application call per wire request.
example :
    (compile (Id := Nat) (Tok := SealedToken) (TokErr := SealError DecodeError)
      checkoutCfg checkoutCodec).WithinCharge appCallCharge (fun _ ↦ 1) :=
  compile_atMostOneAppCall checkoutCfg checkoutCodec

-- Proof instantiation: ideal-world safety across any sequence of envelopes.
example (oracle : IdealOracle checkoutProtocol Nat Nat SealedToken (SealError DecodeError))
    (envs : List (Envelope SealedToken Lean.Json)) :
    SafeGhost checkoutCfg.checkRevocationOnBorrow
      (runIdealTrace checkoutCfg checkoutCodec oracle envs {}) :=
  ideal_run_safe checkoutCfg checkoutCodec oracle envs

/-- Minimal `.borrow`-only protocol exercising `compileVerifier` and zero-charge bounds. -/
abbrev readOnlyProto : Protocol PUnit where
  init := PUnit.unit
  toIPFunctor := { A := fun _ ↦ String, B := fun _ _ ↦ String, src := fun _ _ _ ↦ PUnit.unit }
  usage _ _ := .borrow
  borrow_stays _ _ _ _ := rfl

theorem readOnlyProto_allBorrow : readOnlyProto.AllBorrow := fun _ _ ↦ rfl

abbrev readOnlyCodec : ProtocolCodec readOnlyProto String String String where
  encodeReq _ r := r
  decodeReq _ s := .ok s
  encodeResp _ _ b := b
  decodeResp _ _ s := .ok s

example (cfg : AuthConfig PUnit Nat) :
    (compile (Id := Nat) (Tok := SealedToken) (TokErr := SealError DecodeError)
      cfg readOnlyCodec).WithinCharge issueCallCharge (fun _ ↦ 0) :=
  compile_noIssue_of_allBorrow readOnlyProto_allBorrow cfg readOnlyCodec

example (cfg : AuthConfig PUnit Nat) :
    (compile (Id := Nat) (Tok := SealedToken) (TokErr := SealError DecodeError)
      cfg readOnlyCodec).WithinCharge burnCallCharge (fun _ ↦ 0) :=
  compile_noBurn_of_allBorrow readOnlyProto_allBorrow cfg readOnlyCodec

example (cfg : AuthConfig PUnit Nat) :
    (compileVerifier (Id := Nat) (Tok := SealedToken) (TokErr := SealError DecodeError)
      readOnlyProto_allBorrow cfg readOnlyCodec).WithinCharge
      verifierAppCallCharge (fun _ ↦ 1) :=
  compileVerifier_atMostOneAppCall readOnlyProto_allBorrow cfg readOnlyCodec

example (cfg : AuthConfig PUnit Nat)
    (app : Handler Id (WithCtx (Option (TokenClaims PUnit Nat Nat))
      readOnlyProto.toIPFunctor.sigmaPFunctor))
    (vInfra : VerifierAuthInfra Id PUnit Nat Nat SealedToken (SealError DecodeError))
    (fullInfra : AuthInfra Id PUnit Nat Nat SealedToken (SealError DecodeError))
    (hClock : fullInfra.clock PUnit.unit = vInfra.clock PUnit.unit)
    (hCheck : ∀ id, fullInfra.nullifier (.check id) = vInfra.checkNullifier id)
    (hVerify : ∀ tok, fullInfra.verify tok = vInfra.verify tok)
    (env : Envelope SealedToken String) :
    (compileVerifier readOnlyProto_allBorrow cfg readOnlyCodec).apply (vInfra.withApp app) env =
      (compile cfg readOnlyCodec).apply (fullInfra.withApp app) env :=
  compileVerifier_apply_eq readOnlyProto_allBorrow cfg readOnlyCodec app vInfra fullInfra
    hClock hCheck hVerify env

-- Typecheck relocated concurrentRef / VerifierAuthInfra.concurrentRef in pure Auth package.
def makeConcurrentBackends (store : Std.Mutex RefStore)
    (B : Sealer (TokenClaims CheckoutState Nat Nat) SealedToken Unit (SealError DecodeError)) :
    AuthInfra IO CheckoutState Nat Nat SealedToken (SealError DecodeError) ×
      VerifierAuthInfra IO CheckoutState Nat Nat SealedToken (SealError DecodeError) :=
  (AuthInfra.concurrentRef store (pure 10) B (fun _ ↦ ()),
   VerifierAuthInfra.concurrentRef store (pure 10) B)

end PolyFunServer.AuthTest.Checkout
