module

public import PolyFunServer.Auth
public import PolyFunServer.Throttle.Http
public import PasswordManager.Api
public import PasswordManager.Crypto

/-!
# Kernel-verified protocol, routing, and security proofs for the password manager

Instantiates the core `PolyFunServer` theorems on the concrete `publicApi`, `vaultApi`, and
`vaultSealer`:
* `vaultSealer_lawful`: kernel-verified round-trip lawfulness of the key-rotating binary sealer.
* `publicApi_lawful` & `publicApi_wf`: lossless public request/response routing & decoding.
* `publicApi_vaultApi_disjoint`: static guarantee that public and authenticated routes never
  collide on `(method, pathPattern)`.
* `vaultApi_borrowStays`, `vaultApi_lawful`, `vaultApi_wf`: every `.borrow` endpoint preserves
  session state, every codec (including ownership-refined responses) is lawful, and routes are
  well-formed in every `SessionState`.
* `vaultCodec_lawful`: `ProtocolCodec.Lawful` for the compiled HTTP session protocol.
* `vault_atMostOneAppCall`: compiled session middleware executes at most one vault handler per
  HTTP request.
* `vault_ideal_run_safe`: adversarial token safety across arbitrary sequences of HTTP envelopes
  (no replay of consumed login/MFA/lock/unlock/step-up/export/logout tokens, no forged state
  transitions).
* `vault_throttle_withinCharge`: HTTP throttling never exceeds one downstream call per request
  (zero on `429`).
-/

@[expose] public section

namespace PasswordManager

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Throttle

/-! ## Token sealer proof -/

/-- `vaultSealer` is kernel-verified `Sealer.Lawful` via `ByteCodec.binary`. -/
instance vaultSealer_lawful (keyRing : KeyRing) : (vaultSealer keyRing).Lawful := by
  dsimp only [vaultSealer]
  infer_instance

/-! ## Public API proofs -/

/-- Lawfulness of `publicApi` request/response codecs. -/
theorem publicApi_lawful : publicApi.Lawful := by
  dsimp only [publicApi, HasApiSpec.toApiSpec, PublicRoutes.toApiSpec, publicRoutes]
  api_lawful

/-- `publicApi` has pairwise disjoint routes with valid parameter and header names. -/
theorem publicApi_wf : publicApi.WellFormedAt PUnit.unit = true := by
  decide

/-! ## Stateful vault API proofs -/

/-- `publicApi` and `vaultApi` never collide on `(method, pathPattern)`. -/
theorem publicApi_vaultApi_disjoint : publicApi.DisjointWith vaultApi = true := by
  decide

/-- Every `.borrow` endpoint in `vaultApi` preserves the session state. -/
theorem vaultApi_borrowStays : vaultApi.BorrowStays := by
  dsimp only [vaultApi, HasApiSpec.toApiSpec, VaultRoutes.toApiSpec, AuthRoutes.toApiSpec,
    EntriesRoutes.toApiSpec, VaultLifecycleRoutes.toApiSpec, Focused.guardBorrow, vaultRoutes]
  api_borrow_stays

/-- Lawfulness of all request, response, and ownership-refined codecs in `vaultApi`. -/
theorem vaultApi_lawful : vaultApi.Lawful := by
  dsimp only [vaultApi, HasApiSpec.toApiSpec, VaultRoutes.toApiSpec, AuthRoutes.toApiSpec,
    EntriesRoutes.toApiSpec, VaultLifecycleRoutes.toApiSpec, Focused.guardBorrow, vaultRoutes]
  api_lawful

/-- `vaultApi` is well-formed in every `SessionState`. -/
theorem vaultApi_wf (s : SessionState) : vaultApi.WellFormedAt s = true :=
  ApiSpec.wellFormedAt_of_globallyWellFormed vaultApi (by decide) s

/-- Compiled `Protocol SessionState` for the password manager. -/
abbrev vaultProto : Protocol SessionState :=
  vaultApi.toProtocol .unauth vaultApi_borrowStays

/-- Lawful HTTP `ProtocolCodec` for `vaultProto`. -/
abbrev vaultCodec :
    ProtocolCodec vaultProto (HttpRequest HttpBody) (HttpResponse HttpBody) RouteError :=
  vaultApi.toProtocolCodec .unauth vaultApi_borrowStays

instance : vaultCodec.Lawful :=
  vaultApi.toProtocolCodec_lawful .unauth vaultApi_borrowStays vaultApi_lawful

/-! ## Security and resource-bound instantiations -/

/-- Every wire request triggers at most one vault application handler call. -/
theorem vault_atMostOneAppCall (cfg : AuthConfig SessionState Nat) :
    (compile (Id := Nat) (Tok := KeyedToken) (TokErr := SealError DecodeError)
      cfg vaultCodec).WithinCharge appCallCharge (fun _ ↦ 1) :=
  compile_atMostOneAppCall cfg vaultCodec

/-- Adversarial ideal-world token safety across any trace of HTTP envelopes: no consumed
token (login, MFA, lock, unlock, step-up, export, logout) can ever be replayed, and no
invalid state transition can be forged. -/
theorem vault_ideal_run_safe (cfg : AuthConfig SessionState Nat)
    (oracle : IdealOracle vaultProto Nat Nat KeyedToken (SealError DecodeError))
    (envs : List (Envelope KeyedToken (HttpRequest HttpBody))) :
    SafeGhost cfg.checkRevocationOnBorrow (runIdealTrace cfg vaultCodec oracle envs {}) :=
  ideal_run_safe cfg vaultCodec oracle envs

/-- HTTP rate-limiting middleware enforces at most one downstream call per HTTP request
(and zero calls on `429 Too Many Requests`). -/
theorem vault_throttle_withinCharge (cfg : HttpThrottleConfig String Nat) :
    (httpThrottle cfg).WithinCharge (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (fun _ ↦ 1) :=
  httpThrottle_withinCharge cfg (fun _ ↦ 1)

end PasswordManager
