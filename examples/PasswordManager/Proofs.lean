module

public import PolyFunServer.Auth
public import PolyFunServer.Throttle.Http
public import PasswordManager.Api

/-!
# Kernel-verified protocol, routing, and security proofs for the password manager

Instantiates the core `PolyFunServer` theorems on the concrete `publicApi` and `vaultApi`:
* `publicApi_lawful` & `publicApi_wf`: lossless public request/response routing & decoding.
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

/-! ## Public API proofs -/

theorem publicApi_lawful : publicApi.Lawful := by
  refine ⟨?_, ?_⟩
  · exact Endpoint.Lawful.prependLit "health"
      (Endpoint.Lawful.ofVerb .get .ok PlainText)
  · exact Endpoint.Lawful.prependLit "register"
      (Endpoint.Lawful.prependPart (inferInstance : RoutePart.Lawful (ReqBody RegisterReq))
        (Endpoint.Lawful.ofVerb .post .created (Except VaultError RegisterResp)))

theorem publicApi_wf : publicApi.WellFormedAt PUnit.unit = true := by
  decide

/-! ## Stateful vault API proofs -/

theorem vaultApi_borrowStays : vaultApi.BorrowStays := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro _ _ _ _ _ hu <;> first | rfl | cases hu

theorem vaultApi_lawful : vaultApi.Lawful := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Endpoint.Lawful.ofTransition _ _ _ _ _ _ _ ⟨trivial, ⟨trivial, ⟨inferInstance, trivial⟩⟩⟩
  · exact Endpoint.Lawful.ofTransition _ _ _ _ _ _ _ ⟨trivial, ⟨trivial, ⟨inferInstance, trivial⟩⟩⟩
  · exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, inferInstance, fun c _ r ↦ decodeOwnedEntries_val c r⟩
  · exact ⟨⟨trivial, ⟨trivial, ⟨inferInstance, trivial⟩⟩⟩, inferInstance,
      fun c _ r ↦ decodeExceptOwnedEntry_encode c r⟩
  · exact ⟨⟨trivial, ⟨trivial, ⟨inferInstance, trivial⟩⟩⟩, inferInstance,
      fun c _ r ↦ decodeExceptOwnedEntry_encode c r⟩
  · exact ⟨⟨trivial, ⟨trivial, ⟨inferInstance, ⟨inferInstance, trivial⟩⟩⟩⟩, inferInstance,
      fun c _ r ↦ decodeExceptOwnedEntry_encode c r⟩
  · exact Endpoint.Lawful.prependLit _
      (Endpoint.Lawful.prependLit _
        (Endpoint.Lawful.prependPart (inferInstance : RoutePart.Lawful (Capture "id" Nat))
          (Endpoint.Lawful.ofVerb _ _ _ (guard := guardActive))))
  · exact Endpoint.Lawful.ofTransition _ _ _ _ _ _ _ ⟨trivial, ⟨trivial, trivial⟩⟩
  · exact Endpoint.Lawful.ofTransition _ _ _ _ _ _ _ ⟨trivial, ⟨trivial, ⟨inferInstance, trivial⟩⟩⟩
  · exact Endpoint.Lawful.ofTransition _ _ _ _ _ _ _ ⟨trivial, ⟨trivial, ⟨inferInstance, trivial⟩⟩⟩
  · exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, inferInstance, fun c _ r ↦ decodeOwnedExport_val c r⟩
  · exact Endpoint.Lawful.ofTransition _ _ _ _ _ _ _ ⟨trivial, ⟨trivial, trivial⟩⟩

theorem vaultApi_wf : ∀ s : SessionState, vaultApi.WellFormedAt s = true
  | .unauth | .mfaPending _ _ | .active _ | .locked _ | .stepUp _ | .closed => by rfl

/-- Compiled `Protocol SessionState` for the password manager. -/
abbrev vaultProto : Protocol SessionState :=
  vaultApi.toProtocol .unauth vaultApi_borrowStays

/-- Lawful HTTP `ProtocolCodec` for `vaultProto`. -/
abbrev vaultCodec :
    ProtocolCodec vaultProto (HttpRequest HttpBody) (HttpResponse HttpBody) RouteError :=
  vaultApi.toProtocolCodec .unauth vaultApi_borrowStays

instance : vaultCodec.Lawful :=
  vaultApi.toProtocolCodec_lawful .unauth vaultApi_borrowStays vaultApi_lawful vaultApi_wf

/-! ## Security and resource-bound instantiations -/

/-- Every wire request triggers at most one vault application handler call. -/
theorem vault_atMostOneAppCall (cfg : AuthConfig SessionState Nat) :
    (compile (Id := Nat) (Tok := SealedToken) (TokErr := SealError DecodeError)
      cfg vaultCodec).WithinCharge appCallCharge (fun _ ↦ 1) :=
  compile_atMostOneAppCall cfg vaultCodec

/-- Adversarial ideal-world token safety across any trace of HTTP envelopes: no consumed
token (login, MFA, lock, unlock, step-up, export, logout) can ever be replayed, and no
invalid state transition can be forged. -/
theorem vault_ideal_run_safe (cfg : AuthConfig SessionState Nat)
    (oracle : IdealOracle vaultProto Nat Nat SealedToken (SealError DecodeError))
    (envs : List (Envelope SealedToken (HttpRequest HttpBody))) :
    SafeGhost (runIdealTrace cfg vaultCodec oracle envs {}) :=
  ideal_run_safe cfg vaultCodec oracle envs

/-- HTTP rate-limiting middleware enforces at most one downstream call per HTTP request
(and zero calls on `429 Too Many Requests`). -/
theorem vault_throttle_withinCharge (cfg : HttpThrottleConfig String Nat) :
    (httpThrottle cfg).WithinCharge (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (fun _ ↦ 1) :=
  httpThrottle_withinCharge cfg (fun _ ↦ 1)

end PasswordManager
