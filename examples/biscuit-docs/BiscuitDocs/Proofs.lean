import PolyFunServer.Auth
import PolyFunServer.Throttle.Http
import BiscuitDocs.Api
import BiscuitDocs.Keys

/-!
# Kernel-verified routing, protocol, and Biscuit claim proofs for BiscuitDocs

Instantiates the core `PolyFunServer` and `PolyFunServer.Biscuit` theorems on `docShareApi`
and `docsVerifierApi`:
* `publicApi_lawful` / `publicApi_wf` and `verifierPublicApi_lawful` / `verifierPublicApi_wf`.
* `publicApi_docShareApi_disjoint` and `verifierPublicApi_docsVerifierApi_disjoint`.
* `docShareApi_borrowStays`, `docShareApi_lawful`, `docShareApi_wf`.
* `docsVerifierApi_borrowStays`, `docsVerifierApi_lawful`, `docsVerifierApi_wf`.
* `docsVerifierApi_allBorrow`: statically proves every endpoint on the public-key-only verifier
  microservice is `.borrow`, so `opIssue` is unreachable (it never needs the root secret key).
* `docShareCodec` / `docsVerifierCodec` with `ProtocolCodec.Lawful`.
* `docShare_atMostOneAppCall`, `docShare_ideal_run_safe`, `docShare_throttle_withinCharge`.
* `docShare_extractAuthorityClaims_sound`: instantiates `extractAuthorityClaims_eq_ok_iff`.
-/

namespace BiscuitDocs

open PFunctor PolyFunServer.Core PolyFunServer.Schema PolyFunServer.Seal
open PolyFunServer.Api PolyFunServer.Auth PolyFunServer.Throttle PolyFunServer.Biscuit

/-! ## Public API proofs -/

/-- Lawfulness of `publicApi` request/response codecs. -/
theorem publicApi_lawful : publicApi.Lawful := by
  dsimp only [publicApi, publicRoutes]
  api_lawful

/-- `publicApi` is well-formed (pairwise disjoint routes, valid names). -/
theorem publicApi_wf : publicApi.WellFormedAt PUnit.unit = true := by
  decide

/-- Lawfulness of `verifierPublicApi` request/response codecs. -/
theorem verifierPublicApi_lawful : verifierPublicApi.Lawful := by
  dsimp only [verifierPublicApi, verifierPublicRoutes]
  api_lawful

/-- `verifierPublicApi` is well-formed. -/
theorem verifierPublicApi_wf : verifierPublicApi.WellFormedAt PUnit.unit = true := by
  decide

/-! ## Full BiscuitDocs workspace proofs -/

/-- `publicApi` and `docShareApi` never collide on `(method, pathPattern)`. -/
theorem publicApi_docShareApi_disjoint : publicApi.DisjointWith docShareApi = true := by
  decide

/-- Every `.borrow` endpoint in `docShareApi` preserves the session state. -/
theorem docShareApi_borrowStays : docShareApi.BorrowStays := by
  dsimp only [docShareApi, docShareRoutes]
  api_borrow_stays

/-- Lawfulness of all request, response, and ownership-refined codecs in `docShareApi`. -/
theorem docShareApi_lawful : docShareApi.Lawful := by
  dsimp only [docShareApi, docShareRoutes]
  api_lawful

/-- `docShareApi` is well-formed in every `DocSessionState`. -/
theorem docShareApi_wf (s : DocSessionState) : docShareApi.WellFormedAt s = true :=
  ApiSpec.wellFormedAt_of_globallyWellFormed docShareApi (by decide) s

/-- Compiled `Protocol DocSessionState` for the full workspace server. -/
abbrev docShareProto : Protocol DocSessionState :=
  docShareApi.toProtocol .unauth docShareApi_borrowStays

/-- Lawful HTTP `ProtocolCodec` for `docShareProto`. -/
abbrev docShareCodec :
    ProtocolCodec docShareProto (HttpRequest HttpBody) (HttpResponse HttpBody) RouteError :=
  docShareApi.toProtocolCodec .unauth docShareApi_borrowStays

instance : docShareCodec.Lawful :=
  docShareApi.toProtocolCodec_lawful .unauth docShareApi_borrowStays docShareApi_lawful

/-! ## Public-key-only verifier microservice proofs -/

/-- `verifierPublicApi` and `docsVerifierApi` never collide on `(method, pathPattern)`. -/
theorem verifierPublicApi_docsVerifierApi_disjoint :
    verifierPublicApi.DisjointWith docsVerifierApi = true := by
  decide

/-- Every `.borrow` endpoint in `docsVerifierApi` preserves the session state. -/
theorem docsVerifierApi_borrowStays : docsVerifierApi.BorrowStays := by
  dsimp only [docsVerifierApi, docsVerifierRoutes]
  api_borrow_stays

/-- Lawfulness of all codecs in `docsVerifierApi`. -/
theorem docsVerifierApi_lawful : docsVerifierApi.Lawful := by
  dsimp only [docsVerifierApi, docsVerifierRoutes]
  api_lawful

/-- `docsVerifierApi` is well-formed in every `DocSessionState`. -/
theorem docsVerifierApi_wf (s : DocSessionState) : docsVerifierApi.WellFormedAt s = true :=
  ApiSpec.wellFormedAt_of_globallyWellFormed docsVerifierApi (by decide) s

/-- Every endpoint in `docsVerifierApi` has `.borrow` usage, so neither token minting
(`Usage.mintsToken = false`) nor token burning (`Usage.consumesToken = false`) is reachable. -/
theorem docsVerifierApi_allBorrow :
    ∀ ep ∈ docsVerifierApi.endpoints, ∀ s w, ep.usage s w = .borrow := by
  intro ep hep s w
  change ep ∈
    [ (listDocsEp.focus activeCtxGuard.check (fun s _ ↦ s)).prependLit "docs"
    , (createDocEp.focus activeCtxGuard.check (fun s _ ↦ s)).prependLit "docs"
    , (getDocEp.focus activeCtxGuard.check (fun s _ ↦ s)).prependLit "docs"
    , (updateDocEp.focus activeCtxGuard.check (fun s _ ↦ s)).prependLit "docs"
    , (deleteDocEp.focus activeCtxGuard.check (fun s _ ↦ s)).prependLit "docs" ] at hep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hep
  rcases hep with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Compiled `Protocol DocSessionState` for the public-key-only verifier server. -/
abbrev docsVerifierProto : Protocol DocSessionState :=
  docsVerifierApi.toProtocol .unauth docsVerifierApi_borrowStays

/-- Lawful HTTP `ProtocolCodec` for `docsVerifierProto`. -/
abbrev docsVerifierCodec :
    ProtocolCodec docsVerifierProto (HttpRequest HttpBody) (HttpResponse HttpBody) RouteError :=
  docsVerifierApi.toProtocolCodec .unauth docsVerifierApi_borrowStays

instance : docsVerifierCodec.Lawful :=
  docsVerifierApi.toProtocolCodec_lawful .unauth docsVerifierApi_borrowStays docsVerifierApi_lawful

/-! ## Security, resource-bound, and Biscuit claim-extraction theorems -/

/-- Every wire request triggers at most one workspace application handler call. -/
theorem docShare_atMostOneAppCall (cfg : AuthConfig DocSessionState Nat) :
    (compile (Id := Nat) (Tok := BiscuitToken)
      (TokErr := BiscuitError DecodeError)
      cfg docShareCodec).WithinCharge appCallCharge (fun _ ↦ 1) :=
  compile_atMostOneAppCall cfg docShareCodec

/-- Adversarial ideal-world token safety across any trace of HTTP envelopes: no consumed
login/logout token can be replayed, and no revoked token can be reused on `.borrow` calls. -/
theorem docShare_ideal_run_safe (cfg : AuthConfig DocSessionState Nat)
    (oracle : IdealOracle docShareProto Nat Nat BiscuitToken (BiscuitError DecodeError))
    (envs : List (Envelope BiscuitToken (HttpRequest HttpBody))) :
    SafeGhost cfg.checkRevocationOnBorrow (runIdealTrace cfg docShareCodec oracle envs {}) :=
  ideal_run_safe cfg docShareCodec oracle envs

/-- Every wire request to the verifier microservice triggers at most one app handler call. -/
theorem docsVerifier_atMostOneAppCall (cfg : AuthConfig DocSessionState Nat) :
    (compile (Id := Nat) (Tok := BiscuitToken)
      (TokErr := BiscuitError DecodeError)
      cfg docsVerifierCodec).WithinCharge appCallCharge (fun _ ↦ 1) :=
  compile_atMostOneAppCall cfg docsVerifierCodec

/-- Adversarial ideal-world token safety across any trace on the verifier microservice. -/
theorem docsVerifier_ideal_run_safe (cfg : AuthConfig DocSessionState Nat)
    (oracle : IdealOracle docsVerifierProto Nat Nat BiscuitToken (BiscuitError DecodeError))
    (envs : List (Envelope BiscuitToken (HttpRequest HttpBody))) :
    SafeGhost cfg.checkRevocationOnBorrow (runIdealTrace cfg docsVerifierCodec oracle envs {}) :=
  ideal_run_safe cfg docsVerifierCodec oracle envs

/-- HTTP rate-limiting middleware enforces at most one downstream call per request
(zero on `429 Too Many Requests`). -/
theorem docShare_throttle_withinCharge (cfg : HttpThrottleConfig String Nat) :
    (httpThrottle cfg).WithinCharge (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (fun _ ↦ 1) :=
  httpThrottle_withinCharge cfg (fun _ ↦ 1)

/-- Claims extracted during Biscuit verification come strictly and uniquely from authority
block 0 (facts added by offline attenuation blocks are ignored). -/
theorem docShare_extractAuthorityClaims_sound (tok : _root_.Biscuit.Token) (bs : ByteArray) :
    extractAuthorityClaims (E := DecodeError) tok docShareBiscuitConfig.claimsPredicate = .ok bs ↔
      ∃ authBlk predIdx f,
        tok.blocks[0]? = some authBlk ∧
        tok.symbols.indexOf? docShareBiscuitConfig.claimsPredicate = some predIdx ∧
        (authBlk.facts.filter fun fact ↦ fact.predicate.name == predIdx).toList = [f] ∧
        f.predicate.terms.toList = [.bytes bs] :=
  extractAuthorityClaims_eq_ok_iff tok docShareBiscuitConfig.claimsPredicate bs

end BiscuitDocs
