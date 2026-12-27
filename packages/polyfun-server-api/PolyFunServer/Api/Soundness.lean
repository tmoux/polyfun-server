module

public import PolyFun.PFunctor.Handler.Charge
public import PolyFunServer.Api.Middleware

/-!
# Soundness and well-formedness theorems for `PolyFunServer.Api`

Proves kernel-verified routing, codec, charge-bound, and state-focus theorems:

* `PathPattern.not_matches_of_disjoint`: disjoint path patterns can never match
  the same HTTP request path.
* `ApiSpec.WellFormedAt`, `ApiSpec.GloballyWellFormed`: state-aware and global
  route well-formedness predicates (`WellFormedAt` permits the same route path/method
  to appear in disjoint protocol states).
* `RequestSpec.decodeParts_encodeParts`: request encoding and decoding form a
  verified section for any lawful well-formed route part list.
* `ApiSpec.matchRequestAt_encodeRequestAt`: matching an encoded request at state `s`
  under `WellFormedAt api s = true` recovers the exact typed request.
* `ApiSpec.decodeResponseAt_encodeResponseAt`: decoding an encoded response always
  recovers the exact typed (possibly refined) response.
* `httpClient_apply_httpServer`, `httpClient_apply_httpServerExcept_ok`: end-to-end
  stateless HTTP adapter round-trip theorems.
* `httpServer_withinCharge`, `httpServerExcept_withinCharge`, `httpClient_withinCharge`:
  charge bounds proving at most one underlying handler invocation per call.
* `Endpoint.focusLensEquiv`: verified `IPFunctor.Lens.Equiv` (`≃ₗ`) between
  `(ep.focus preview update).toTransitionSpec.toIPFunctor` and
  `(ep.toTransitionSpec.focus preview update).toIPFunctor`, plus `focus_usage_eq`.
-/

@[expose] public section

namespace PolyFunServer.Api

universe v

open PFunctor PolyFunServer.Core PolyFunServer.Schema

/-! ## Lawfulness typeclasses and structural instances -/

/-- Lawfulness of a single `RoutePart`'s embedded atom/schema codec. -/
class RoutePart.Lawful (part : RoutePart) : Prop where
  /-- Underlying codec lawfulness proof. -/
  lawful : match part with
    | .lit _ => True
    | .capture _ α codec => @LawfulHasAtom α codec
    | .queryParam _ α codec => @LawfulHasAtom α codec
    | .queryParamReq _ α codec => @LawfulHasAtom α codec
    | .queryFlag _ => True
    | .header _ α codec => @LawfulHasAtom α codec
    | .headerReq _ α codec => @LawfulHasAtom α codec
    | .jsonBody α codec => @LawfulHasSchema α codec
    | .rawBody _ => True

namespace RoutePart.Lawful

instance instLit (s : String) : (RoutePart.lit s).Lawful := ⟨trivial⟩
instance instCapture (name : String) (α : Type) (codec : HasAtom α) [h : @LawfulHasAtom α codec] :
    (RoutePart.capture name α codec).Lawful := ⟨h⟩
instance instQueryParam (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.queryParam name α codec).Lawful := ⟨h⟩
instance instQueryParamReq (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.queryParamReq name α codec).Lawful := ⟨h⟩
instance instQueryFlag (name : String) : (RoutePart.queryFlag name).Lawful := ⟨trivial⟩
instance instHeader (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.header name α codec).Lawful := ⟨h⟩
instance instHeaderReq (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.headerReq name α codec).Lawful := ⟨h⟩
instance instJsonBody (α : Type) (codec : HasSchema α) [h : @LawfulHasSchema α codec] :
    (RoutePart.jsonBody α codec).Lawful := ⟨h⟩
instance instRawBody (ct : String) : (RoutePart.rawBody ct).Lawful := ⟨trivial⟩

end RoutePart.Lawful

/-- Lawfulness of every codec in a `RoutePart` list. -/
class RequestSpec.LawfulParts (parts : List RoutePart) : Prop where
  /-- Every route part in `parts` has a lawful codec. -/
  lawful : ∀ p ∈ parts, p.Lawful

namespace RequestSpec.LawfulParts

instance instNil : RequestSpec.LawfulParts [] where
  lawful _ h := by cases h

instance instCons (p : RoutePart) (rest : List RoutePart)
    [hp : p.Lawful] [hr : RequestSpec.LawfulParts rest] :
    RequestSpec.LawfulParts (p :: rest) where
  lawful q hq := by
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact hp
    · exact hr.lawful q hmem

theorem head {p : RoutePart} {rest : List RoutePart} (h : RequestSpec.LawfulParts (p :: rest)) :
    p.Lawful :=
  h.lawful p List.mem_cons_self

theorem tail {p : RoutePart} {rest : List RoutePart} (h : RequestSpec.LawfulParts (p :: rest)) :
    RequestSpec.LawfulParts rest :=
  ⟨fun q hq ↦ h.lawful q (List.mem_cons_of_mem p hq)⟩

end RequestSpec.LawfulParts

/-- Lawfulness of an `Endpoint`: lawful request parts, lawful wire response codec,
and lossless response refinement round-trip. -/
class Endpoint.Lawful {S_in S_out : Type} (ep : Endpoint S_in S_out) : Prop where
  /-- All request part codecs are lawful. -/
  partsLawful : RequestSpec.LawfulParts ep.parts
  /-- The static wire response codec is lawful. -/
  respCodecLawful : @LawfulHttpResponseCodec ep.status ep.RawResp ep.respCodec
  /-- Refining an erased response recovers the original refined response. -/
  refine_roundtrip : ∀ (c : ep.guard.Ctx) (p : RequestSpec.Params ep.parts) (r : ep.Resp c p),
    ep.decodeResp (c := c) (p := p) (ep.encodeResp r) = .ok r

/-- Structural lawfulness of an `ApiSpec`. -/
class ApiSpec.Lawful {S_in S_out : Type} (api : ApiSpec S_in S_out) : Prop where
  /-- Every endpoint in `api` is lawful. -/
  lawful : ∀ ep ∈ api.endpoints, ep.Lawful

namespace Endpoint.Lawful

/-- Any unrefined endpoint (`encodeResp := id`, `decodeResp := .ok`) with lawful request parts
and response codec is automatically lawful. -/
instance instUnrefined {S_in S_out : Type}
    (guard : StateGuard S_in) (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (usage : guard.Ctx → RequestSpec.Params parts → TokenUsage)
    (next : (s : S_in) → (c : guard.Ctx) → guard.check s = some c →
      (p : RequestSpec.Params parts) → RawResp → S_out)
    (summary : Option String)
    [hp : RequestSpec.LawfulParts parts]
    [hlc : @LawfulHttpResponseCodec status RawResp respCodec] :
    Endpoint.Lawful (S_in := S_in) (S_out := S_out)
      (Endpoint.mk guard parts method status RawResp respCodec
        (fun _ _ ↦ RawResp) (fun r ↦ r) (fun r ↦ .ok r) usage next summary) where
  partsLawful := hp
  respCodecLawful := hlc
  refine_roundtrip _ _ _ := rfl

/-- Any `WireRep`-refined dependent endpoint with lawful request parts, lawful wire response codec,
and lawful `WireRep` is automatically lawful. -/
instance (priority := 900) instWireRep {S_in S_out : Type}
    (guard : StateGuard S_in) (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (RawResp : Type) (respCodec : HttpResponseCodec status RawResp)
    (Resp : guard.Ctx → Type) (wire : ∀ c, WireRep (Resp c) RawResp)
    (usage : guard.Ctx → RequestSpec.Params parts → TokenUsage)
    (next : (s : S_in) → (c : guard.Ctx) → guard.check s = some c →
      (p : RequestSpec.Params parts) → Resp c → S_out)
    (summary : Option String)
    [hp : RequestSpec.LawfulParts parts]
    [hlc : @LawfulHttpResponseCodec status RawResp respCodec]
    [hlw : ∀ c, @LawfulWireRep (Resp c) RawResp (wire c)] :
    Endpoint.Lawful (S_in := S_in) (S_out := S_out)
      (Endpoint.mk guard parts method status RawResp respCodec
        (fun c _ ↦ Resp c) (fun {c _} r ↦ (wire c).toRaw r)
        (fun {c _} raw ↦ (wire c).ofRaw raw) usage next summary) where
  partsLawful := hp
  respCodecLawful := hlc
  refine_roundtrip c _ r := (hlw c).ofRaw_toRaw r

/-- Non-cyclic helper witnessing that `parts` is obtained by prepending zero or more lawful
`RoutePart`s to `base`, so `LawfulParts base → LawfulParts parts`. -/
class RequestSpec.PartsExtendLawful (parts base : List RoutePart) : Prop where
  /-- Lift `LawfulParts` from `base` to `parts`. -/
  extend : RequestSpec.LawfulParts base → RequestSpec.LawfulParts parts

instance RequestSpec.PartsExtendLawful.refl (base : List RoutePart) :
    RequestSpec.PartsExtendLawful base base where
  extend h := h

instance RequestSpec.PartsExtendLawful.cons (p : RoutePart) (rest base : List RoutePart)
    [hp : p.Lawful] [hr : RequestSpec.PartsExtendLawful rest base] :
    RequestSpec.PartsExtendLawful (p :: rest) base where
  extend h := @RequestSpec.LawfulParts.instCons p rest hp (hr.extend h)

/-- Any endpoint wrapping an inner `[ep.Lawful]` endpoint with the same `parts`, `respCodec`,
`Resp`, `encodeResp`, and `decodeResp` (covering `withSummary`, `consume`, `consumeWithParams`,
and `consumeOnOk`) preserves `Endpoint.Lawful`. -/
instance (priority := low) instPreserveSameParts {S_in S_out S_out' : Type}
    (ep : Endpoint S_in S_out) [h : ep.Lawful]
    (method : Std.Http.Method)
    (usage : ep.guard.Ctx → RequestSpec.Params ep.parts → TokenUsage)
    (next : (s : S_in) → (c : ep.guard.Ctx) → ep.guard.check s = some c →
      (p : RequestSpec.Params ep.parts) → ep.Resp c p → S_out')
    (summary : Option String) :
    Endpoint.Lawful (S_in := S_in) (S_out := S_out')
      (Endpoint.mk ep.guard ep.parts method ep.status ep.RawResp ep.respCodec
        ep.Resp ep.encodeResp ep.decodeResp usage next summary) where
  partsLawful := h.partsLawful
  respCodecLawful := h.respCodecLawful
  refine_roundtrip := h.refine_roundtrip

/-- Any endpoint prepending a literal segment to an inner `[ep.Lawful]` endpoint
preserves `Endpoint.Lawful`. -/
instance (priority := low) instPreservePrependLit {S_in S_out S_out' : Type}
    (ep : Endpoint S_in S_out) [h : ep.Lawful]
    (seg : String) (method : Std.Http.Method)
    (usage : ep.guard.Ctx → RequestSpec.Params ep.parts → TokenUsage)
    (next : (s : S_in) → (c : ep.guard.Ctx) → ep.guard.check s = some c →
      (p : RequestSpec.Params ep.parts) → ep.Resp c p → S_out')
    (summary : Option String) :
    Endpoint.Lawful (S_in := S_in) (S_out := S_out')
      (Endpoint.mk ep.guard (.lit seg :: ep.parts) method ep.status ep.RawResp ep.respCodec
        ep.Resp ep.encodeResp ep.decodeResp usage next summary) where
  partsLawful := @RequestSpec.LawfulParts.instCons (.lit seg) ep.parts inferInstance h.partsLawful
  respCodecLawful := h.respCodecLawful
  refine_roundtrip := h.refine_roundtrip

/-- Any endpoint wrapping an inner `[ep.Lawful]` endpoint while preserving `respCodec`,
`encodeResp`, and `decodeResp` up to context projection `ctxProj` and parameter projection `proj`
(covering `prependPart`, `focus` on `def`-bound endpoints, and combinations thereof)
automatically preserves `Endpoint.Lawful`. -/
instance (priority := low) instPreserveResp {S_in S_out S_in' S_out' : Type}
    (ep : Endpoint S_in S_out) [h : ep.Lawful]
    (guard : StateGuard S_in') (parts : List RoutePart) (method : Std.Http.Method)
    (ctxProj : guard.Ctx → ep.guard.Ctx)
    (proj : RequestSpec.Params parts → RequestSpec.Params ep.parts)
    (usage : guard.Ctx → RequestSpec.Params parts → TokenUsage)
    (next : (s : S_in') → (c : guard.Ctx) → guard.check s = some c →
      (p : RequestSpec.Params parts) → ep.Resp (ctxProj c) (proj p) → S_out')
    (summary : Option String)
    [hext : RequestSpec.PartsExtendLawful parts ep.parts] :
    Endpoint.Lawful (S_in := S_in') (S_out := S_out')
      (Endpoint.mk guard parts method ep.status ep.RawResp ep.respCodec
        (fun c p ↦ ep.Resp (ctxProj c) (proj p)) (fun r ↦ ep.encodeResp r)
        (fun raw ↦ ep.decodeResp raw) usage next summary) where
  partsLawful := hext.extend h.partsLawful
  respCodecLawful := h.respCodecLawful
  refine_roundtrip c p r := h.refine_roundtrip (ctxProj c) (proj p) r

/-- Any `Verb` endpoint with a lawful response codec is lawful. -/
theorem ofVerb {S : Type} (method : Std.Http.Method) (status : Std.Http.Status) (resp : Type)
    [HttpResponseCodec status resp] [law : LawfulHttpResponseCodec status resp]
    (guard : StateGuard S := StateGuard.any S) :
    (Verb method status resp guard).Lawful :=
  ⟨inferInstance, law, fun _ _ _ ↦ rfl⟩

/-- Any `Transition` endpoint with lawful parts and response codec is lawful. -/
theorem ofTransition {S_in S_out : Type}
    (method : Std.Http.Method) (parts : List RoutePart)
    (status : Std.Http.Status) (resp : Type)
    [HttpResponseCodec status resp] [law : LawfulHttpResponseCodec status resp]
    (usage : TokenUsage) (next : S_in → RequestSpec.Params parts → resp → S_out)
    (guard : StateGuard S_in := StateGuard.any S_in)
    (hparts : RequestSpec.LawfulParts parts := by infer_instance) :
    (Transition method parts status resp usage next guard).Lawful :=
  ⟨hparts, law, fun _ _ _ ↦ rfl⟩

/-- Prepending a literal segment preserves `Endpoint.Lawful`. -/
theorem prependLit {S_in S_out : Type} (seg : String) {ep : Endpoint S_in S_out}
    (h : ep.Lawful) : (ep.prependLit seg).Lawful :=
  ⟨@RequestSpec.LawfulParts.instCons (.lit seg) ep.parts inferInstance h.partsLawful,
    h.respCodecLawful, h.refine_roundtrip⟩

/-- Prepending a lawful `RoutePart` preserves `Endpoint.Lawful`. -/
theorem prependPart {S_in S_out : Type} {part : RoutePart} (hp : part.Lawful)
    {ep : Endpoint S_in S_out} (h : ep.Lawful) : (ep.prependPart part).Lawful :=
  ⟨@RequestSpec.LawfulParts.instCons part ep.parts hp h.partsLawful,
    h.respCodecLawful,
    fun c p r ↦ h.refine_roundtrip c (RequestSpec.tailParams part ep.parts p) r⟩

/-- Focusing an endpoint preserves `Endpoint.Lawful`. -/
instance focus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q)
    (ep : Endpoint S_in S_out) [h : ep.Lawful] : (ep.focus preview update).Lawful where
  partsLawful := h.partsLawful
  respCodecLawful := h.respCodecLawful
  refine_roundtrip c p r := h.refine_roundtrip (StateGuard.preimage_Ctx preview ep.guard ▸ c) p r

end Endpoint.Lawful

namespace ApiSpec.Lawful

theorem left {S_in S_out : Type} {l r : ApiSpec S_in S_out}
    (h : (ApiSpec.alt l r).Lawful) : l.Lawful :=
  ⟨fun ep he ↦ h.lawful ep (by simp [ApiSpec.endpoints, he])⟩

theorem right {S_in S_out : Type} {l r : ApiSpec S_in S_out}
    (h : (ApiSpec.alt l r).Lawful) : r.Lawful :=
  ⟨fun ep he ↦ h.lawful ep (by simp [ApiSpec.endpoints, he])⟩

theorem ofEndpoint {S_in S_out : Type} {ep : Endpoint S_in S_out}
    (h : (ApiSpec.endpoint ep).Lawful) : ep.Lawful :=
  h.lawful ep (by simp [ApiSpec.endpoints])

instance instEmpty {S_in S_out : Type} :
    (ApiSpec.empty (S_in := S_in) (S_out := S_out)).Lawful where
  lawful _ h := by simp [ApiSpec.endpoints] at h

instance instEndpoint {S_in S_out : Type} (ep : Endpoint S_in S_out) [h : ep.Lawful] :
    (ApiSpec.endpoint ep).Lawful where
  lawful ep' hmem := by
    simp only [ApiSpec.endpoints, List.mem_singleton] at hmem
    exact hmem ▸ h

instance instAlt {S_in S_out : Type} (l r : ApiSpec S_in S_out) [hl : l.Lawful] [hr : r.Lawful] :
    (ApiSpec.alt l r).Lawful where
  lawful ep hmem := by
    simp only [ApiSpec.endpoints, List.mem_append] at hmem
    exact hmem.elim (hl.lawful ep) (hr.lawful ep)

/-- Focusing an `ApiSpec` preserves `ApiSpec.Lawful`. -/
instance focus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q)
    (api : ApiSpec S_in S_out) [h : api.Lawful] : (api.focus preview update).Lawful where
  lawful _ hmem := by
    rcases List.mem_map.mp (ApiSpec.endpoints_focus preview update api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact @Endpoint.Lawful.focus _ _ _ _ preview update ep (h.lawful ep hep)

/-- Prepending a literal segment to an `ApiSpec` preserves `ApiSpec.Lawful`. -/
instance prefixSeg {S_in S_out : Type} (seg : String)
    (api : ApiSpec S_in S_out) [h : api.Lawful] : (api.prefixSeg seg).Lawful where
  lawful _ hmem := by
    rcases List.mem_map.mp (ApiSpec.endpoints_prefixSeg seg api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact Endpoint.Lawful.prependLit seg (h.lawful ep hep)

/-- Prepending a lawful `RoutePart` to an `ApiSpec` preserves `ApiSpec.Lawful`. -/
instance prefixPart {S_in S_out : Type} (part : RoutePart) [hp : part.Lawful]
    (api : ApiSpec S_in S_out) [h : api.Lawful] : (api.prefixPart part).Lawful where
  lawful _ hmem := by
    rcases List.mem_map.mp (ApiSpec.endpoints_prefixPart part api ▸ hmem) with ⟨ep, hep, rfl⟩
    exact Endpoint.Lawful.prependPart hp (h.lawful ep hep)

/-- Prepending a list of literal segments to an `ApiSpec` preserves `ApiSpec.Lawful`. -/
instance prefixPath {S_in S_out : Type} (segs : List String)
    (api : ApiSpec S_in S_out) [h : api.Lawful] : (api.prefixPath segs).Lawful := by
  induction segs with
  | nil => exact h
  | cons seg rest ih => exact @prefixSeg S_in S_out seg (api.prefixPath rest) ih

end ApiSpec.Lawful

/-- Discharge `ApiSpec.Lawful` goals of arbitrary size by decomposing structural `ApiSpec`
combinators so each leaf endpoint runs an independent typeclass search (avoiding `maxSize` limits
on large APIs). -/
macro (name := tacticApiLawful) "api_lawful" : tactic =>
  `(tactic| (
    repeat first
      | apply PolyFunServer.Api.ApiSpec.Lawful.instAlt
      | apply PolyFunServer.Api.ApiSpec.Lawful.focus
      | apply PolyFunServer.Api.ApiSpec.Lawful.prefixSeg
      | apply PolyFunServer.Api.ApiSpec.Lawful.prefixPart
      | apply PolyFunServer.Api.ApiSpec.Lawful.prefixPath
    all_goals infer_instance))

/-! ## Well-formedness predicates -/

namespace ApiSpec

/-- Decidable well-formedness for a flat list of endpoints: each endpoint has
well-formed request parts and all `(method, pathPattern)` patterns are pairwise disjoint. -/
def endpointsWF {S_in S_out : Type} (eps : List (Endpoint S_in S_out)) : Bool :=
  eps.all (fun ep ↦ RequestSpec.partsWF ep.parts) &&
    decide ((eps.map RoutePattern.ofEndpoint).Pairwise (fun a b ↦ RoutePattern.disjoint a b))

private theorem endpointsWF_sublist {S_in S_out : Type} {l₁ l₂ : List (Endpoint S_in S_out)}
    (hsub : l₁.Sublist l₂) (hwf : endpointsWF l₂ = true) : endpointsWF l₁ = true := by
  simp only [endpointsWF, Bool.and_eq_true, List.all_eq_true] at hwf ⊢
  exact ⟨fun ep hep ↦ hwf.1 ep (hsub.subset hep),
    decide_eq_true ((of_decide_eq_true hwf.2).sublist (hsub.map _))⟩

@[simp] theorem activeEndpoints_alt {S_in S_out : Type} (l r : ApiSpec S_in S_out) (s : S_in) :
    (ApiSpec.alt l r).activeEndpoints s = l.activeEndpoints s ++ r.activeEndpoints s := by
  simp [activeEndpoints, endpoints, List.filter_append]

/-- State-aware route well-formedness at state `s`: every active endpoint at `s` has
well-formed request parts and all active endpoints at `s` have pairwise disjoint
`(method, pathPattern)` patterns. -/
def WellFormedAt {S_in S_out : Type} (api : ApiSpec S_in S_out) (s : S_in) : Bool :=
  endpointsWF (api.activeEndpoints s)

/-- Global route well-formedness across all endpoints regardless of state guards. -/
def GloballyWellFormed {S_in S_out : Type} (api : ApiSpec S_in S_out) : Bool :=
  endpointsWF api.endpoints

theorem wellFormedAt_of_globallyWellFormed {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (h : api.GloballyWellFormed = true) (s : S_in) :
    api.WellFormedAt s = true :=
  endpointsWF_sublist List.filter_sublist h

theorem wellFormedAt_alt_iff {S_in S_out : Type} (l r : ApiSpec S_in S_out) (s : S_in) :
    (ApiSpec.alt l r).WellFormedAt s = true ↔
      l.WellFormedAt s = true ∧ r.WellFormedAt s = true ∧
      ∀ e₁ ∈ l.activeEndpoints s, ∀ e₂ ∈ r.activeEndpoints s,
        RoutePattern.disjoint (RoutePattern.ofEndpoint e₁) (RoutePattern.ofEndpoint e₂) = true := by
  simp only [WellFormedAt, endpointsWF, activeEndpoints_alt, List.all_append,
    List.map_append, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff, List.pairwise_append,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  tauto

/-- If two sub-APIs have disjoint active sets at state `s` (at most one has any active
endpoints at `s`), their alternation preserves `WellFormedAt s` automatically. -/
theorem wellFormedAt_alt_of_disjointActive {S_in S_out : Type}
    (l r : ApiSpec S_in S_out) (s : S_in)
    (hl : l.WellFormedAt s = true) (hr : r.WellFormedAt s = true)
    (hdisj : l.activeEndpoints s = [] ∨ r.activeEndpoints s = []) :
    (ApiSpec.alt l r).WellFormedAt s = true := by
  rw [wellFormedAt_alt_iff]
  refine ⟨hl, hr, fun e₁ h₁ e₂ h₂ ↦ ?_⟩
  rcases hdisj with h | h <;> simp [h] at h₁ h₂

end ApiSpec

/-! ## Disjointness and path-matching soundness -/

theorem PathPattern.disjoint_symm : ∀ (p₁ p₂ : List PathSeg),
    PathPattern.disjoint p₁ p₂ = PathPattern.disjoint p₂ p₁
  | [], [] => rfl
  | [], .lit _ :: _ | [], .capture _ :: _ | .lit _ :: _, [] | .capture _ :: _, [] => rfl
  | .lit s₁ :: r₁, .lit s₂ :: r₂ => by
    simp only [PathPattern.disjoint, bne_comm, disjoint_symm r₁ r₂]
  | .lit _ :: r₁, .capture _ :: r₂ | .capture _ :: r₁, .lit _ :: r₂
  | .capture _ :: r₁, .capture _ :: r₂ => by
    simp only [PathPattern.disjoint, disjoint_symm r₁ r₂]

theorem RoutePattern.disjoint_symm (r₁ r₂ : RoutePattern) :
    RoutePattern.disjoint r₁ r₂ = RoutePattern.disjoint r₂ r₁ := by
  simp [RoutePattern.disjoint, ne_comm, PathPattern.disjoint_symm]

theorem PathPattern.not_matches_of_disjoint :
    ∀ {p₁ p₂ : List PathSeg} {path : List String},
      PathPattern.disjoint p₁ p₂ = true →
      PathPattern.matchesPath p₁ path = true →
      PathPattern.matchesPath p₂ path = false
  | [], [], _, hd, _ => by simp [PathPattern.disjoint] at hd
  | [], .lit _ :: _, [], _, _ | [], .capture _ :: _, [], _, _ | _ :: _, [], _ :: _, _, _ => rfl
  | [], _ :: _, _ :: _, _, hm | _ :: _, [], [], _, hm | _ :: _, _ :: _, [], _, hm => by
    simp [PathPattern.matchesPath] at hm
  | .lit s₁ :: r₁, .lit s₂ :: r₂, seg :: segs, hd, hm => by
    simp only [PathPattern.disjoint, Bool.or_eq_true, bne_iff_ne] at hd
    simp only [PathPattern.matchesPath, Bool.and_eq_true, beq_iff_eq] at hm ⊢
    rcases hd with hne | hrest
    · simp [beq_eq_false_iff_ne.mpr (hm.1 ▸ hne.symm)]
    · simp [not_matches_of_disjoint hrest hm.2]
  | .lit _ :: _, .capture _ :: _, _ :: _, hd, hm => by
    simp only [PathPattern.disjoint] at hd
    simp only [PathPattern.matchesPath, Bool.and_eq_true] at hm ⊢
    exact not_matches_of_disjoint hd hm.2
  | .capture _ :: _, .lit _ :: _, _ :: _, hd, hm => by
    simp only [PathPattern.disjoint] at hd
    simp only [PathPattern.matchesPath] at hm ⊢
    simp [not_matches_of_disjoint hd hm]
  | .capture _ :: _, .capture _ :: _, _ :: _, hd, hm => by
    simp only [PathPattern.disjoint] at hd
    simp only [PathPattern.matchesPath] at hm ⊢
    exact not_matches_of_disjoint hd hm

/-! ## Request encoding / decoding soundness -/

namespace RequestSpec

private theorem encodeParts_cons_eq (method : Std.Http.Method) (part : RoutePart)
    (rest : List RoutePart) (p : Params (part :: rest)) :
    ∃ (v : part.Param) (pr : Params rest),
      encodeParts method (part :: rest) p = encodePart part v (encodeParts method rest pr) := by
  simp only [encodeParts]
  split
  · split <;> exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

private theorem encodePart_method (part : RoutePart) (v : part.Param) (req : HttpRequest HttpBody) :
    (encodePart part v req).method = req.method := by
  cases part <;> first | rfl | (cases v <;> rfl)

theorem encodeParts_method (method : Std.Http.Method) :
    ∀ (parts : List RoutePart) (p : Params parts), (encodeParts method parts p).method = method
  | [], _ => rfl
  | part :: rest, p => by
    obtain ⟨v, pr, heq⟩ := encodeParts_cons_eq method part rest p
    rw [heq, encodePart_method, encodeParts_method]

private theorem encodePart_matchesPath (part : RoutePart) (v : part.Param)
    (rest : List RoutePart) (req : HttpRequest HttpBody)
    (h : PathPattern.matchesPath (pathPattern rest) req.path = true) :
    PathPattern.matchesPath (pathPattern (part :: rest)) (encodePart part v req).path = true := by
  cases part <;> (try cases v) <;> simp [pathPattern, encodePart, PathPattern.matchesPath, h]

theorem encodeParts_matchesPath (method : Std.Http.Method) :
    ∀ (parts : List RoutePart) (p : Params parts),
      PathPattern.matchesPath (pathPattern parts) (encodeParts method parts p).path = true
  | [], _ => rfl
  | part :: rest, p => by
    obtain ⟨v, pr, heq⟩ := encodeParts_cons_eq method part rest p
    rw [heq]
    exact encodePart_matchesPath part v rest _ (encodeParts_matchesPath method rest pr)

private theorem queryNames_cons (part : RoutePart) (rest : List RoutePart) :
    queryNames (part :: rest) = queryNames [part] ++ queryNames rest := by
  cases part <;> rfl

private theorem headerNames_cons (part : RoutePart) (rest : List RoutePart) :
    headerNames (part :: rest) = headerNames [part] ++ headerNames rest := by
  cases part <;> rfl

private theorem bodyCount_cons (part : RoutePart) (rest : List RoutePart) :
    bodyCount (part :: rest) = bodyCount [part] + bodyCount rest := by
  cases part <;> simp [bodyCount]

private theorem encodePart_lookupQuery_of_not_mem (part : RoutePart) (v : part.Param)
    (req : HttpRequest HttpBody) (k : String) (h : k ∉ queryNames [part]) :
    lookupQuery (encodePart part v req).query k = lookupQuery req.query k := by
  cases part <;> (try cases v) <;> try rfl
  all_goals
    exact lookupQuery_cons_of_ne _ _ (Ne.symm (by simpa [queryNames] using h))

private theorem encodeParts_lookupQuery_none (method : Std.Http.Method) :
    ∀ (parts : List RoutePart) (p : Params parts) (k : String),
      k ∉ queryNames parts → lookupQuery (encodeParts method parts p).query k = none
  | [], _, _, _ => rfl
  | part :: rest, p, k, h => by
    rw [queryNames_cons, List.mem_append, not_or] at h
    obtain ⟨v, pr, heq⟩ := encodeParts_cons_eq method part rest p
    rw [heq, encodePart_lookupQuery_of_not_mem part v _ k h.1,
      encodeParts_lookupQuery_none method rest pr k h.2]

private theorem encodePart_lookupHeader_of_not_mem (part : RoutePart) (v : part.Param)
    (req : HttpRequest HttpBody) (k : String) (h : normalizeHeaderName k ∉ headerNames [part]) :
    lookupHeader (encodePart part v req).headers k = lookupHeader req.headers k := by
  cases part <;> (try cases v) <;> try rfl
  all_goals
    exact lookupHeader_cons_of_ne _ _ (by
      simp only [normalizeHeaderName, asciiToLower_idem]
      exact Ne.symm (by simpa [headerNames, normalizeHeaderName] using h))

private theorem encodeParts_lookupHeader_none (method : Std.Http.Method) :
    ∀ (parts : List RoutePart) (p : Params parts) (k : String),
      normalizeHeaderName k ∉ headerNames parts →
      lookupHeader (encodeParts method parts p).headers k = none
  | [], _, _, _ => rfl
  | part :: rest, p, k, h => by
    rw [headerNames_cons, List.mem_append, not_or] at h
    obtain ⟨v, pr, heq⟩ := encodeParts_cons_eq method part rest p
    rw [heq, encodePart_lookupHeader_of_not_mem part v _ k h.1,
      encodeParts_lookupHeader_none method rest pr k h.2]

private theorem encodePart_body_of_zero (part : RoutePart) (v : part.Param)
    (req : HttpRequest HttpBody) (h : bodyCount [part] = 0) :
    (encodePart part v req).body = req.body := by
  cases part <;> simp [bodyCount] at h <;> first | rfl | (cases v <;> rfl)

private theorem decodePart_encodePart (part : RoutePart) (hl : part.Lawful)
    (v : part.Param) (reqRest req : HttpRequest HttpBody)
    (hq : ∀ k ∈ queryNames [part],
      lookupQuery req.query k = lookupQuery (encodePart part v reqRest).query k)
    (hqEmpty : ∀ k ∈ queryNames [part], lookupQuery reqRest.query k = none)
    (hh : ∀ k, normalizeHeaderName k ∈ headerNames [part] →
      lookupHeader req.headers k = lookupHeader (encodePart part v reqRest).headers k)
    (hhEmpty : ∀ k, normalizeHeaderName k ∈ headerNames [part] →
      lookupHeader reqRest.headers k = none)
    (hb : bodyCount [part] > 0 → req.body = (encodePart part v reqRest).body) :
    decodePart part (encodePart part v reqRest).path req = .ok (v, reqRest.path) := by
  cases part with
  | lit _ => cases v; simp [encodePart, decodePart]
  | capture _ α codec =>
    simp [encodePart, decodePart,
      @LawfulHasAtom.decodeText_encodeText α codec hl.lawful, Except.map]
  | queryParam name α codec =>
    have hqk := hq name (by simp [queryNames])
    cases v with
    | none => simp [encodePart, decodePart, hqk, hqEmpty name (by simp [queryNames])]
    | some _ =>
      simp [encodePart, decodePart, hqk, @LawfulHasAtom.decodeText_encodeText α codec hl.lawful,
        Except.map]
  | queryParamReq name α codec =>
    simp [encodePart, decodePart, hq name (by simp [queryNames]),
      @LawfulHasAtom.decodeText_encodeText α codec hl.lawful, Except.map]
  | queryFlag name =>
    have hqk := hq name (by simp [queryNames])
    cases v with
    | false => simp [encodePart, decodePart, hasQueryFlag, hqk, hqEmpty name (by simp [queryNames])]
    | true => simp [encodePart, decodePart, hasQueryFlag, hqk]
  | header name α codec =>
    have hhk := hh name (by simp [headerNames])
    cases v with
    | none => simp [encodePart, decodePart, hhk, hhEmpty name (by simp [headerNames])]
    | some _ =>
      simp [encodePart, decodePart, hhk, @LawfulHasAtom.decodeText_encodeText α codec hl.lawful,
        Except.map]
  | headerReq name α codec =>
    simp [encodePart, decodePart, hh name (by simp [headerNames]),
      @LawfulHasAtom.decodeText_encodeText α codec hl.lawful, Except.map]
  | jsonBody α codec =>
    simp [encodePart, decodePart, hb (by simp [bodyCount]),
      @LawfulHasSchema.decodeJson_encodeJson α codec hl.lawful, Except.map]
  | rawBody _ =>
    simp [encodePart, decodePart, hb (by simp [bodyCount])]

private theorem partsWF_cons {part : RoutePart} {rest : List RoutePart}
    (hwf : partsWF (part :: rest) = true) :
    partsWF rest = true ∧
      (∀ k ∈ queryNames [part], k ∉ queryNames rest) ∧
      (∀ k ∈ headerNames [part], k ∉ headerNames rest) ∧
      bodyCount [part] + bodyCount rest ≤ 1 := by
  rw [partsWF, queryNames_cons, headerNames_cons, bodyCount_cons] at hwf
  simp only [List.pairwise_append, Bool.and_eq_true, decide_eq_true_iff] at hwf
  rcases hwf with ⟨⟨⟨_, hqR, hqD⟩, ⟨_, hhR, hhD⟩⟩, hbc⟩
  exact ⟨by simp only [partsWF, Bool.and_eq_true, decide_eq_true_iff]; exact ⟨⟨hqR, hhR⟩, by omega⟩,
    fun k hk hm ↦ hqD k hk k hm rfl,
    fun k hk hm ↦ hhD k hk k hm rfl, hbc⟩

private theorem decodeParts_encodeParts_aux (method : Std.Http.Method) :
    ∀ (parts : List RoutePart), LawfulParts parts → partsWF parts = true →
      ∀ (p : Params parts) (req : HttpRequest HttpBody),
      (∀ k ∈ queryNames parts, lookupQuery req.query k =
        lookupQuery (encodeParts method parts p).query k) →
      (∀ k, normalizeHeaderName k ∈ headerNames parts →
        lookupHeader req.headers k = lookupHeader (encodeParts method parts p).headers k) →
      (bodyCount parts > 0 → req.body = (encodeParts method parts p).body) →
      decodeParts parts (encodeParts method parts p).path req = .ok p
  | [], _, _, PUnit.unit, _, _, _, _ => rfl
  | part :: rest, hlParts, hwf, p, req, hq, hh, hb => by
    have hl1 : part.Lawful := hlParts.head
    have hlr : LawfulParts rest := hlParts.tail
    obtain ⟨hwfRest, hqDisj, hhDisj, hbc⟩ := partsWF_cons hwf
    have hstep : ∀ (v : part.Param) (pr : Params rest),
        let reqRest := encodeParts method rest pr
        let reqFull := encodePart part v reqRest
        (∀ k ∈ queryNames (part :: rest),
          lookupQuery req.query k = lookupQuery reqFull.query k) →
        (∀ k, normalizeHeaderName k ∈ headerNames (part :: rest) →
          lookupHeader req.headers k = lookupHeader reqFull.headers k) →
        (bodyCount (part :: rest) > 0 → req.body = reqFull.body) →
        decodePart part reqFull.path req = .ok (v, reqRest.path) ∧
          decodeParts rest reqRest.path req = .ok pr := by
      intro v pr reqRest reqFull hqf hhf hbf
      refine ⟨decodePart_encodePart part hl1 v reqRest req
        (fun k hk ↦ hqf k (by rw [queryNames_cons]; exact List.mem_append_left _ hk))
        (fun k hk ↦ encodeParts_lookupQuery_none method rest pr k (hqDisj k hk))
        (fun k hk ↦ hhf k (by rw [headerNames_cons]; exact List.mem_append_left _ hk))
        (fun k hk ↦ encodeParts_lookupHeader_none method rest pr k (hhDisj _ hk))
        (fun hpos ↦ hbf (by rw [bodyCount_cons]; omega)),
        decodeParts_encodeParts_aux method rest hlr hwfRest pr req
          (fun k hk ↦ (hqf k (by rw [queryNames_cons]; exact List.mem_append_right _ hk)).trans
            (encodePart_lookupQuery_of_not_mem part v reqRest k fun hm ↦ hqDisj k hm hk))
          (fun k hk ↦ (hhf k (by rw [headerNames_cons]; exact List.mem_append_right _ hk)).trans
            (encodePart_lookupHeader_of_not_mem part v reqRest k fun hm ↦ hhDisj _ hm hk))
          (fun hpos ↦ by
            rw [← encodePart_body_of_zero part v reqRest (by omega)]
            exact hbf (by rw [bodyCount_cons]; omega))⟩
    by_cases hp : part.hasParam
    · by_cases hrest : hasAnyParam rest <;> (
        simp only [encodeParts, decodeParts, hp, hrest, ↓reduceDIte] at hq hh hb ⊢
        obtain ⟨h1, h2⟩ := hstep _ _ hq hh hb
        simp [h1, h2, bind, Except.bind, pure, Except.pure, cast_cast])
    · simp only [encodeParts, decodeParts, hp] at hq hh hb ⊢
      obtain ⟨h1, h2⟩ := hstep _ _ hq hh hb
      simp [h1, h2, bind, Except.bind, pure, Except.pure, cast_cast]

/-- Decoding an encoded request always recovers the exact typed request parameters
when every part codec is lawful and `partsWF parts = true`. -/
theorem decodeParts_encodeParts (method : Std.Http.Method) (parts : List RoutePart)
    (hl : LawfulParts parts) (hwf : partsWF parts = true) (p : Params parts) :
    decodeParts parts (encodeParts method parts p).path (encodeParts method parts p) = .ok p :=
  decodeParts_encodeParts_aux method parts hl hwf p (encodeParts method parts p)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)

end RequestSpec

/-! ## Endpoint and API routing round-trip theorems -/

private theorem MatchResult.orElse_ne_ok {α : Type} {x y : MatchResult α}
    (hx : ∀ a, x ≠ .ok a) (hy : ∀ b, y ≠ .ok b) : ∀ c, x.orElse y ≠ .ok c := by
  intro c
  cases x with
  | ok a => exact absurd rfl (hx a)
  | badRequest _ | methodNotAllowed _ | notFound =>
    cases y with
    | ok b => exact absurd rfl (hy b)
    | badRequest _ | methodNotAllowed _ | notFound => simp [MatchResult.orElse]

theorem Endpoint.matchRequestAt_encodeRequest {S_in S_out : Type}
    (ep : Endpoint S_in S_out) (hl : ep.Lawful) (hwf : RequestSpec.partsWF ep.parts = true)
    (s : S_in) (req : ep.toTransitionSpec.Req s) :
    ep.matchRequestAt s (ep.encodeRequest req.2) = .ok req := by
  rcases req with ⟨⟨c, hc⟩, p⟩
  unfold Endpoint.matchRequestAt Endpoint.encodeRequest
  split
  · rename_i hnone; simp [hc] at hnone
  · rename_i c' hc'
    have hceq : c' = c := Option.some.inj (hc'.symm.trans hc)
    subst hceq
    simp only [RequestSpec.encodeParts_matchesPath, RequestSpec.encodeParts_method,
      ↓reduceIte, RequestSpec.decodeParts_encodeParts ep.method ep.parts hl.partsLawful hwf p]

private theorem Endpoint.matchRequestAt_not_ok_of_disjoint {S_in S_out : Type}
    (ep : Endpoint S_in S_out) (s : S_in) (req : HttpRequest HttpBody)
    (p0 : RoutePattern)
    (hmatch0 : req.method = p0.1 ∧ PathPattern.matchesPath p0.2 req.path = true)
    (hdisj : RoutePattern.disjoint p0 (RoutePattern.ofEndpoint ep) = true) :
    ∀ r, ep.matchRequestAt s req ≠ .ok r := by
  intro r hok
  unfold Endpoint.matchRequestAt at hok
  split at hok <;> try cases hok
  split at hok <;> try cases hok
  rename_i hpath
  split at hok <;> try cases hok
  rename_i hmeth
  simp only [RoutePattern.disjoint, RoutePattern.ofEndpoint, Bool.or_eq_true] at hdisj
  rcases hdisj with hne | hpd
  · exact of_decide_eq_true hne (hmatch0.1.symm.trans hmeth)
  · exact Bool.false_ne_true
      ((PathPattern.not_matches_of_disjoint hpd hmatch0.2).symm.trans hpath)

private theorem ApiSpec.matchRequestAt_not_ok_of_disjoint {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody) (p0 : RoutePattern),
      (req.method = p0.1 ∧ PathPattern.matchesPath p0.2 req.path = true) →
      (∀ ep ∈ api.activeEndpoints s,
        RoutePattern.disjoint p0 (RoutePattern.ofEndpoint ep) = true) →
      ∀ r, api.matchRequestAt s req ≠ .ok r
  | .empty, _, _, _, _, _, r => nomatch r
  | .endpoint ep, s, req, p0, hm0, hall, x => by
    change ep.matchRequestAt s req ≠ .ok x
    cases hc : ep.guard.check s with
    | none =>
      dsimp only [Endpoint.matchRequestAt]
      split
      · simp
      · rename_i c hc'; simp [hc] at hc'
    | some c =>
      exact ep.matchRequestAt_not_ok_of_disjoint s req p0 hm0
        (hall ep (by simp [ApiSpec.activeEndpoints, ApiSpec.endpoints, hc])) x
  | .alt l r, s, req, p0, hm0, hall, x => by
    refine MatchResult.orElse_ne_ok ?_ ?_ x
    · intro a h
      cases h' : l.matchRequestAt s req with
      | ok a' =>
        exact matchRequestAt_not_ok_of_disjoint l s req p0 hm0
          (fun ep he ↦ hall ep (by simp [he])) a' h'
      | _ => simp [h', MatchResult.map] at h
    · intro b h
      cases h' : r.matchRequestAt s req with
      | ok b' =>
        exact matchRequestAt_not_ok_of_disjoint r s req p0 hm0
          (fun ep he ↦ hall ep (by simp [he])) b' h'
      | _ => simp [h', MatchResult.map] at h

private theorem ApiSpec.encodeRequestAt_pattern {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in) (req : api.toTransitionSpec.Req s),
      ∃ ep ∈ api.activeEndpoints s,
        (api.encodeRequestAt s req).method = (RoutePattern.ofEndpoint ep).1 ∧
        PathPattern.matchesPath (RoutePattern.ofEndpoint ep).2 (api.encodeRequestAt s req).path =
          true
  | .empty, _, e => nomatch e
  | .endpoint ep, s, ⟨⟨_, hc⟩, p⟩ =>
    ⟨ep, by simp [ApiSpec.activeEndpoints, ApiSpec.endpoints, hc],
      RequestSpec.encodeParts_method ep.method ep.parts p,
      RequestSpec.encodeParts_matchesPath ep.method ep.parts p⟩
  | .alt l _, s, .inl req => by
    obtain ⟨ep, hmem, hm, hp⟩ := encodeRequestAt_pattern l s req
    exact ⟨ep, by simp [hmem], hm, hp⟩
  | .alt _ r, s, .inr req => by
    obtain ⟨ep, hmem, hm, hp⟩ := encodeRequestAt_pattern r s req
    exact ⟨ep, by simp [hmem], hm, hp⟩

/-- Matching an encoded request at state `s` always recovers the exact typed request
whenever `api` is lawful and well-formed at state `s`. -/
theorem ApiSpec.matchRequestAt_encodeRequestAt {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out), api.Lawful →
      ∀ (s : S_in), api.WellFormedAt s = true →
      ∀ (req : api.toTransitionSpec.Req s),
        api.matchRequestAt s (api.encodeRequestAt s req) = .ok req
  | .empty, _, _, _, e => nomatch e
  | .endpoint ep, hl, s, hwf, req => by
    have hparts : RequestSpec.partsWF ep.parts = true := by
      rcases req with ⟨⟨_, hc⟩, _⟩
      simpa [ApiSpec.WellFormedAt, ApiSpec.endpointsWF, ApiSpec.activeEndpoints,
        ApiSpec.endpoints, hc] using hwf
    exact ep.matchRequestAt_encodeRequest (ApiSpec.Lawful.ofEndpoint hl) hparts s req
  | .alt l _, hl, s, hwf, .inl req => by
    rw [ApiSpec.wellFormedAt_alt_iff] at hwf
    simp only [ApiSpec.matchRequestAt, ApiSpec.encodeRequestAt,
      matchRequestAt_encodeRequestAt l (ApiSpec.Lawful.left hl) s hwf.1 req,
      MatchResult.map, MatchResult.orElse]
    rfl
  | .alt l r, hl, s, hwf, .inr req => by
    rw [ApiSpec.wellFormedAt_alt_iff] at hwf
    obtain ⟨ep, hmem, hm, hp⟩ := encodeRequestAt_pattern r s req
    have hnoL := matchRequestAt_not_ok_of_disjoint l s (r.encodeRequestAt s req)
      (RoutePattern.ofEndpoint ep) ⟨hm, hp⟩
      (fun e₁ h₁ ↦ (RoutePattern.disjoint_symm _ _).symm ▸ hwf.2.2 e₁ h₁ ep hmem)
    have hR := matchRequestAt_encodeRequestAt r (ApiSpec.Lawful.right hl) s hwf.2.1 req
    simp only [ApiSpec.matchRequestAt, ApiSpec.encodeRequestAt, hR, MatchResult.map]
    cases hl' : l.matchRequestAt s (r.encodeRequestAt s req) with
    | ok a => exact absurd hl' (hnoL a)
    | _ => rfl

/-- Decoding an encoded response always recovers the exact typed (possibly refined) response. -/
theorem ApiSpec.decodeResponseAt_encodeResponseAt {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out), api.Lawful →
      ∀ (s : S_in) (req : api.toTransitionSpec.Req s) (resp : api.toTransitionSpec.Resp s req),
        api.decodeResponseAt s req (api.encodeResponseAt s req resp) = .ok resp
  | .empty, _, _, e, _ => nomatch e
  | .endpoint ep, hl, _, ⟨⟨c, _⟩, p⟩, resp => by
    have hlep := ApiSpec.Lawful.ofEndpoint hl
    simp only [ApiSpec.decodeResponseAt, ApiSpec.encodeResponseAt,
      Endpoint.decodeResponse, Endpoint.encodeResponse,
      @LawfulHttpResponseCodec.decode_encode ep.status ep.RawResp ep.respCodec hlep.respCodecLawful,
      bind, Except.bind]
    exact hlep.refine_roundtrip c p resp
  | .alt l _, hl, s, .inl req, resp =>
    decodeResponseAt_encodeResponseAt l (ApiSpec.Lawful.left hl) s req resp
  | .alt _ r, hl, s, .inr req, resp =>
    decodeResponseAt_encodeResponseAt r (ApiSpec.Lawful.right hl) s req resp

/-! ## Stateless HTTP middleware soundness and charge bounds -/

/-- **End-to-end stateless HTTP adapter round-trip theorem.** For any lawful,
well-formed stateless API `api`, composing `httpClient api` with `httpServer api`
recovers the application server's exact response on every typed request. -/
theorem httpClient_apply_httpServer {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec PUnit PUnit) (hl : api.Lawful) (hwf : api.WellFormedAt PUnit.unit = true)
    (srv : Handler m api.toPFunctor) (req : api.toPFunctor.A) :
    ((httpClient api).andThen (httpServer api)).apply srv req = Except.ok <$> srv req := by
  rw [Middleware.apply_andThen]
  simp only [Middleware.apply, Handler.comp_apply, httpClient_apply, httpServer_apply,
    FreeM.liftM_liftBind, bind_assoc,
    ApiSpec.matchRequestAt_encodeRequestAt api hl PUnit.unit hwf req, MatchResult.toExcept]
  rw [← bind_pure_comp]
  congr 1
  funext x
  simp [ApiSpec.decodeResponseAt_encodeResponseAt api hl PUnit.unit req x]

/-- `httpServer` invokes the underlying typed API handler at most once per HTTP request. -/
theorem httpServer_withinCharge (api : ApiSpec PUnit PUnit) :
    (httpServer api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  cases h : (api.matchRequestAt PUnit.unit req).toExcept with
  | error _ => simp [httpServer_apply, h]
  | ok _ =>
    simp only [httpServer_apply, h]
    exact ⟨Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩

/-- `httpServerExcept` invokes the underlying typed API handler at most once per HTTP request. -/
theorem httpServerExcept_withinCharge (api : ApiSpec PUnit PUnit) :
    (httpServerExcept api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  cases h : (api.matchRequestAt PUnit.unit req).toExcept with
  | error _ => simp [httpServerExcept_apply, h]
  | ok _ =>
    simp only [httpServerExcept_apply, h]
    exact ⟨Nat.le_refl _, fun
      | .error _ => Nat.le_refl _
      | .ok _ => Nat.le_refl _⟩

/-- `httpClient` invokes the underlying HTTP wire transport exactly once per typed request. -/
theorem httpClient_withinCharge (api : ApiSpec PUnit PUnit) :
    (httpClient api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  simp only [httpClient_apply]
  refine ⟨Nat.le_refl _, fun resp ↦ ?_⟩
  dsimp only
  cases api.decodeResponseAt PUnit.unit req resp <;> exact Nat.le_refl _

/-- End-to-end round-trip for `httpServerExcept` when the handler succeeds (`Except.ok`). -/
theorem httpClient_apply_httpServerExcept_ok {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec PUnit PUnit) (hl : api.Lawful) (hwf : api.WellFormedAt PUnit.unit = true)
    (srv : Handler m (api.toPFunctor.withExcept HttpError)) (req : api.toPFunctor.A)
    (val : api.toPFunctor.B req) (hok : srv req = pure (.ok val)) :
    ((httpClient api).andThen (httpServerExcept api)).apply srv req = pure (.ok val) := by
  rw [Middleware.apply_andThen]
  simp [Middleware.apply, Handler.comp_apply, httpClient_apply, httpServerExcept_apply,
    ApiSpec.matchRequestAt_encodeRequestAt api hl PUnit.unit hwf req,
    MatchResult.toExcept, hok, ApiSpec.decodeResponseAt_encodeResponseAt api hl PUnit.unit req val]

/-! ## Lens equivalence between `Endpoint.focus` and `TransitionSpec.focus` -/

/-- Forward `IPFunctor.Lens` from `(ep.focus preview update).toTransitionSpec` to
`(ep.toTransitionSpec.focus preview update)`. -/
def Endpoint.focusToCoreLens {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q) (ep : Endpoint S_in S_out) :
    IPFunctor.Lens (ep.focus preview update).toTransitionSpec.toIPFunctor
      (ep.toTransitionSpec.focus preview update).toIPFunctor where
  toFunA _ req :=
    let s := StateGuard.preimagePreview preview ep.guard req.1.property
    ⟨s,
      ⟨StateGuard.preimage_Ctx preview ep.guard ▸ req.1.val,
        (StateGuard.preimage_check_eq_some_iff preview ep.guard s.property
          req.1.val).mp req.1.property⟩,
      req.2⟩
  toFunB _ _ resp := resp
  src_eq _ _ _ := rfl

/-- Backward `IPFunctor.Lens` from `(ep.toTransitionSpec.focus preview update)` to
`(ep.focus preview update).toTransitionSpec`. -/
def Endpoint.coreToFocusLens {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q) (ep : Endpoint S_in S_out) :
    IPFunctor.Lens (ep.toTransitionSpec.focus preview update).toIPFunctor
      (ep.focus preview update).toTransitionSpec.toIPFunctor := by
  rcases ep with ⟨guard, parts, method, status, RawResp, respCodec, Resp,
    encodeResp, decodeResp, usage, next⟩
  cases guard <;>
    exact
      { toFunA := fun _ req ↦
          ⟨⟨req.2.1.val,
            (StateGuard.preimage_check_eq_some_iff preview _ req.1.property _).mpr
              req.2.1.property⟩, req.2.2⟩
        toFunB := fun _ _ resp ↦ resp
        src_eq := fun ps ⟨⟨sIn, hp⟩, ⟨⟨c, hc⟩, p⟩⟩ resp ↦ by
          dsimp only [Endpoint.focus, Endpoint.toTransitionSpec, TransitionSpec.focus,
            IPFunctor.focus]
          congr 1
          generalize_proofs _ h2 h3
          have hs := StateGuard.preimagePreview_val_of_eq preview _ hp h2
          revert h3
          rw [hs]
          intro _
          rfl }

private theorem eqRec_id_heq {α : Type} {F : α → Type} {a b : α} (h : a = b) (x : F b) :
    HEq (Eq.rec (motive := fun y _ ↦ F y → F a) id h x) x := by
  subst h; rfl

open scoped IPFunctor.Lens in
/-- Verified `IPFunctor.Lens.Equiv` (`≃ₗ`) identifying
`(ep.focus preview update).toTransitionSpec.toIPFunctor` with
`(ep.toTransitionSpec.focus preview update).toIPFunctor`. -/
def Endpoint.focusLensEquiv {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q) (ep : Endpoint S_in S_out) :
    (ep.focus preview update).toTransitionSpec.toIPFunctor ≃ₗ
      (ep.toTransitionSpec.focus preview update).toIPFunctor where
  toLens := ep.focusToCoreLens preview update
  invLens := ep.coreToFocusLens preview update
  left_inv := by
    rcases ep with ⟨guard, parts, method, status, RawResp, respCodec, Resp,
      encodeResp, decodeResp, usage, next⟩
    cases guard <;> (ext ps req <;> rfl)
  right_inv := by
    rcases ep with ⟨guard, parts, method, status, RawResp, respCodec, Resp,
      encodeResp, decodeResp, usage, next⟩
    cases guard <;> (
      ext ps req
      · rcases req with ⟨⟨sIn, hp⟩, ⟨⟨c, hc⟩, p⟩⟩
        dsimp only [IPFunctor.Lens.comp, IPFunctor.Lens.id, Function.comp, id,
          focusToCoreLens, coreToFocusLens]
        generalize_proofs h1 h2
        have hs : StateGuard.preimagePreview preview _ h1 = ⟨sIn, hp⟩ :=
          Subtype.ext (StateGuard.preimagePreview_val_of_eq preview _ hp h1)
        generalize StateGuard.preimagePreview preview _ h1 = s' at hs h2 ⊢
        subst hs
        rfl
      · dsimp only [IPFunctor.Lens.comp, IPFunctor.Lens.id, Function.comp,
          focusToCoreLens, coreToFocusLens]
        exact eq_of_heq (eqRec_id_heq _ _).symm)

/-- `Endpoint.focus` preserves `TransitionSpec.usage` across `Endpoint.focusLensEquiv`. -/
theorem Endpoint.focus_usage_eq {S_in S_out P Q : Type}
    (preview : P → Option S_in) (update : P → S_out → Q) (ep : Endpoint S_in S_out)
    (ps : P) (req : (ep.focus preview update).toTransitionSpec.Req ps) :
    (ep.focus preview update).toTransitionSpec.usage ps req =
      (ep.toTransitionSpec.focus preview update).usage ps
        ((ep.focusLensEquiv preview update).toLens.toFunA ps req) :=
  rfl

end PolyFunServer.Api
