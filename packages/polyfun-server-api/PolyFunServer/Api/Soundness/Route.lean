module

public import PolyFunServer.Api.Soundness.Parts

/-!
# Endpoint and API routing soundness

Defines `Endpoint.Lawful`, `ApiSpec.Lawful`, `api_lawful`, `ApiSpec.WellFormedAt`,
`ApiSpec.GloballyWellFormed`, and proves `ApiSpec.matchRequestAt_encodeRequestAt` and
`ApiSpec.decodeResponseAt_encodeResponseAt`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Core PolyFunServer.Schema

/-! ## Endpoint and API lawfulness -/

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
`consumeOnOk`, `spawn`, `spawnWithParams`, and `spawnOnOk`) preserves `Endpoint.Lawful`. -/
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
combinators so each leaf endpoint runs an independent typeclass search. -/
macro (name := tacticApiLawful) "api_lawful" : tactic =>
  `(tactic| (
    try dsimp only [api_spec_simp]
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
    have hpp : RequestSpec.pathPatternWF (RequestSpec.pathPattern ep.parts) = true :=
      RequestSpec.partsWF_pathPatternWF hwf
    simp only [RequestSpec.encodeParts_matchesPath ep.method ep.parts hpp,
      RequestSpec.encodeParts_method, ↓reduceIte,
      RequestSpec.decodeParts_encodeParts ep.method ep.parts hl.partsLawful hwf p]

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
    ∀ (api : ApiSpec S_in S_out) (s : S_in), api.WellFormedAt s = true →
      ∀ (req : api.toTransitionSpec.Req s),
      ∃ ep ∈ api.activeEndpoints s,
        (api.encodeRequestAt s req).method = (RoutePattern.ofEndpoint ep).1 ∧
        PathPattern.matchesPath (RoutePattern.ofEndpoint ep).2 (api.encodeRequestAt s req).path =
          true
  | .empty, _, _, e => nomatch e
  | .endpoint ep, s, hwf, ⟨⟨_, hc⟩, p⟩ => by
    have hpp : RequestSpec.pathPatternWF (RequestSpec.pathPattern ep.parts) = true := by
      have hparts : RequestSpec.partsWF ep.parts = true := by
        simpa [ApiSpec.WellFormedAt, ApiSpec.endpointsWF, ApiSpec.activeEndpoints,
          ApiSpec.endpoints, hc] using hwf
      exact RequestSpec.partsWF_pathPatternWF hparts
    exact ⟨ep, by simp [ApiSpec.activeEndpoints, ApiSpec.endpoints, hc],
      RequestSpec.encodeParts_method ep.method ep.parts p,
      RequestSpec.encodeParts_matchesPath ep.method ep.parts hpp p⟩
  | .alt l _, s, hwf, .inl req => by
    rw [ApiSpec.wellFormedAt_alt_iff] at hwf
    obtain ⟨ep, hmem, hm, hp⟩ := encodeRequestAt_pattern l s hwf.1 req
    exact ⟨ep, by simp [hmem], hm, hp⟩
  | .alt _ r, s, hwf, .inr req => by
    rw [ApiSpec.wellFormedAt_alt_iff] at hwf
    obtain ⟨ep, hmem, hm, hp⟩ := encodeRequestAt_pattern r s hwf.2.1 req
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
    obtain ⟨ep, hmem, hm, hp⟩ := encodeRequestAt_pattern r s hwf.2.1 req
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

end PolyFunServer.Api
