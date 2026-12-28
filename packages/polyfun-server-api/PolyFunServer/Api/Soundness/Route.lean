module

public import PolyFunServer.Api.Route

/-!
# Endpoint and API routing soundness

Defines:
* `Endpoint.Lawful` and `ApiSpec.Lawful` (plus the `api_lawful` tactic decomposing `ApiSpec`
  combinators and `@[api_spec_simp]` group unfoldings).
* `ApiSpec.WellFormedAt`, `ApiSpec.GloballyWellFormed`, and `ApiSpec.DisjointWith`.
* Public witness lemmas (`ApiSpec.matchRequestAt_witness`,
  `ApiSpec.matchRequestAt_not_matched_of_disjoint`) reused by `Auth.Http.Mount`.
* `ApiSpec.matchRequestAt_encodeRequestAt` and `ApiSpec.decodeResponseAt_encodeResponseAt`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Core PolyFunServer.Schema

/-! ## Endpoint and API lawfulness -/

/-- Lawfulness of an `Endpoint`: lawful request parts and lawful response codecs for every
`(state, params)` pair. -/
class Endpoint.Lawful {S_in S_out : Type} (ep : Endpoint S_in S_out) : Prop where
  /-- All request part codecs satisfy `RoutePart.Lawful`. -/
  partsLawful : RequestSpec.LawfulParts ep.parts
  /-- The response codec bundle is lawful. -/
  respCodecLawful : ep.respCodec.Lawful

/-- Structural lawfulness of an `ApiSpec` across all 6 constructors. -/
class ApiSpec.Lawful {S_in S_out : Type} (api : ApiSpec S_in S_out) : Prop where
  /-- Every mounted leaf endpoint in `api` is lawful. -/
  lawful : ∀ m ∈ api.endpoints, m.ep.Lawful

namespace Endpoint.Lawful

/-- Project lawfulness of an endpoint's response codec at a specific `(s, p)`. -/
theorem respCodecAtLawful {S_in S_out : Type} {ep : Endpoint S_in S_out} (h : ep.Lawful)
    (s : S_in) (p : RequestSpec.Params ep.parts) :
    @LawfulHttpResponseCodec ep.status (ep.Resp s p) (ep.respCodec.at s p) :=
  h.respCodecLawful.at s p

/-- Any endpoint built with `Verb`/`Get`/`Post`/`Put`/`Patch`/`Delete` and a `LawfulEndpointResp`
is automatically lawful. -/
instance instVerb {S : Type} (method : Std.Http.Method) {Spec : Type 1} (spec : Spec)
    {st : Std.Http.Status} [cp : DefaultCtxPass S] [er : EndpointResp S spec st]
    [hl : LawfulEndpointResp S spec] :
    (Verb (S := S) method spec).Lawful where
  partsLawful := inferInstance
  respCodecLawful := RespFamily.Codec.Lawful.comapParams (fun _ ↦ PUnit.unit) hl.lawful

/-- Prepending a literal segment preserves `Endpoint.Lawful`. -/
instance prependLit {S_in S_out : Type} (seg : String) (ep : Endpoint S_in S_out)
    [h : ep.Lawful] : (ep.prependLit seg).Lawful where
  partsLawful := @RequestSpec.LawfulParts.instCons (.lit seg) ep.parts inferInstance h.partsLawful
  respCodecLawful := h.respCodecLawful

/-- Prepending a lawful `RoutePart` preserves `Endpoint.Lawful`. -/
instance prependPart {S_in S_out : Type} (part : RoutePart) [hp : part.Lawful]
    (ep : Endpoint S_in S_out) [h : ep.Lawful] : (ep.prependPart part).Lawful where
  partsLawful := @RequestSpec.LawfulParts.instCons part ep.parts hp h.partsLawful
  respCodecLawful :=
    RespFamily.Codec.Lawful.comapParams (RequestSpec.tailParams part ep.parts) h.respCodecLawful

/-- Attaching a summary preserves `Endpoint.Lawful`. -/
instance withSummary {S_in S_out : Type} (doc : String) (ep : Endpoint S_in S_out)
    [h : ep.Lawful] : (ep.withSummary doc).Lawful where
  partsLawful := h.partsLawful
  respCodecLawful := h.respCodecLawful

/-- Refining an endpoint response by a decidable predicate preserves `Endpoint.Lawful`. -/
instance refine {S_in S_out : Type} (ep : Endpoint S_in S_out) [h : ep.Lawful]
    (P : (s : S_in) → (p : RequestSpec.Params ep.parts) → ep.Resp s p → Prop)
    [∀ s p, DecidablePred (P s p)] : (ep.refine P).Lawful where
  partsLawful := h.partsLawful
  respCodecLawful s p := LawfulHttpResponseCodec.refine (ep.respCodec.at s p)
    (h.respCodecLawful.at s p) (P s p)

/-- Transition wrappers (`consume*`, `spawn*`) preserve `Endpoint.Lawful`. -/
instance (priority := low) instPreserveTransition {S_in S_out S_out' : Type}
    (ep : Endpoint S_in S_out) [h : ep.Lawful]
    (tr : Transition S_in S_out' (RequestSpec.Params ep.parts) ep.Resp) :
    Endpoint.Lawful { ep with transition := tr } where
  partsLawful := h.partsLawful
  respCodecLawful := h.respCodecLawful

/-- Helper for `ApiSpec.Lawful` on `def`-bound or combinator-wrapped endpoints whose `parts`,
`status`, `respFamily`, and `respCodec` match an inner `[ep.Lawful]` endpoint. -/
instance (priority := low) instStructEq {S_in S_out' : Type}
    (cp : CtxPass S_in) (parts : List RoutePart) (method : Std.Http.Method)
    (status : Std.Http.Status) (respSchema : ResponseSchema)
    (rf : RespFamily S_in (RequestSpec.Params parts))
    (respCodec : rf.Codec status)
    (tr : Transition S_in S_out' (RequestSpec.Params parts) rf.eval)
    (summary : Option String)
    [hp : RequestSpec.LawfulParts parts]
    [hc : RespFamily.LawfulRespCodec respCodec] :
    Endpoint.Lawful
      (Endpoint.mk cp parts method status respSchema rf respCodec tr summary) where
  partsLawful := hp
  respCodecLawful := hc.lawful

end Endpoint.Lawful

namespace ApiSpec.Lawful

/-- Left branch of a lawful alternation is lawful. -/
theorem left {S_in S_out : Type} {l r : ApiSpec S_in S_out}
    (h : (ApiSpec.alt l r).Lawful) : l.Lawful :=
  ⟨fun m hm ↦ h.lawful m (by simp [ApiSpec.endpoints, hm])⟩

/-- Right branch of a lawful alternation is lawful. -/
theorem right {S_in S_out : Type} {l r : ApiSpec S_in S_out}
    (h : (ApiSpec.alt l r).Lawful) : r.Lawful :=
  ⟨fun m hm ↦ h.lawful m (by simp [ApiSpec.endpoints, hm])⟩

/-- Singleton lawful API yields a lawful endpoint. -/
theorem ofEp {S_in S_out : Type} {e : Endpoint S_in S_out}
    (h : (ApiSpec.ep e).Lawful) : e.Lawful :=
  h.lawful ⟨S_in, S_out, StateOptic.id, [], e⟩ (by simp [ApiSpec.endpoints])

/-- Inner API under a lawful `prefixPath` is lawful. -/
theorem ofPrefixPath {S_in S_out : Type} {segs : List String} {inner : ApiSpec S_in S_out}
    (h : (ApiSpec.prefixPath segs inner).Lawful) : inner.Lawful :=
  ⟨fun m hm ↦ h.lawful (m.mountPrefix segs) (by
    simp only [ApiSpec.endpoints, List.mem_map]; exact ⟨m, hm, rfl⟩)⟩

/-- Inner API under a lawful `focusOptic` is lawful. -/
theorem ofFocusOptic {S S' : Type} {p : S → Option S'} {u : S → S' → S}
    {gp : ∀ s s', p s = some s' → u s s' = s} {inner : ApiSpec S' S'}
    (h : (ApiSpec.focusOptic p u gp inner).Lawful) : inner.Lawful :=
  ⟨fun m hm ↦ h.lawful (m.mountFocus p u) (by
    simp only [ApiSpec.endpoints, List.mem_map]; exact ⟨m, hm, rfl⟩)⟩

/-- Inner API under a lawful `focus` is lawful. -/
theorem ofFocus {S_in S_out S_in' S_out' : Type}
    {p : S_in → Option S_in'} {u : S_in → S_out' → S_out} {inner : ApiSpec S_in' S_out'}
    (h : (ApiSpec.focus p u inner).Lawful) : inner.Lawful :=
  ⟨fun m hm ↦ h.lawful (m.mountFocus p u) (by
    simp only [ApiSpec.endpoints, List.mem_map]; exact ⟨m, hm, rfl⟩)⟩

instance instEmpty {S_in S_out : Type} :
    (ApiSpec.empty (S_in := S_in) (S_out := S_out)).Lawful where
  lawful _ h := by simp [ApiSpec.endpoints] at h

instance instEp {S_in S_out : Type} (e : Endpoint S_in S_out) [h : e.Lawful] :
    (ApiSpec.ep e).Lawful where
  lawful m hm := by
    simp only [ApiSpec.endpoints, List.mem_singleton] at hm
    exact hm ▸ h

instance instAlt {S_in S_out : Type} (l r : ApiSpec S_in S_out) [hl : l.Lawful] [hr : r.Lawful] :
    (ApiSpec.alt l r).Lawful where
  lawful m hm := by
    simp only [ApiSpec.endpoints, List.mem_append] at hm
    exact hm.elim (hl.lawful m) (hr.lawful m)

instance instPrefixPath {S_in S_out : Type} (segs : List String)
    (inner : ApiSpec S_in S_out) [h : inner.Lawful] :
    (ApiSpec.prefixPath segs inner).Lawful where
  lawful _ hm := by
    rcases List.mem_map.mp hm with ⟨m, hmem, rfl⟩
    exact h.lawful m hmem

instance instFocusOptic {S S' : Type} (p : S → Option S') (u : S → S' → S)
    (gp : ∀ s s', p s = some s' → u s s' = s) (inner : ApiSpec S' S') [h : inner.Lawful] :
    (ApiSpec.focusOptic p u gp inner).Lawful where
  lawful _ hm := by
    rcases List.mem_map.mp hm with ⟨m, hmem, rfl⟩
    exact h.lawful m hmem

instance instFocus {S_in S_out S_in' S_out' : Type}
    (p : S_in → Option S_in') (u : S_in → S_out' → S_out) (inner : ApiSpec S_in' S_out')
    [h : inner.Lawful] : (ApiSpec.focus p u inner).Lawful where
  lawful _ hm := by
    rcases List.mem_map.mp hm with ⟨m, hmem, rfl⟩
    exact h.lawful m hmem

end ApiSpec.Lawful

/-- Discharge `ApiSpec.Lawful` goals of arbitrary size by decomposing structural `ApiSpec`
combinators so each leaf endpoint runs an independent typeclass search. -/
macro (name := tacticApiLawful) "api_lawful" : tactic =>
  `(tactic| (
    try dsimp only [api_spec_simp]
    repeat (any_goals first
      | refine @PolyFunServer.Api.ApiSpec.Lawful.instAlt _ _ _ _ ?_ ?_
      | refine @PolyFunServer.Api.ApiSpec.Lawful.instPrefixPath _ _ _ _ ?_
      | refine @PolyFunServer.Api.ApiSpec.Lawful.instFocusOptic _ _ _ _ _ _ ?_
      | refine @PolyFunServer.Api.ApiSpec.Lawful.instFocus _ _ _ _ _ _ _ ?_
      | refine @PolyFunServer.Api.ApiSpec.Lawful.instEp _ _ _ ?_)
    all_goals infer_instance))

/-! ## Well-formedness and disjointness predicates -/

namespace ApiSpec

/-- Decidable well-formedness for a flat list of mounted endpoints: valid request parts and
pairwise disjoint `(method, pathPattern)` patterns. -/
def endpointsWF {S_in S_out : Type} (eps : List (MountedEndpoint S_in S_out)) : Bool :=
  eps.all (fun m ↦ RequestSpec.partsWF m.parts) &&
    decide ((eps.map RoutePattern.ofMounted).Pairwise fun a b ↦ RoutePattern.disjoint a b)

private theorem endpointsWF_sublist {S_in S_out : Type}
    {l₁ l₂ : List (MountedEndpoint S_in S_out)}
    (hsub : l₁.Sublist l₂) (hwf : endpointsWF l₂ = true) : endpointsWF l₁ = true := by
  simp only [endpointsWF, Bool.and_eq_true, List.all_eq_true] at hwf ⊢
  exact ⟨fun m hm ↦ hwf.1 m (hsub.subset hm),
    decide_eq_true ((of_decide_eq_true hwf.2).sublist (hsub.map _))⟩

/-- State-aware route well-formedness at state `s`. -/
def WellFormedAt {S_in S_out : Type} (api : ApiSpec S_in S_out) (s : S_in) : Bool :=
  endpointsWF (api.activeEndpoints s)

/-- Global route well-formedness across all mounted endpoints regardless of state optics. -/
def GloballyWellFormed {S_in S_out : Type} (api : ApiSpec S_in S_out) : Bool :=
  endpointsWF api.endpoints

/-- Decidable check that two `ApiSpec`s have pairwise disjoint `(method, pathPattern)` routes. -/
def DisjointWith {S₁ S₁' S₂ S₂' : Type}
    (api₁ : ApiSpec S₁ S₁') (api₂ : ApiSpec S₂ S₂') : Bool :=
  api₁.endpoints.all fun e₁ ↦
    api₂.endpoints.all fun e₂ ↦
      RoutePattern.disjoint (RoutePattern.ofMounted e₁) (RoutePattern.ofMounted e₂)

/-- Global well-formedness implies state-local well-formedness at every state `s`. -/
theorem wellFormedAt_of_globallyWellFormed {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (h : api.GloballyWellFormed = true) (s : S_in) :
    api.WellFormedAt s = true :=
  endpointsWF_sublist List.filter_sublist h

/-- Well-formedness of an alternation splits into left, right, and cross-disjointness. -/
theorem wellFormedAt_alt_iff {S_in S_out : Type} (l r : ApiSpec S_in S_out) (s : S_in) :
    (ApiSpec.alt l r).WellFormedAt s = true ↔
      l.WellFormedAt s = true ∧ r.WellFormedAt s = true ∧
      ∀ e₁ ∈ l.activeEndpoints s, ∀ e₂ ∈ r.activeEndpoints s,
        RoutePattern.disjoint (RoutePattern.ofMounted e₁) (RoutePattern.ofMounted e₂) = true := by
  simp only [WellFormedAt, endpointsWF, activeEndpoints_alt, List.all_append,
    List.map_append, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff, List.pairwise_append,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  tauto

/-- Stripping a literal prefix preserves state-local well-formedness. -/
theorem wellFormedAt_prefixPath {S_in S_out : Type} (segs : List String)
    (inner : ApiSpec S_in S_out) (s : S_in)
    (hwf : (ApiSpec.prefixPath segs inner).WellFormedAt s = true) :
    inner.WellFormedAt s = true := by
  simp only [WellFormedAt, endpointsWF, activeEndpoints, endpoints, List.filter_map,
    Function.comp_def, List.all_map, List.map_map, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_iff, List.pairwise_map] at hwf ⊢
  refine ⟨fun m hm ↦ ?_, hwf.2.imp fun {a b} h ↦ ?_⟩
  · have heq : (MountedEndpoint.mountPrefix segs m).parts = segs.map RoutePart.lit ++ m.parts := by
      simp [MountedEndpoint.mountPrefix, MountedEndpoint.parts, List.append_assoc]
    have hparts : RequestSpec.partsWF (segs.map RoutePart.lit ++ m.parts) = true :=
      heq ▸ hwf.1 m hm
    have hdrop : ∀ (pfx : List String) (rest : List RoutePart),
        RequestSpec.partsWF (pfx.map RoutePart.lit ++ rest) = true →
        RequestSpec.partsWF rest = true := by
      intro pfx rest hp
      induction pfx with
      | nil => exact hp
      | cons _ ss ih =>
        simp only [List.map_cons, List.cons_append, RequestSpec.partsWF, Bool.and_eq_true,
          List.all_cons, decide_eq_true_iff] at hp
        rcases hp with ⟨⟨⟨hpp, hcap⟩, ⟨_, hrwf⟩⟩, hslot⟩
        refine ih ?_
        simp only [RequestSpec.partsWF, Bool.and_eq_true, decide_eq_true_iff]
        refine ⟨⟨⟨?_, ?_⟩, hrwf⟩, ?_⟩
        · simpa [RequestSpec.pathPattern, RoutePart.lit, RequestSpec.pathPatternWF] using hpp
        · simpa [RequestSpec.pathPattern, RoutePart.lit, RequestSpec.captureNames] using hcap
        · simpa [RequestSpec.pathPattern, RoutePart.lit] using hslot
    exact hdrop segs m.parts hparts
  · simp only [RoutePattern.ofMounted, MountedEndpoint.routePattern, MountedEndpoint.mountPrefix,
      MountedEndpoint.parts, pathPattern_map_lit_append, RoutePattern.disjoint] at h ⊢
    have hpd : ∀ (pfx : List String) (p₁ p₂ : List PathSeg),
        PathPattern.disjoint (pfx.map PathSeg.lit ++ p₁) (pfx.map PathSeg.lit ++ p₂) =
          PathPattern.disjoint p₁ p₂ := by
      intro pfx p₁ p₂; induction pfx with
      | nil => rfl
      | cons _ _ ih => simp [PathPattern.disjoint, ih]
    simpa [hpd] using h

private theorem wellFormedAt_mountFocus {S_in S_out S_in' S_out' : Type}
    (p : S_in → Option S_in') (u : S_in → S_out' → S_out) (inner : ApiSpec S_in' S_out')
    {s : S_in} {s' : S_in'} (hp : p s = some s')
    (hwf : endpointsWF ((inner.endpoints.map (MountedEndpoint.mountFocus p u)).filter
      (·.isActive s)) = true) : inner.WellFormedAt s' = true := by
  simp only [WellFormedAt, endpointsWF, activeEndpoints, MountedEndpoint.isActive,
    MountedEndpoint.mountFocus, StateOptic.comp, StateOptic.ofPair, hp, Option.map_some,
    Option.bind_some, Option.isSome_map, List.filter_map, Function.comp_def, List.all_map,
    List.map_map, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff,
    RoutePattern.ofMounted, MountedEndpoint.routePattern, MountedEndpoint.parts] at hwf ⊢
  exact ⟨hwf.1, decide_eq_true hwf.2⟩

/-- Well-formedness under `ApiSpec.focus` implies inner well-formedness when `p s = some s'`. -/
theorem wellFormedAt_focus {S_in S_out S_in' S_out' : Type}
    (p : S_in → Option S_in') (u : S_in → S_out' → S_out) (inner : ApiSpec S_in' S_out')
    {s : S_in} {s' : S_in'} (hp : p s = some s')
    (hwf : (ApiSpec.focus p u inner).WellFormedAt s = true) :
    inner.WellFormedAt s' = true :=
  wellFormedAt_mountFocus p u inner hp hwf

/-- Well-formedness under `ApiSpec.focusOptic` implies inner well-formedness when
`p s = some s'`. -/
theorem wellFormedAt_focusOptic {S S' : Type}
    (p : S → Option S') (u : S → S' → S) (gp : ∀ s s', p s = some s' → u s s' = s)
    (inner : ApiSpec S' S') {s : S} {s' : S'} (hp : p s = some s')
    (hwf : (ApiSpec.focusOptic p u gp inner).WellFormedAt s = true) :
    inner.WellFormedAt s' = true :=
  wellFormedAt_mountFocus p u inner hp hwf

end ApiSpec

/-! ## Routing soundness and public disjointness/witness lemmas -/

private theorem mem_activeEndpoints_prefixPath {S_in S_out : Type}
    {segs : List String} {inner : ApiSpec S_in S_out} {s : S_in}
    {m : MountedEndpoint S_in S_out} (hm : m ∈ inner.activeEndpoints s) :
    m.mountPrefix segs ∈ (ApiSpec.prefixPath segs inner).activeEndpoints s := by
  simp only [ApiSpec.activeEndpoints, ApiSpec.endpoints, List.filter_map,
    Function.comp_def, List.mem_map]
  exact ⟨m, by
    simpa [ApiSpec.activeEndpoints, List.mem_filter, MountedEndpoint.isActive,
      MountedEndpoint.mountPrefix] using hm, rfl⟩

private theorem mem_activeEndpoints_mountFocus {S_in S_out S_in' S_out' : Type}
    {p : S_in → Option S_in'} {u : S_in → S_out' → S_out}
    {inner : ApiSpec S_in' S_out'} {s : S_in} {s' : S_in'} (hp : p s = some s')
    {m : MountedEndpoint S_in' S_out'} (hm : m ∈ inner.activeEndpoints s') :
    m.mountFocus p u ∈ (inner.endpoints.map (MountedEndpoint.mountFocus p u)).filter
      (·.isActive s) := by
  simp only [List.filter_map, Function.comp_def, List.mem_map]
  refine ⟨m, ?_, rfl⟩
  simp only [ApiSpec.activeEndpoints, List.mem_filter] at hm ⊢
  exact ⟨hm.1, by
    simpa [MountedEndpoint.isActive, MountedEndpoint.mountFocus, StateOptic.comp,
      StateOptic.ofPair, hp] using hm.2⟩

private theorem MatchResult.orElse_matched {α : Type} {x y : MatchResult α}
    (h : (∃ a, x.orElse y = .ok a) ∨ (∃ d, x.orElse y = .badRequest d)) :
    ((∃ a, x = .ok a) ∨ (∃ d, x = .badRequest d)) ∨
      ((∃ b, y = .ok b) ∨ (∃ d, y = .badRequest d)) := by
  cases x <;> cases y <;> simp [MatchResult.orElse] at h
  all_goals first | exact .inl (.inl ⟨_, rfl⟩) | exact .inl (.inr ⟨_, rfl⟩)
                  | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩)

private theorem MatchResult.map_matched {α β : Type} {f : α → β} {x : MatchResult α}
    (h : (∃ b, x.map f = .ok b) ∨ (∃ d, x.map f = .badRequest d)) :
    (∃ a, x = .ok a) ∨ (∃ d, x = .badRequest d) := by
  cases x <;> simp [MatchResult.map] at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

private theorem Endpoint.matchRequestAt_matches_pattern {S_in S_out : Type}
    (ep : Endpoint S_in S_out) (req : HttpRequest HttpBody)
    (h : (∃ p, ep.matchRequestAt req = .ok p) ∨ (∃ d, ep.matchRequestAt req = .badRequest d)) :
    req.method = ep.method ∧
      PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path = true := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> (
    unfold Endpoint.matchRequestAt at h
    split at h <;> try cases h
    split at h <;> try cases h
    exact ⟨‹_›, ‹_›⟩)

/-- Matching a single lawful well-formed endpoint on its encoded request recovers `p`. -/
theorem Endpoint.matchRequestAt_encodeRequest {S_in S_out : Type}
    (ep : Endpoint S_in S_out) (hl : ep.Lawful) (hwf : RequestSpec.partsWF ep.parts = true)
    (p : RequestSpec.Params ep.parts) :
    ep.matchRequestAt (ep.encodeRequest p) = .ok p := by
  unfold Endpoint.matchRequestAt Endpoint.encodeRequest
  have hpp := RequestSpec.partsWF_pathPatternWF hwf
  simp [RequestSpec.encodeParts_matchesPath ep.method ep.parts hl.partsLawful hpp p,
    RequestSpec.encodeParts_method ep.method ep.parts hl.partsLawful p,
    RequestSpec.decodeParts_encodeParts ep.method ep.parts hl.partsLawful hwf p]

private theorem ApiSpec.matchRequestAt_matched_witness_active {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody),
      (∃ r, api.matchRequestAt s req = .ok r) ∨
        (∃ d, api.matchRequestAt s req = .badRequest d) →
      ∃ m ∈ api.activeEndpoints s,
        req.method = m.method ∧
        PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path = true
  | .empty, _, _, h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | .ep e, _, req, h => by
    obtain ⟨hm, hp⟩ := e.matchRequestAt_matches_pattern req h
    exact ⟨⟨S_in, S_out, StateOptic.id, [], e⟩,
      by simp [ApiSpec.activeEndpoints, ApiSpec.endpoints, MountedEndpoint.isActive,
        StateOptic.id], hm, hp⟩
  | .alt l r, s, req, h => by
    simp only [ApiSpec.matchRequestAt] at h
    rcases MatchResult.orElse_matched h with hl | hr
    · obtain ⟨m, hm, h1, h2⟩ :=
        matchRequestAt_matched_witness_active l s req (MatchResult.map_matched hl)
      exact ⟨m, by simp [hm], h1, h2⟩
    · obtain ⟨m, hm, h1, h2⟩ :=
        matchRequestAt_matched_witness_active r s req (MatchResult.map_matched hr)
      exact ⟨m, by simp [hm], h1, h2⟩
  | .prefixPath segs inner, s, req, h => by
    dsimp only [ApiSpec.matchRequestAt] at h
    cases hs : stripPathPrefix? segs req.path with
    | none => simp [hs] at h
    | some tail =>
      simp only [hs] at h
      obtain ⟨m, hm, h1, h2⟩ := matchRequestAt_matched_witness_active inner s _ h
      refine ⟨m.mountPrefix segs, mem_activeEndpoints_prefixPath hm, h1, ?_⟩
      simpa [MountedEndpoint.mountPrefix, MountedEndpoint.parts, List.append_assoc,
        pathPattern_map_lit_append, matchesPath_append_lit, hs] using h2
  | .focusOptic p u _ inner, s, req, h | .focus p u inner, s, req, h => by
    dsimp only [ApiSpec.matchRequestAt] at h
    split at h
    · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · next s' hp =>
      obtain ⟨m, hm, h1, h2⟩ :=
        matchRequestAt_matched_witness_active inner s' req (MatchResult.map_matched h)
      exact ⟨m.mountFocus p u, mem_activeEndpoints_mountFocus hp hm, h1, h2⟩

/-- If `api.matchRequestAt s req = .ok r`, some active mounted endpoint matches `req`'s method
and path pattern. -/
theorem ApiSpec.matchRequestAt_witness_active {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody)
    (r : api.toTransitionSpec.Req s) (hok : api.matchRequestAt s req = .ok r) :
    ∃ m ∈ api.activeEndpoints s,
      req.method = m.method ∧
      PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path = true :=
  matchRequestAt_matched_witness_active api s req (.inl ⟨r, hok⟩)

/-- Public witness lemma over `api.endpoints` (for cross-API mounting proofs). -/
theorem ApiSpec.matchRequestAt_witness {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody)
    (r : api.toTransitionSpec.Req s) (hok : api.matchRequestAt s req = .ok r) :
    ∃ m ∈ api.endpoints,
      req.method = (RoutePattern.ofMounted m).1 ∧
      PathPattern.matchesPath (RoutePattern.ofMounted m).2 req.path = true := by
  obtain ⟨m, hm, h1, h2⟩ := matchRequestAt_witness_active api s req r hok
  exact ⟨m, (List.mem_filter.mp hm).1, h1, h2⟩

/-- If `req` matches a route pattern disjoint from every active endpoint in `api` at state `s`,
`api.matchRequestAt s req` returns neither `.ok` nor `.badRequest`. -/
theorem ApiSpec.matchRequestAt_not_matched_of_disjoint {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody) (p0 : RoutePattern)
    (hm0 : req.method = p0.1 ∧ PathPattern.matchesPath p0.2 req.path = true)
    (hall : ∀ m ∈ api.activeEndpoints s,
      RoutePattern.disjoint p0 (RoutePattern.ofMounted m) = true) :
    (∀ r, api.matchRequestAt s req ≠ .ok r) ∧ (∀ d, api.matchRequestAt s req ≠ .badRequest d) := by
  have hcontra :
      ((∃ r, api.matchRequestAt s req = .ok r) ∨
        (∃ d, api.matchRequestAt s req = .badRequest d)) → False := fun h ↦ by
    obtain ⟨m, hm, hmeth, hpat⟩ := matchRequestAt_matched_witness_active api s req h
    have hd := hall m hm
    simp only [RoutePattern.disjoint, RoutePattern.ofMounted, MountedEndpoint.routePattern,
      Bool.or_eq_true] at hd
    rcases hd with hne | hpd
    · exact of_decide_eq_true hne (hm0.1.symm.trans hmeth)
    · exact Bool.false_ne_true ((PathPattern.not_matches_of_disjoint hpd hm0.2).symm.trans hpat)
  exact ⟨fun r h ↦ hcontra (.inl ⟨r, h⟩), fun d h ↦ hcontra (.inr ⟨d, h⟩)⟩

private theorem ApiSpec.encodeRequestAt_pattern {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in), api.WellFormedAt s = true → api.Lawful →
      ∀ (req : api.toTransitionSpec.Req s),
      ∃ m ∈ api.activeEndpoints s,
        (api.encodeRequestAt s req).method = (RoutePattern.ofMounted m).1 ∧
        PathPattern.matchesPath (RoutePattern.ofMounted m).2 (api.encodeRequestAt s req).path =
          true
  | .empty, _, _, _, e => nomatch e
  | .ep e, _, hwf, hl, p => by
    have hparts : RequestSpec.partsWF e.parts = true := by
      simpa [ApiSpec.WellFormedAt, ApiSpec.endpointsWF, ApiSpec.activeEndpoints,
        ApiSpec.endpoints, MountedEndpoint.isActive, StateOptic.id, MountedEndpoint.parts]
        using hwf
    have hpp := RequestSpec.partsWF_pathPatternWF hparts
    have hle := (ApiSpec.Lawful.ofEp hl).partsLawful
    exact ⟨⟨S_in, S_out, StateOptic.id, [], e⟩,
      by simp [ApiSpec.activeEndpoints, ApiSpec.endpoints, MountedEndpoint.isActive,
        StateOptic.id],
      RequestSpec.encodeParts_method e.method e.parts hle p,
      RequestSpec.encodeParts_matchesPath e.method e.parts hle hpp p⟩
  | .alt l r, s, hwf, hl, req => by
    rw [ApiSpec.wellFormedAt_alt_iff] at hwf
    cases req with
    | inl a =>
      obtain ⟨m, hm, h1, h2⟩ := encodeRequestAt_pattern l s hwf.1 (ApiSpec.Lawful.left hl) a
      exact ⟨m, by simp [hm], h1, h2⟩
    | inr b =>
      obtain ⟨m, hm, h1, h2⟩ := encodeRequestAt_pattern r s hwf.2.1 (ApiSpec.Lawful.right hl) b
      exact ⟨m, by simp [hm], h1, h2⟩
  | .prefixPath segs inner, s, hwf, hl, req => by
    have hwfi := ApiSpec.wellFormedAt_prefixPath segs inner s hwf
    obtain ⟨m, hm, h1, h2⟩ :=
      encodeRequestAt_pattern inner s hwfi (ApiSpec.Lawful.ofPrefixPath hl) req
    refine ⟨m.mountPrefix segs, mem_activeEndpoints_prefixPath hm, h1, ?_⟩
    simpa [ApiSpec.encodeRequestAt, RoutePattern.ofMounted, MountedEndpoint.routePattern,
      MountedEndpoint.mountPrefix, MountedEndpoint.parts, List.append_assoc,
      pathPattern_map_lit_append, matchesPath_append_lit] using h2
  | .focusOptic p u gp inner, s, hwf, hl, req => by
    rcases req with ⟨⟨s', hs'⟩, req⟩
    have hwfi := ApiSpec.wellFormedAt_focusOptic p u gp inner hs' hwf
    obtain ⟨m, hm, h1, h2⟩ :=
      encodeRequestAt_pattern inner s' hwfi (ApiSpec.Lawful.ofFocusOptic hl) req
    exact ⟨m.mountFocus p u, mem_activeEndpoints_mountFocus hs' hm, h1, h2⟩
  | .focus p u inner, s, hwf, hl, req => by
    rcases req with ⟨⟨s', hs'⟩, req⟩
    have hwfi := ApiSpec.wellFormedAt_focus p u inner hs' hwf
    obtain ⟨m, hm, h1, h2⟩ :=
      encodeRequestAt_pattern inner s' hwfi (ApiSpec.Lawful.ofFocus hl) req
    exact ⟨m.mountFocus p u, mem_activeEndpoints_mountFocus hs' hm, h1, h2⟩

private theorem matchRequestAt_encodeRequestAt_focus {S_in S_in' S_out' : Type}
    (p : S_in → Option S_in') (inner : ApiSpec S_in' S_out')
    {s : S_in} {s' : S_in'} (hs' : p s = some s')
    (req : inner.toTransitionSpec.Req s')
    (hI : inner.matchRequestAt s' (inner.encodeRequestAt s' req) = .ok req) :
    (match h : p s with
      | none => MatchResult.notFound
      | some s'' =>
        (inner.matchRequestAt s'' (inner.encodeRequestAt s' req)).map fun r ↦
          (⟨⟨s'', h⟩, r⟩ : Σ w : { x // p s = some x }, inner.toTransitionSpec.Req w.val)) =
      .ok ⟨⟨s', hs'⟩, req⟩ := by
  split
  · next hnone => simp [hs'] at hnone
  · next s'' hs'' =>
    cases Option.some.inj (hs''.symm.trans hs')
    simp [hI, MatchResult.map]

/-- Matching an encoded request at state `s` always recovers the exact typed request
whenever `api` is lawful and well-formed at state `s`. -/
theorem ApiSpec.matchRequestAt_encodeRequestAt {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out), api.Lawful →
      ∀ (s : S_in), api.WellFormedAt s = true →
      ∀ (req : api.toTransitionSpec.Req s),
        api.matchRequestAt s (api.encodeRequestAt s req) = .ok req
  | .empty, _, _, _, e => nomatch e
  | .ep e, hl, _, hwf, p => by
    have hparts : RequestSpec.partsWF e.parts = true := by
      simpa [ApiSpec.WellFormedAt, ApiSpec.endpointsWF, ApiSpec.activeEndpoints,
        ApiSpec.endpoints, MountedEndpoint.isActive, StateOptic.id, MountedEndpoint.parts]
        using hwf
    exact e.matchRequestAt_encodeRequest (ApiSpec.Lawful.ofEp hl) hparts p
  | .alt l r, hl, s, hwf, req => by
    rw [ApiSpec.wellFormedAt_alt_iff] at hwf
    cases req with
    | inl a =>
      simp [ApiSpec.matchRequestAt, ApiSpec.encodeRequestAt,
        matchRequestAt_encodeRequestAt l (ApiSpec.Lawful.left hl) s hwf.1 a,
        MatchResult.map, MatchResult.orElse]
      rfl
    | inr b =>
      obtain ⟨m, hm, h1, h2⟩ := encodeRequestAt_pattern r s hwf.2.1 (ApiSpec.Lawful.right hl) b
      have hnoL := (matchRequestAt_not_matched_of_disjoint l s (r.encodeRequestAt s b)
        (RoutePattern.ofMounted m) ⟨h1, h2⟩
        fun e₁ h₁ ↦ (RoutePattern.disjoint_symm _ _).symm ▸ hwf.2.2 e₁ h₁ m hm).1
      have hR := matchRequestAt_encodeRequestAt r (ApiSpec.Lawful.right hl) s hwf.2.1 b
      simp only [ApiSpec.matchRequestAt, ApiSpec.encodeRequestAt, hR, MatchResult.map]
      cases hl' : l.matchRequestAt s (r.encodeRequestAt s b) with
      | ok a => exact absurd hl' (hnoL a)
      | _ => rfl
  | .prefixPath segs inner, hl, s, hwf, req => by
    have hwfi := ApiSpec.wellFormedAt_prefixPath segs inner s hwf
    simp [ApiSpec.matchRequestAt, ApiSpec.encodeRequestAt,
      matchRequestAt_encodeRequestAt inner (ApiSpec.Lawful.ofPrefixPath hl) s hwfi req]
    rfl
  | .focusOptic p u gp inner, hl, s, hwf, req => by
    rcases req with ⟨⟨s', hs'⟩, req⟩
    exact matchRequestAt_encodeRequestAt_focus p inner hs' req
      (matchRequestAt_encodeRequestAt inner (ApiSpec.Lawful.ofFocusOptic hl) s'
        (ApiSpec.wellFormedAt_focusOptic p u gp inner hs' hwf) req)
  | .focus p u inner, hl, s, hwf, req => by
    rcases req with ⟨⟨s', hs'⟩, req⟩
    exact matchRequestAt_encodeRequestAt_focus p inner hs' req
      (matchRequestAt_encodeRequestAt inner (ApiSpec.Lawful.ofFocus hl) s'
        (ApiSpec.wellFormedAt_focus p u inner hs' hwf) req)

/-- Decoding an encoded response always recovers the exact typed response. -/
theorem ApiSpec.decodeResponseAt_encodeResponseAt {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out), api.Lawful →
      ∀ (s : S_in) (req : api.toTransitionSpec.Req s) (resp : api.toTransitionSpec.Resp s req),
        api.decodeResponseAt s req (api.encodeResponseAt s req resp) = .ok resp
  | .empty, _, _, e, _ => nomatch e
  | .ep e, hl, s, p, resp =>
    ((ApiSpec.Lawful.ofEp hl).respCodecLawful.at s p).decode_encode resp
  | .alt l r, hl, s, req, resp => by
    cases req with
    | inl a => exact decodeResponseAt_encodeResponseAt l (ApiSpec.Lawful.left hl) s a resp
    | inr b => exact decodeResponseAt_encodeResponseAt r (ApiSpec.Lawful.right hl) s b resp
  | .prefixPath _ inner, hl, s, req, resp =>
    decodeResponseAt_encodeResponseAt inner (ApiSpec.Lawful.ofPrefixPath hl) s req resp
  | .focusOptic _ _ _ inner, hl, _, req, resp => by
    rcases req with ⟨⟨s', _⟩, r⟩
    exact decodeResponseAt_encodeResponseAt inner (ApiSpec.Lawful.ofFocusOptic hl) s' r resp
  | .focus _ _ inner, hl, _, req, resp => by
    rcases req with ⟨⟨s', _⟩, r⟩
    exact decodeResponseAt_encodeResponseAt inner (ApiSpec.Lawful.ofFocus hl) s' r resp

/-- Round-trip theorem for `Endpoint.decodeResponseConst` on a lawful `.const R` endpoint. -/
theorem Endpoint.decodeResponseConst_encodeResponse {S_in S_out R : Type}
    (ep : Endpoint S_in S_out) [hl : ep.Lawful] (h : ep.respFamily = .const R)
    (s : S_in) (p : RequestSpec.Params ep.parts) (r : R) :
    ep.decodeResponseConst h
        (ep.encodeResponse (s := s) (p := p) (cast (congrArg (fun f ↦ f.eval s p) h.symm) r)) =
      .ok r :=
  RespFamily.Codec.decodeConst_encodeResp hl.respCodecLawful h s p r

end PolyFunServer.Api
