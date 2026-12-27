module

public import PolyFunServer.Api.Middleware

/-!
# Request-part lawfulness and path-matching soundness

Proves codec lawfulness for individual `RoutePart`s and `List RoutePart`, disjointness
symmetry, path-matching exclusion, and `RequestSpec.decodeParts_encodeParts`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-! ## Request-part lawfulness typeclasses -/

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

end PolyFunServer.Api
