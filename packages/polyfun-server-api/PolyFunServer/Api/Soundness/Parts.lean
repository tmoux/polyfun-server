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
    | .captureAll _ α codec => @LawfulHasAtom α codec
    | .queryParam _ α codec => @LawfulHasAtom α codec
    | .queryParamReq _ α codec => @LawfulHasAtom α codec
    | .queryParams _ α codec => @LawfulHasAtom α codec
    | .queryFlag _ => True
    | .header _ α codec => @LawfulHasAtom α codec
    | .headerReq _ α codec => @LawfulHasAtom α codec
    | .headers _ α codec => @LawfulHasAtom α codec
    | .cookie _ α codec => @LawfulHasAtom α codec
    | .cookieReq _ α codec => @LawfulHasAtom α codec
    | .jsonBody α codec => @LawfulHasSchema α codec
    | .rawBody _ => True
    | .formBody => True
    -- Multipart encoding picks a bounded fresh boundary and strips CRLF/NUL from part
    -- `Content-Type` headers, so it has no unconditional round-trip proof over arbitrary forms.
    | .multipartBody => False

namespace RoutePart.Lawful

instance instLit (s : String) : (RoutePart.lit s).Lawful := ⟨trivial⟩
instance instCapture (name : String) (α : Type) (codec : HasAtom α) [h : @LawfulHasAtom α codec] :
    (RoutePart.capture name α codec).Lawful := ⟨h⟩
instance instCaptureAll (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.captureAll name α codec).Lawful := ⟨h⟩
instance instQueryParam (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.queryParam name α codec).Lawful := ⟨h⟩
instance instQueryParamReq (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.queryParamReq name α codec).Lawful := ⟨h⟩
instance instQueryParams (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.queryParams name α codec).Lawful := ⟨h⟩
instance instQueryFlag (name : String) : (RoutePart.queryFlag name).Lawful := ⟨trivial⟩
instance instHeader (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.header name α codec).Lawful := ⟨h⟩
instance instHeaderReq (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.headerReq name α codec).Lawful := ⟨h⟩
instance instHeaders (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.headers name α codec).Lawful := ⟨h⟩
instance instCookie (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.cookie name α codec).Lawful := ⟨h⟩
instance instCookieReq (name : String) (α : Type) (codec : HasAtom α)
    [h : @LawfulHasAtom α codec] : (RoutePart.cookieReq name α codec).Lawful := ⟨h⟩
instance instJsonBody (α : Type) (codec : HasSchema α) [h : @LawfulHasSchema α codec] :
    (RoutePart.jsonBody α codec).Lawful := ⟨h⟩
instance instRawBody (ct : String) : (RoutePart.rawBody ct).Lawful := ⟨trivial⟩
instance instFormBody : RoutePart.formBody.Lawful := ⟨trivial⟩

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
  | [], .lit _ :: _ | [], .capture _ :: _ | [], .captureAll _ :: _
  | .lit _ :: _, [] | .capture _ :: _, [] | .captureAll _ :: _, [] => rfl
  | .captureAll _ :: _, .lit _ :: _ | .captureAll _ :: _, .capture _ :: _
  | .captureAll _ :: _, .captureAll _ :: _
  | .lit _ :: _, .captureAll _ :: _ | .capture _ :: _, .captureAll _ :: _ => rfl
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
  | .captureAll _ :: _, .lit _ :: _, _, hd, _
  | .captureAll _ :: _, .capture _ :: _, _, hd, _
  | .captureAll _ :: _, .captureAll _ :: _, _, hd, _
  | .lit _ :: _, .captureAll _ :: _, _, hd, _
  | .capture _ :: _, .captureAll _ :: _, _, hd, _
  | .captureAll _ :: _, [], _, hd, _
  | [], .captureAll _ :: _, _, hd, _ => by
    simp [PathPattern.disjoint] at hd
  | [], .lit _ :: _, [], _, _ | [], .capture _ :: _, [], _, _
  | .lit _ :: _, [], _ :: _, _, _ | .capture _ :: _, [], _ :: _, _, _ => rfl
  | [], .lit _ :: _, _ :: _, _, hm | [], .capture _ :: _, _ :: _, _, hm
  | .lit _ :: _, [], [], _, hm | .capture _ :: _, [], [], _, hm
  | .lit _ :: _, .lit _ :: _, [], _, hm | .lit _ :: _, .capture _ :: _, [], _, hm
  | .capture _ :: _, .lit _ :: _, [], _, hm | .capture _ :: _, .capture _ :: _, [], _, hm => by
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
    (hwf : pathPatternWF (pathPattern (part :: rest)) = true)
    (h : PathPattern.matchesPath (pathPattern rest) req.path = true) :
    PathPattern.matchesPath (pathPattern (part :: rest)) (encodePart part v req).path = true := by
  cases part with
  | captureAll _ _ _ =>
    have hrestEmpty : pathPattern rest = [] := by
      cases hp : pathPattern rest with
      | nil => rfl
      | cons _ _ => simp [pathPattern, pathPatternWF, hp] at hwf
    simp [pathPattern, hrestEmpty, PathPattern.matchesPath]
  | _ =>
    try cases v
    all_goals simp [pathPattern, encodePart, PathPattern.matchesPath, h]

private theorem encodeParts_matchesPath_aux (method : Std.Http.Method) :
    ∀ (parts : List RoutePart) (p : Params parts),
      pathPatternWF (pathPattern parts) = true →
      PathPattern.matchesPath (pathPattern parts) (encodeParts method parts p).path = true
  | [], _, _ => rfl
  | part :: rest, p, hwf => by
    obtain ⟨v, pr, heq⟩ := encodeParts_cons_eq method part rest p
    have hwfRest : pathPatternWF (pathPattern rest) = true := by
      cases part with
      | captureAll _ _ _ =>
        cases hp : pathPattern rest with
        | nil => rfl
        | cons _ _ => simp [pathPattern, pathPatternWF, hp] at hwf
      | lit _ | capture _ _ _ =>
        simpa [pathPattern, pathPatternWF] using hwf
      | _ => simpa [pathPattern] using hwf
    rw [heq]
    exact encodePart_matchesPath part v rest _ hwf
      (encodeParts_matchesPath_aux method rest pr hwfRest)

theorem encodeParts_matchesPath (method : Std.Http.Method)
    (parts : List RoutePart) (hwf : pathPatternWF (pathPattern parts) = true) (p : Params parts) :
    PathPattern.matchesPath (pathPattern parts) (encodeParts method parts p).path = true :=
  encodeParts_matchesPath_aux method parts p hwf

private theorem queryNames_cons (part : RoutePart) (rest : List RoutePart) :
    queryNames (part :: rest) = queryNames [part] ++ queryNames rest := by
  cases part <;> rfl

private theorem headerNames_cons (part : RoutePart) (rest : List RoutePart) :
    headerNames (part :: rest) = headerNames [part] ++ headerNames rest := by
  cases part <;> rfl

private theorem cookieNames_cons (part : RoutePart) (rest : List RoutePart) :
    cookieNames (part :: rest) = cookieNames [part] ++ cookieNames rest := by
  cases part <;> rfl

private theorem bodyCount_cons (part : RoutePart) (rest : List RoutePart) :
    bodyCount (part :: rest) = bodyCount [part] + bodyCount rest := by
  cases part <;> simp [bodyCount]

private theorem encodePart_lookupQueryAll_of_not_mem (part : RoutePart) (v : part.Param)
    (req : HttpRequest HttpBody) (k : String) (h : k ∉ queryNames [part]) :
    lookupQueryAll (encodePart part v req).query k = lookupQueryAll req.query k := by
  cases part with
  | queryParam name _ _ =>
    cases v
    · rfl
    · exact lookupQueryAll_cons_of_ne _ _ (Ne.symm (by simpa [queryNames] using h))
  | queryParamReq name _ _ =>
    exact lookupQueryAll_cons_of_ne _ _ (Ne.symm (by simpa [queryNames] using h))
  | queryParams name _ codec =>
    have hne : name ≠ k := Ne.symm (by simpa [queryNames] using h)
    simp only [encodePart, lookupQueryAll_append]
    have hnil : lookupQueryAll
        (v.map fun a ↦ (name, some (@HasAtom.encodeText _ codec a))) k = [] := by
      induction v with
      | nil => rfl
      | cons a as ih =>
        simp [lookupQueryAll_cons_of_ne _ _ hne, ih]
    simp [hnil]
  | queryFlag name =>
    cases v
    · rfl
    · exact lookupQueryAll_cons_of_ne _ _ (Ne.symm (by simpa [queryNames] using h))
  | multipartBody => simp [encodePart]
  | _ => first | rfl | (cases v <;> rfl)

private theorem encodeParts_lookupQueryAll_nil (method : Std.Http.Method) :
    ∀ (parts : List RoutePart) (p : Params parts) (k : String),
      k ∉ queryNames parts → lookupQueryAll (encodeParts method parts p).query k = []
  | [], _, _, _ => rfl
  | part :: rest, p, k, h => by
    rw [queryNames_cons, List.mem_append, not_or] at h
    obtain ⟨v, pr, heq⟩ := encodeParts_cons_eq method part rest p
    rw [heq, encodePart_lookupQueryAll_of_not_mem part v _ k h.1,
      encodeParts_lookupQueryAll_nil method rest pr k h.2]

private theorem encodePart_lookupHeaderAll_of_not_mem (part : RoutePart) (v : part.Param)
    (req : HttpRequest HttpBody) (k : String) (h : normalizeHeaderName k ∉ headerNames [part])
    (hc : normalizeHeaderName k = "cookie" → cookieNames [part] = []) :
    lookupHeaderAll (encodePart part v req).headers k = lookupHeaderAll req.headers k := by
  cases part with
  | header name _ _ =>
    cases v
    · rfl
    · exact lookupHeaderAll_cons_of_ne _ _ (by
        simp only [normalizeHeaderName, asciiToLower_idem]
        exact Ne.symm (by simpa [headerNames, normalizeHeaderName] using h))
  | headerReq name _ _ =>
    exact lookupHeaderAll_cons_of_ne _ _ (by
      simp only [normalizeHeaderName, asciiToLower_idem]
      exact Ne.symm (by simpa [headerNames, normalizeHeaderName] using h))
  | headers name _ codec =>
    have hne : normalizeHeaderName (normalizeHeaderName name) ≠ normalizeHeaderName k := by
      simp only [normalizeHeaderName, asciiToLower_idem]
      exact Ne.symm (by simpa [headerNames, normalizeHeaderName] using h)
    simp only [encodePart, lookupHeaderAll_append]
    have hnil : lookupHeaderAll
        (v.map fun a ↦ (normalizeHeaderName name, @HasAtom.encodeText _ codec a)) k = [] := by
      induction v with
      | nil => rfl
      | cons a as ih =>
        simp [lookupHeaderAll_cons_of_ne _ _ hne, ih]
    simp [hnil]
  | cookie _ _ _ =>
    have hne : normalizeHeaderName k ≠ "cookie" := fun heq ↦ by
      have := hc heq; simp [cookieNames] at this
    cases v
    · rfl
    · exact lookupHeaderAll_cons_of_ne _ _ (by
        simpa [show normalizeHeaderName "cookie" = "cookie" by decide] using Ne.symm hne)
  | cookieReq _ _ _ =>
    have hne : normalizeHeaderName k ≠ "cookie" := fun heq ↦ by
      have := hc heq; simp [cookieNames] at this
    exact lookupHeaderAll_cons_of_ne _ _ (by
      simpa [show normalizeHeaderName "cookie" = "cookie" by decide] using Ne.symm hne)
  | multipartBody => simp [encodePart]
  | _ => first | rfl | (cases v <;> rfl)

private theorem encodeParts_lookupHeaderAll_nil (method : Std.Http.Method) :
    ∀ (parts : List RoutePart) (p : Params parts) (k : String),
      normalizeHeaderName k ∉ headerNames parts →
      (normalizeHeaderName k = "cookie" → cookieNames parts = []) →
      lookupHeaderAll (encodeParts method parts p).headers k = []
  | [], _, _, _, _ => rfl
  | part :: rest, p, k, h, hc => by
    rw [headerNames_cons, List.mem_append, not_or] at h
    have hcSplit : normalizeHeaderName k = "cookie" →
        cookieNames [part] = [] ∧ cookieNames rest = [] := fun heq ↦ by
      have := hc heq
      rw [cookieNames_cons, List.append_eq_nil_iff] at this
      exact this
    obtain ⟨v, pr, heq⟩ := encodeParts_cons_eq method part rest p
    rw [heq, encodePart_lookupHeaderAll_of_not_mem part v _ k h.1 (fun he ↦ (hcSplit he).1),
      encodeParts_lookupHeaderAll_nil method rest pr k h.2 (fun he ↦ (hcSplit he).2)]

private theorem encodePart_lookupCookie_of_not_mem (part : RoutePart) (v : part.Param)
    (req : HttpRequest HttpBody) (k : String)
    (h : k ∉ cookieNames [part])
    (hvalid : ∀ c ∈ cookieNames [part], validCookieName c = true)
    (hnoCookieHdr : "cookie" ∉ headerNames [part]) :
    lookupCookie (encodePart part v req).headers k = lookupCookie req.headers k := by
  cases part with
  | cookie name _ _ =>
    cases v
    · rfl
    · exact lookupCookie_cons_cookie_of_ne (hvalid name (by simp [cookieNames]))
        (Ne.symm (by simpa [cookieNames] using h)) req.headers
  | cookieReq name _ _ =>
    exact lookupCookie_cons_cookie_of_ne (hvalid name (by simp [cookieNames]))
      (Ne.symm (by simpa [cookieNames] using h)) req.headers
  | header name _ _ =>
    cases v
    · rfl
    · exact lookupCookie_cons_nonCookie _ req.headers (by
        simp only [normalizeHeaderName, asciiToLower_idem]
        exact Ne.symm (by simpa [headerNames, normalizeHeaderName] using hnoCookieHdr))
  | headerReq name _ _ =>
    exact lookupCookie_cons_nonCookie _ req.headers (by
      simp only [normalizeHeaderName, asciiToLower_idem]
      exact Ne.symm (by simpa [headerNames, normalizeHeaderName] using hnoCookieHdr))
  | headers name _ codec =>
    have hne : normalizeHeaderName name ≠ "cookie" :=
      Ne.symm (by simpa [headerNames, normalizeHeaderName] using hnoCookieHdr)
    have hne' : normalizeHeaderName (normalizeHeaderName name) ≠ "cookie" := by
      simpa [normalizeHeaderName, asciiToLower_idem] using hne
    simp only [encodePart]
    induction v with
    | nil => rfl
    | cons a as ih =>
      simp [lookupCookie_cons_nonCookie _ _ hne', ih]
  | multipartBody => simp [encodePart]
  | _ => first | rfl | (cases v <;> rfl)

private theorem encodeParts_lookupCookie_none (method : Std.Http.Method) :
    ∀ (parts : List RoutePart) (p : Params parts) (k : String),
      k ∉ cookieNames parts →
      (∀ c ∈ cookieNames parts, validCookieName c = true) →
      "cookie" ∉ headerNames parts →
      lookupCookie (encodeParts method parts p).headers k = none
  | [], _, _, _, _, _ => rfl
  | part :: rest, p, k, hk, hv, hh => by
    rw [cookieNames_cons, List.mem_append, not_or] at hk
    rw [headerNames_cons, List.mem_append, not_or] at hh
    obtain ⟨v, pr, heq⟩ := encodeParts_cons_eq method part rest p
    rw [heq, encodePart_lookupCookie_of_not_mem part v _ k hk.1
      (fun c hc ↦ hv c (by rw [cookieNames_cons]; exact List.mem_append_left _ hc)) hh.1,
      encodeParts_lookupCookie_none method rest pr k hk.2
        (fun c hc ↦ hv c (by rw [cookieNames_cons]; exact List.mem_append_right _ hc)) hh.2]

private theorem encodePart_body_of_zero (part : RoutePart) (v : part.Param)
    (req : HttpRequest HttpBody) (h : bodyCount [part] = 0) :
    (encodePart part v req).body = req.body := by
  cases part <;> simp [bodyCount] at h <;> first | rfl | (cases v <;> rfl)

private theorem list_mapM_decode_encode {α : Type} (codec : HasAtom α)
    (hl : @LawfulHasAtom α codec) (xs : List α) :
    (xs.map (@HasAtom.encodeText _ codec)).mapM (@HasAtom.decodeText _ codec) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [LawfulHasAtom.decodeText_encodeText, ih, bind, Except.bind, pure, Except.pure]

private theorem decodePart_encodePart (part : RoutePart) (hl : part.Lawful)
    (v : part.Param) (reqRest req : HttpRequest HttpBody)
    (hpathEmpty : (∀ n α c, part = .captureAll n α c → reqRest.path = []))
    (hvalidCookie : ∀ c ∈ cookieNames [part], validCookieName c = true)
    (hq : ∀ k ∈ queryNames [part],
      lookupQueryAll req.query k = lookupQueryAll (encodePart part v reqRest).query k)
    (hqEmpty : ∀ k ∈ queryNames [part], lookupQueryAll reqRest.query k = [])
    (hh : ∀ k, normalizeHeaderName k ∈ headerNames [part] →
      lookupHeaderAll req.headers k = lookupHeaderAll (encodePart part v reqRest).headers k)
    (hhEmpty : ∀ k, normalizeHeaderName k ∈ headerNames [part] →
      lookupHeaderAll reqRest.headers k = [])
    (hc : ∀ k ∈ cookieNames [part],
      lookupCookie req.headers k = lookupCookie (encodePart part v reqRest).headers k)
    (hcEmpty : ∀ k ∈ cookieNames [part], lookupCookie reqRest.headers k = none)
    (hb : bodyCount [part] > 0 → req.body = (encodePart part v reqRest).body) :
    decodePart part (encodePart part v reqRest).path req = .ok (v, reqRest.path) := by
  cases part with
  | lit _ => cases v; simp [encodePart, decodePart]
  | capture _ α codec =>
    simp [encodePart, decodePart,
      @LawfulHasAtom.decodeText_encodeText α codec hl.lawful, Except.map]
  | captureAll n α codec =>
    have hpe : reqRest.path = [] := hpathEmpty n α codec rfl
    simp only [encodePart, decodePart, hpe, List.append_nil]
    simp [list_mapM_decode_encode codec hl.lawful v, Except.map]
  | queryParam name α codec =>
    have hqk : lookupQuery req.query name =
        lookupQuery (encodePart (.queryParam name α codec) v reqRest).query name := by
      rw [lookupQuery_eq_head?_lookupQueryAll, lookupQuery_eq_head?_lookupQueryAll,
        hq name (by simp [queryNames])]
    have hqe : lookupQuery reqRest.query name = none := by
      rw [lookupQuery_eq_head?_lookupQueryAll, hqEmpty name (by simp [queryNames])]; rfl
    cases v with
    | none => simp [encodePart, decodePart, hqk, hqe]
    | some _ =>
      simp [encodePart, decodePart, hqk, @LawfulHasAtom.decodeText_encodeText α codec hl.lawful,
        Except.map]
  | queryParamReq name α codec =>
    have hqk : lookupQuery req.query name =
        lookupQuery (encodePart (.queryParamReq name α codec) v reqRest).query name := by
      rw [lookupQuery_eq_head?_lookupQueryAll, lookupQuery_eq_head?_lookupQueryAll,
        hq name (by simp [queryNames])]
    simp [encodePart, decodePart, hqk,
      @LawfulHasAtom.decodeText_encodeText α codec hl.lawful, Except.map]
  | queryParams name α codec =>
    have hqa := hq name (by simp [queryNames])
    have hqe := hqEmpty name (by simp [queryNames])
    simp only [decodePart, hqa, encodePart, lookupQueryAll_append, hqe, List.append_nil]
    have hfm : ∀ xs : List α,
        (lookupQueryAll (xs.map fun a ↦
          (name, some (@HasAtom.encodeText _ codec a))) name).filterMap id =
        xs.map (@HasAtom.encodeText _ codec) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, lookupQueryAll_cons_self]
        exact congrArg (List.cons _) ih
    rw [hfm v, list_mapM_decode_encode codec hl.lawful v]
    rfl
  | queryFlag name =>
    have hqk : lookupQuery req.query name =
        lookupQuery (encodePart (.queryFlag name) v reqRest).query name := by
      rw [lookupQuery_eq_head?_lookupQueryAll, lookupQuery_eq_head?_lookupQueryAll,
        hq name (by simp [queryNames])]
    have hqe : lookupQuery reqRest.query name = none := by
      rw [lookupQuery_eq_head?_lookupQueryAll, hqEmpty name (by simp [queryNames])]; rfl
    cases v with
    | false => simp [encodePart, decodePart, hasQueryFlag, hqk, hqe]
    | true => simp [encodePart, decodePart, hasQueryFlag, hqk]
  | header name α codec =>
    have hhk : lookupHeader req.headers name =
        lookupHeader (encodePart (.header name α codec) v reqRest).headers name := by
      rw [lookupHeader_eq_head?_lookupHeaderAll, lookupHeader_eq_head?_lookupHeaderAll,
        hh name (by simp [headerNames])]
    have hhe : lookupHeader reqRest.headers name = none := by
      rw [lookupHeader_eq_head?_lookupHeaderAll, hhEmpty name (by simp [headerNames])]; rfl
    cases v with
    | none => simp [encodePart, decodePart, hhk, hhe]
    | some _ =>
      simp [encodePart, decodePart, hhk, @LawfulHasAtom.decodeText_encodeText α codec hl.lawful,
        Except.map]
  | headerReq name α codec =>
    have hhk : lookupHeader req.headers name =
        lookupHeader (encodePart (.headerReq name α codec) v reqRest).headers name := by
      rw [lookupHeader_eq_head?_lookupHeaderAll, lookupHeader_eq_head?_lookupHeaderAll,
        hh name (by simp [headerNames])]
    simp [encodePart, decodePart, hhk,
      @LawfulHasAtom.decodeText_encodeText α codec hl.lawful, Except.map]
  | headers name α codec =>
    have hha := hh name (by simp [headerNames])
    have hhe := hhEmpty name (by simp [headerNames])
    simp only [decodePart, hha, encodePart, lookupHeaderAll_append, hhe, List.append_nil]
    have hvals : ∀ xs : List α,
        lookupHeaderAll
          (xs.map fun a ↦ (normalizeHeaderName name, @HasAtom.encodeText _ codec a)) name =
        xs.map (@HasAtom.encodeText _ codec) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih => simp [lookupHeaderAll_cons_self, ih]
    rw [hvals v, list_mapM_decode_encode codec hl.lawful v]
    rfl
  | cookie name α codec =>
    have hck := hc name (by simp [cookieNames])
    have hce := hcEmpty name (by simp [cookieNames])
    have hv := hvalidCookie name (by simp [cookieNames])
    cases v with
    | none => simp [encodePart, decodePart, hck, hce]
    | some a =>
      simp [encodePart, decodePart, hck, lookupCookie_cons_cookie_self hv,
        percentDecode_percentEncode, @LawfulHasAtom.decodeText_encodeText α codec hl.lawful,
        bind, Except.bind, pure, Except.pure]
  | cookieReq name α codec =>
    have hck := hc name (by simp [cookieNames])
    have hv := hvalidCookie name (by simp [cookieNames])
    simp [encodePart, decodePart, hck, lookupCookie_cons_cookie_self hv,
      percentDecode_percentEncode, @LawfulHasAtom.decodeText_encodeText α codec hl.lawful,
      bind, Except.bind, pure, Except.pure]
  | jsonBody α codec =>
    simp [encodePart, decodePart, hb (by simp [bodyCount]),
      @LawfulHasSchema.decodeJson_encodeJson α codec hl.lawful, Except.map]
  | rawBody _ =>
    simp [encodePart, decodePart, hb (by simp [bodyCount])]
  | formBody =>
    have hct : mediaTypeEssence "application/x-www-form-urlencoded" ==
        "application/x-www-form-urlencoded" := by decide
    simp [encodePart, decodePart, hb (by simp [bodyCount]), hct,
      decodeFormUrlEncoded_encodeFormUrlEncoded, Except.map]
  | multipartBody =>
    exact hl.lawful.elim

theorem partsWF_pathPatternWF {parts : List RoutePart} (hwf : partsWF parts = true) :
    pathPatternWF (pathPattern parts) = true := by
  simp only [partsWF, Bool.and_eq_true] at hwf
  exact hwf.1.1.1.1.1.1

private theorem partsWF_cons {part : RoutePart} {rest : List RoutePart}
    (hwf : partsWF (part :: rest) = true) :
    partsWF rest = true ∧
      pathPatternWF (pathPattern (part :: rest)) = true ∧
      (∀ k ∈ queryNames [part], k ∉ queryNames rest) ∧
      (∀ k ∈ headerNames [part], k ∉ headerNames rest) ∧
      (∀ k ∈ cookieNames [part], k ∉ cookieNames rest) ∧
      (∀ c ∈ cookieNames (part :: rest), validCookieName c = true) ∧
      (cookieNames (part :: rest) ≠ [] → "cookie" ∉ headerNames (part :: rest)) ∧
      bodyCount [part] + bodyCount rest ≤ 1 := by
  have hwfOrig := hwf
  rw [partsWF, queryNames_cons, headerNames_cons, cookieNames_cons, bodyCount_cons] at hwf
  simp only [List.pairwise_append, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, List.all_eq_true, List.isEmpty_iff] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨hpp, ⟨_, hqR, hqD⟩⟩, ⟨_, hhR, hhD⟩⟩, ⟨_, hcR, hcD⟩⟩, hcv⟩, hdisjC⟩, hbc⟩
  have hppRest : pathPatternWF (pathPattern rest) = true := by
    cases part with
    | captureAll _ _ _ =>
      cases hp : pathPattern rest with
      | nil => rfl
      | cons _ _ => simp [pathPattern, pathPatternWF, hp] at hpp
    | lit _ | capture _ _ _ => simpa [pathPattern, pathPatternWF] using hpp
    | _ => simpa [pathPattern] using hpp
  have hcvAll : ∀ c ∈ cookieNames (part :: rest), validCookieName c = true := by
    intro c hc
    rw [cookieNames_cons] at hc
    exact hcv c hc
  have hcvRest : ∀ c ∈ cookieNames rest, validCookieName c = true :=
    fun c hc ↦ hcvAll c (by rw [cookieNames_cons]; exact List.mem_append_right _ hc)
  have hdisjAll : cookieNames (part :: rest) ≠ [] → "cookie" ∉ headerNames (part :: rest) := by
    intro hne
    rw [cookieNames_cons] at hne
    rcases hdisjC with hemp | hno
    · exact absurd hemp hne
    · rw [headerNames_cons]; exact hno
  have hdisjRest : cookieNames rest = [] ∨ "cookie" ∉ headerNames rest := by
    rcases hdisjC with hemp | hno
    · left; exact (List.append_eq_nil_iff.mp hemp).2
    · right; intro hm; exact hno (List.mem_append_right _ hm)
  refine ⟨?_, hpp,
    fun k hk hm ↦ hqD k hk k hm rfl,
    fun k hk hm ↦ hhD k hk k hm rfl,
    fun k hk hm ↦ hcD k hk k hm rfl,
    hcvAll, hdisjAll, hbc⟩
  simp only [partsWF, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff,
    List.all_eq_true, List.isEmpty_iff]
  exact ⟨⟨⟨⟨⟨⟨hppRest, hqR⟩, hhR⟩, hcR⟩, hcvRest⟩, hdisjRest⟩, by omega⟩

private theorem encodeParts_path_nil_of_pattern_nil (method : Std.Http.Method) :
    ∀ (parts : List RoutePart) (p : Params parts),
      pathPattern parts = [] → (encodeParts method parts p).path = []
  | [], _, _ => rfl
  | part :: rest, p, hp => by
    obtain ⟨v, pr, heq⟩ := encodeParts_cons_eq method part rest p
    rw [heq]
    cases part with
    | lit _ | capture _ _ _ | captureAll _ _ _ => simp [pathPattern] at hp
    | _ =>
      try cases v
      all_goals
        simpa [encodePart] using
          encodeParts_path_nil_of_pattern_nil method rest pr (by simpa [pathPattern] using hp)

private theorem decodeParts_encodeParts_aux (method : Std.Http.Method) :
    ∀ (parts : List RoutePart), LawfulParts parts → partsWF parts = true →
      ∀ (p : Params parts) (req : HttpRequest HttpBody),
      (∀ k ∈ queryNames parts, lookupQueryAll req.query k =
        lookupQueryAll (encodeParts method parts p).query k) →
      (∀ k, normalizeHeaderName k ∈ headerNames parts →
        lookupHeaderAll req.headers k = lookupHeaderAll (encodeParts method parts p).headers k) →
      (∀ k ∈ cookieNames parts,
        lookupCookie req.headers k = lookupCookie (encodeParts method parts p).headers k) →
      (bodyCount parts > 0 → req.body = (encodeParts method parts p).body) →
      decodeParts parts (encodeParts method parts p).path req = .ok p
  | [], _, _, PUnit.unit, _, _, _, _, _ => rfl
  | part :: rest, hlParts, hwf, p, req, hq, hh, hc, hb => by
    have hl1 : part.Lawful := hlParts.head
    have hlr : LawfulParts rest := hlParts.tail
    obtain ⟨hwfRest, hpp, hqDisj, hhDisj, hcDisj, hcvAll, hdisjC, hbc⟩ := partsWF_cons hwf
    have hcvPart : ∀ c ∈ cookieNames [part], validCookieName c = true :=
      fun c hcm ↦ hcvAll c (by rw [cookieNames_cons]; exact List.mem_append_left _ hcm)
    have hcvRest : ∀ c ∈ cookieNames rest, validCookieName c = true :=
      fun c hcm ↦ hcvAll c (by rw [cookieNames_cons]; exact List.mem_append_right _ hcm)
    have hnoCHdrPart : ∀ (_ : cookieNames rest ≠ []), "cookie" ∉ headerNames [part] := by
      intro hne hm
      apply hdisjC
      · rw [cookieNames_cons]; intro h0; exact hne (List.append_eq_nil_iff.mp h0).2
      · rw [headerNames_cons]; exact List.mem_append_left _ hm
    have hnoCHdrRest : ∀ (_ : cookieNames [part] ≠ []), "cookie" ∉ headerNames rest := by
      intro hne hm
      apply hdisjC
      · rw [cookieNames_cons]; intro h0; exact hne (List.append_eq_nil_iff.mp h0).1
      · rw [headerNames_cons]; exact List.mem_append_right _ hm
    have hstep : ∀ (v : part.Param) (pr : Params rest),
        let reqRest := encodeParts method rest pr
        let reqFull := encodePart part v reqRest
        (∀ k ∈ queryNames (part :: rest),
          lookupQueryAll req.query k = lookupQueryAll reqFull.query k) →
        (∀ k, normalizeHeaderName k ∈ headerNames (part :: rest) →
          lookupHeaderAll req.headers k = lookupHeaderAll reqFull.headers k) →
        (∀ k ∈ cookieNames (part :: rest),
          lookupCookie req.headers k = lookupCookie reqFull.headers k) →
        (bodyCount (part :: rest) > 0 → req.body = reqFull.body) →
        decodePart part reqFull.path req = .ok (v, reqRest.path) ∧
          decodeParts rest reqRest.path req = .ok pr := by
      intro v pr reqRest reqFull hqf hhf hcf hbf
      have hpathEmpty : ∀ n α c, part = .captureAll n α c → reqRest.path = [] := by
        intro n α c heqp
        subst heqp
        have hpNil : pathPattern rest = [] := by
          cases hp : pathPattern rest with
          | nil => rfl
          | cons _ _ => simp [pathPattern, pathPatternWF, hp] at hpp
        exact encodeParts_path_nil_of_pattern_nil method rest pr hpNil
      refine ⟨decodePart_encodePart part hl1 v reqRest req hpathEmpty hcvPart
        (fun k hk ↦ hqf k (by rw [queryNames_cons]; exact List.mem_append_left _ hk))
        (fun k hk ↦ encodeParts_lookupQueryAll_nil method rest pr k (hqDisj k hk))
        (fun k hk ↦ hhf k (by rw [headerNames_cons]; exact List.mem_append_left _ hk))
        (fun k hk ↦ encodeParts_lookupHeaderAll_nil method rest pr k (hhDisj _ hk) fun heq ↦ by
          by_contra hne
          exact hnoCHdrPart hne (heq ▸ hk))
        (fun k hk ↦ hcf k (by rw [cookieNames_cons]; exact List.mem_append_left _ hk))
        (fun k hk ↦ encodeParts_lookupCookie_none method rest pr k (hcDisj k hk) hcvRest
          (hnoCHdrRest (by intro h0; simp [h0] at hk)))
        (fun hpos ↦ hbf (by rw [bodyCount_cons]; omega)),
        decodeParts_encodeParts_aux method rest hlr hwfRest pr req
          (fun k hk ↦ (hqf k (by rw [queryNames_cons]; exact List.mem_append_right _ hk)).trans
            (encodePart_lookupQueryAll_of_not_mem part v reqRest k fun hm ↦ hqDisj k hm hk))
          (fun k hk ↦ (hhf k (by rw [headerNames_cons]; exact List.mem_append_right _ hk)).trans
            (encodePart_lookupHeaderAll_of_not_mem part v reqRest k (fun hm ↦ hhDisj _ hm hk)
              fun heq ↦ by
                by_contra hne
                exact hnoCHdrRest hne (heq ▸ hk)))
          (fun k hk ↦ (hcf k (by rw [cookieNames_cons]; exact List.mem_append_right _ hk)).trans
            (encodePart_lookupCookie_of_not_mem part v reqRest k (fun hm ↦ hcDisj k hm hk)
              hcvPart (hnoCHdrPart (by intro h0; simp [h0] at hk))))
          (fun hpos ↦ by
            rw [← encodePart_body_of_zero part v reqRest (by omega)]
            exact hbf (by rw [bodyCount_cons]; omega))⟩
    by_cases hp : part.hasParam
    · by_cases hrest : hasAnyParam rest <;> (
        simp only [encodeParts, decodeParts, hp, hrest, ↓reduceDIte] at hq hh hc hb ⊢
        obtain ⟨h1, h2⟩ := hstep _ _ hq hh hc hb
        simp [h1, h2, bind, Except.bind, pure, Except.pure, cast_cast])
    · simp only [encodeParts, decodeParts, hp] at hq hh hc hb ⊢
      obtain ⟨h1, h2⟩ := hstep _ _ hq hh hc hb
      simp [h1, h2, bind, Except.bind, pure, Except.pure, cast_cast]

/-- Decoding an encoded request always recovers the exact typed request parameters
when every part codec is lawful and `partsWF parts = true`. -/
theorem decodeParts_encodeParts (method : Std.Http.Method) (parts : List RoutePart)
    (hl : LawfulParts parts) (hwf : partsWF parts = true) (p : Params parts) :
    decodeParts parts (encodeParts method parts p).path (encodeParts method parts p) = .ok p :=
  decodeParts_encodeParts_aux method parts hl hwf p (encodeParts method parts p)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)

end RequestSpec

end PolyFunServer.Api
