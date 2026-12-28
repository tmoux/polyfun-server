module

public import PolyFunServer.Api.Request

/-!
# Request-part lawfulness and path-matching soundness

Proves disjointness symmetry, path-matching exclusion, `ReqSlot` separation framing, and
cast-free `RequestSpec.decodeParts_encodeParts`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Schema

/-! ## Request-part list lawfulness -/

/-- Lawfulness of every request part in a `List RoutePart`. -/
class RequestSpec.LawfulParts (parts : List RoutePart) : Prop where
  /-- Every route part in `parts` satisfies `RoutePart.Lawful`. -/
  lawful : ∀ p ∈ parts, p.Lawful

namespace RequestSpec.LawfulParts

instance instNil : RequestSpec.LawfulParts [] where
  lawful _ h := by cases h

instance instCons (p : RoutePart) (rest : List RoutePart)
    [hp : p.Lawful] [hr : RequestSpec.LawfulParts rest] :
    RequestSpec.LawfulParts (p :: rest) where
  lawful q hq := (List.mem_cons.mp hq).elim (· ▸ hp) (hr.lawful q)

/-- The head of a lawful `RoutePart` list is lawful. -/
theorem head {p : RoutePart} {rest : List RoutePart} (h : RequestSpec.LawfulParts (p :: rest)) :
    p.Lawful :=
  h.lawful p List.mem_cons_self

/-- The tail of a lawful `RoutePart` list is lawful. -/
theorem tail {p : RoutePart} {rest : List RoutePart} (h : RequestSpec.LawfulParts (p :: rest)) :
    RequestSpec.LawfulParts rest :=
  ⟨fun q hq ↦ h.lawful q (List.mem_cons_of_mem p hq)⟩

end RequestSpec.LawfulParts

/-! ## Path pattern matching, capture extraction, and disjointness -/

namespace PathPattern

/-- Match a static path pattern against decoded request path segments. -/
def matchesPath : List PathSeg → List String → Bool
  | [], [] => true
  | [.captureAll _], _ => true
  | .captureAll _ :: _, _ => false
  | .lit s :: ps, seg :: segs => s == seg && matchesPath ps segs
  | .capture _ :: ps, _ :: segs => matchesPath ps segs
  | _, _ => false

/-- Extract `(captureName, value)` pairs from decoded path segments matching `pat`. -/
def extractCaptures : List PathSeg → List String → Option (List (String × String))
  | [], [] => some []
  | [.captureAll name], segs => some [(name, String.intercalate "/" segs)]
  | .lit s :: ps, seg :: segs => if s == seg then extractCaptures ps segs else none
  | .capture name :: ps, seg :: segs => (extractCaptures ps segs).map ((name, seg) :: ·)
  | _, _ => none

/-- Decidable sufficient condition guaranteeing two path patterns can never match
the same request path. -/
def disjoint : List PathSeg → List PathSeg → Bool
  | [], [] => false
  | .captureAll _ :: _, _ | _, .captureAll _ :: _ => false
  | .lit s₁ :: r₁, .lit s₂ :: r₂ => s₁ != s₂ || disjoint r₁ r₂
  | _ :: r₁, _ :: r₂ => disjoint r₁ r₂
  | _, _ => true

/-- Symmetry of `PathPattern.disjoint`. -/
theorem disjoint_symm : ∀ (p₁ p₂ : List PathSeg), disjoint p₁ p₂ = disjoint p₂ p₁
  | [], [] => rfl
  | [], .lit _ :: _ | [], .capture _ :: _ | [], .captureAll _ :: _
  | .lit _ :: _, [] | .capture _ :: _, [] | .captureAll _ :: _, []
  | .captureAll _ :: _, .lit _ :: _ | .captureAll _ :: _, .capture _ :: _
  | .captureAll _ :: _, .captureAll _ :: _
  | .lit _ :: _, .captureAll _ :: _ | .capture _ :: _, .captureAll _ :: _ => rfl
  | .lit _ :: r₁, .lit _ :: r₂ => by
    simp only [disjoint, bne_comm, disjoint_symm r₁ r₂]
  | .lit _ :: r₁, .capture _ :: r₂ | .capture _ :: r₁, .lit _ :: r₂
  | .capture _ :: r₁, .capture _ :: r₂ => by
    simp only [disjoint, disjoint_symm r₁ r₂]

/-- Two disjoint path patterns never accept the same request path. -/
theorem not_matches_of_disjoint :
    ∀ {p₁ p₂ : List PathSeg} {path : List String},
      disjoint p₁ p₂ = true → matchesPath p₁ path = true → matchesPath p₂ path = false
  | [], [], _, hd, _
  | .captureAll _ :: _, .lit _ :: _, _, hd, _
  | .captureAll _ :: _, .capture _ :: _, _, hd, _
  | .captureAll _ :: _, .captureAll _ :: _, _, hd, _
  | .lit _ :: _, .captureAll _ :: _, _, hd, _
  | .capture _ :: _, .captureAll _ :: _, _, hd, _
  | .captureAll _ :: _, [], _, hd, _
  | [], .captureAll _ :: _, _, hd, _ => by simp [disjoint] at hd
  | [], .lit _ :: _, [], _, _ | [], .capture _ :: _, [], _, _
  | .lit _ :: _, [], _ :: _, _, _ | .capture _ :: _, [], _ :: _, _, _ => rfl
  | [], .lit _ :: _, _ :: _, _, hm | [], .capture _ :: _, _ :: _, _, hm
  | .lit _ :: _, [], [], _, hm | .capture _ :: _, [], [], _, hm
  | .lit _ :: _, .lit _ :: _, [], _, hm | .lit _ :: _, .capture _ :: _, [], _, hm
  | .capture _ :: _, .lit _ :: _, [], _, hm | .capture _ :: _, .capture _ :: _, [], _, hm => by
    simp [matchesPath] at hm
  | .lit _ :: _, .lit _ :: _, _ :: _, hd, hm => by
    simp only [disjoint, Bool.or_eq_true, bne_iff_ne] at hd
    simp only [matchesPath, Bool.and_eq_true, beq_iff_eq] at hm ⊢
    rcases hd with hne | hrest
    · simp [beq_eq_false_iff_ne.mpr (hm.1 ▸ hne.symm)]
    · simp [not_matches_of_disjoint hrest hm.2]
  | .lit _ :: _, .capture _ :: _, _ :: _, hd, hm => by
    simp only [disjoint] at hd
    simp only [matchesPath, Bool.and_eq_true] at hm ⊢
    exact not_matches_of_disjoint hd hm.2
  | .capture _ :: _, .lit _ :: _, _ :: _, hd, hm => by
    simp only [disjoint] at hd
    simp only [matchesPath] at hm ⊢
    simp [not_matches_of_disjoint hd hm]
  | .capture _ :: _, .capture _ :: _, _ :: _, hd, hm => by
    simp only [disjoint] at hd
    simp only [matchesPath] at hm ⊢
    exact not_matches_of_disjoint hd hm

end PathPattern

/-! ## Request encoding / decoding (cast-free) -/

namespace RequestSpec

/-- Encode `parts` right-to-left so path segments end up in left-to-right wire order. -/
def encodeParts (method : Std.Http.Method) :
    (parts : List RoutePart) → Params parts → HttpRequest HttpBody
  | [], _ => ⟨method, [], [], [], .empty, none⟩
  | part :: rest, p =>
    let v := ParamsCons.fst part.unitParam p
    let pr := ParamsCons.snd (defaultOfNoParams rest) p
    part.encode v (encodeParts method rest pr)

/-- Decode all request parameters from `req` given remaining path segments `remPath`. -/
def decodeParts :
    (parts : List RoutePart) → List String → HttpRequest HttpBody →
      Except DecodeError (Params parts)
  | [], [], _ => .ok PUnit.unit
  | [], extra :: _, _ => .error (.parseError "end of path" extra)
  | part :: rest, remPath, req => do
    let (v, tail) ← part.decode remPath req
    let vr ← decodeParts rest tail req
    pure (ParamsCons.mk part.hasParam (hasAnyParam rest) v vr)

/-! ## Separation-framing and round-trip proofs -/

/-- `encodeParts` preserves the requested HTTP method. -/
theorem encodeParts_method (method : Std.Http.Method) :
    ∀ (parts : List RoutePart), LawfulParts parts →
      ∀ (p : Params parts), (encodeParts method parts p).method = method
  | [], _, _ => rfl
  | part :: rest, hl, p => by
    dsimp only [encodeParts]
    rw [hl.head.encode_method, encodeParts_method method rest hl.tail]

private theorem pathPatternWF_tail {part : RoutePart} {rest : List RoutePart}
    (hwf : pathPatternWF (pathPattern (part :: rest)) = true) :
    pathPatternWF (pathPattern rest) = true := by
  simp only [pathPattern, List.filterMap_cons] at hwf ⊢
  cases hs : part.pathSeg? with
  | none => simpa [hs] using hwf
  | some seg =>
    simp only [hs] at hwf
    cases seg with
    | captureAll _ =>
      cases hr : rest.filterMap (·.pathSeg?) with
      | nil => rfl
      | cons _ _ => simp [pathPatternWF, hr] at hwf
    | lit _ | capture _ => simpa [pathPatternWF] using hwf

/-- Requests produced by `encodeParts` always match the parts' static path pattern. -/
theorem encodeParts_matchesPath (method : Std.Http.Method) :
    ∀ (parts : List RoutePart), LawfulParts parts →
      pathPatternWF (pathPattern parts) = true →
      ∀ (p : Params parts),
        PathPattern.matchesPath (pathPattern parts) (encodeParts method parts p).path = true
  | [], _, _, _ => rfl
  | part :: rest, hl, hwf, p => by
    have ih := encodeParts_matchesPath method rest hl.tail (pathPatternWF_tail hwf)
      (ParamsCons.snd (defaultOfNoParams rest) p)
    have hpath := hl.head.encode_path (ParamsCons.fst part.unitParam p)
      (encodeParts method rest (ParamsCons.snd (defaultOfNoParams rest) p))
    dsimp only [encodeParts, pathPattern] at ih ⊢
    cases hs : part.pathSeg? with
    | none =>
      simp only [hs] at hpath
      simpa [List.filterMap_cons, hs, hpath] using ih
    | some seg =>
      simp only [hs] at hpath
      cases seg with
      | lit s =>
        simp only [List.filterMap_cons, hs, hpath, PathPattern.matchesPath, beq_self_eq_true,
          Bool.true_and]
        exact ih
      | capture _ =>
        rcases hpath with ⟨segVal, heq⟩
        simp only [List.filterMap_cons, hs, heq, PathPattern.matchesPath]
        exact ih
      | captureAll _ =>
        have hnil : rest.filterMap (·.pathSeg?) = [] := by
          cases hr : rest.filterMap (·.pathSeg?) with
          | nil => rfl
          | cons _ _ => simp [pathPattern, hs, hr, pathPatternWF] at hwf
        simp [hs, hnil, PathPattern.matchesPath]

private theorem encodeParts_path_nil (method : Std.Http.Method) :
    ∀ (parts : List RoutePart), LawfulParts parts → pathPattern parts = [] →
      ∀ (p : Params parts), (encodeParts method parts p).path = []
  | [], _, _, _ => rfl
  | part :: rest, hl, hp, p => by
    cases hs : part.pathSeg? with
    | some _ => simp [pathPattern, hs] at hp
    | none =>
      have hpath := hl.head.encode_path (ParamsCons.fst part.unitParam p)
        (encodeParts method rest (ParamsCons.snd (defaultOfNoParams rest) p))
      simp only [hs] at hpath
      have hpRest : pathPattern rest = [] := by
        simpa [pathPattern, List.filterMap_cons, hs] using hp
      dsimp only [encodeParts]
      rw [hpath, encodeParts_path_nil method rest hl.tail hpRest]

private theorem mem_filterMap_cons_of_mem {α : Type _} {β : Type _} {f : α → Option β}
    {a : α} {as : List α} {b : β} (hb : b ∈ as.filterMap f) : b ∈ (a :: as).filterMap f := by
  simp only [List.filterMap_cons]
  cases f a <;> simp [hb]

private theorem encodeParts_emptyAt (method : Std.Http.Method) :
    ∀ (parts : List RoutePart), LawfulParts parts → parts.all (·.wf) = true →
      ∀ (s : ReqSlot), s.isNorm = true →
      (∀ s₀ ∈ parts.filterMap (·.slot?), s₀.disjoint s = true) →
      ∀ (p : Params parts), HttpRequest.EmptyAt s (encodeParts method parts p)
  | [], _, _, s, _, _, _ => HttpRequest.EmptyAt_empty method s
  | part :: rest, hl, hwf, s, hsn, hdisj, p => by
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    have hsame := hl.head.encode_frame hwf.1 s (ParamsCons.fst part.unitParam p)
      (encodeParts method rest (ParamsCons.snd (defaultOfNoParams rest) p)) hsn
      (fun s₀ hs₀ ↦ hdisj s₀ (by simp [hs₀]))
    have hempty := encodeParts_emptyAt method rest hl.tail hwf.2 s hsn
      (fun s₀ hs₀ ↦ hdisj s₀ (mem_filterMap_cons_of_mem hs₀))
      (ParamsCons.snd (defaultOfNoParams rest) p)
    cases s with
    | body => trivial
    | query _ | header _ | cookie _ => exact Eq.trans hsame hempty

/-- Well-formed parts have a well-formed static path pattern. -/
theorem partsWF_pathPatternWF {parts : List RoutePart} (hwf : partsWF parts = true) :
    pathPatternWF (pathPattern parts) = true := by
  simp only [partsWF, Bool.and_eq_true] at hwf
  exact hwf.1.1.1

private theorem partsWF_cons {part : RoutePart} {rest : List RoutePart}
    (hwf : partsWF (part :: rest) = true) :
    partsWF rest = true ∧
      pathPatternWF (pathPattern (part :: rest)) = true ∧
      part.wf = true ∧
      (∀ s₁, part.slot? = some s₁ → ∀ s₂ ∈ rest.filterMap (·.slot?), s₁.disjoint s₂ = true) := by
  simp only [partsWF, Bool.and_eq_true, List.all_cons, decide_eq_true_iff] at hwf
  rcases hwf with ⟨⟨⟨hpp, hcap⟩, ⟨hpwf, hrwf⟩⟩, hslot⟩
  have hcapR : (captureNames (pathPattern rest)).Pairwise (· ≠ ·) := by
    simp only [pathPattern, List.filterMap_cons] at hcap ⊢
    cases hs : part.pathSeg? with
    | none => simpa [hs] using hcap
    | some seg =>
      simp only [hs] at hcap
      cases seg with
      | lit _ => exact hcap
      | capture _ | captureAll _ => exact (List.pairwise_cons.mp hcap).2
  have hslotPair : (∀ s₁, part.slot? = some s₁ →
      ∀ s₂ ∈ rest.filterMap (·.slot?), s₁.disjoint s₂ = true) ∧
      (rest.filterMap (·.slot?)).Pairwise (fun a b ↦ a.disjoint b = true) := by
    simp only [List.filterMap_cons] at hslot
    cases hps : part.slot? with
    | none =>
      refine ⟨(fun _ h ↦ nomatch h), ?_⟩
      simpa [hps] using hslot
    | some s₁ =>
      simp only [hps, List.pairwise_cons] at hslot
      refine ⟨fun s heq s₂ hs₂ ↦ ?_, hslot.2⟩
      cases heq
      exact hslot.1 s₂ hs₂
  exact ⟨by simp [partsWF, pathPatternWF_tail hpp, hcapR, hrwf, hslotPair.2],
    hpp, hpwf, hslotPair.1⟩

private theorem decodeParts_encodeParts_aux (method : Std.Http.Method) :
    ∀ (parts : List RoutePart), LawfulParts parts → partsWF parts = true →
      ∀ (p : Params parts) (req : HttpRequest HttpBody),
      (∀ s ∈ parts.filterMap (·.slot?),
        HttpRequest.SameAt s req (encodeParts method parts p)) →
      decodeParts parts (encodeParts method parts p).path req = .ok p
  | [], _, _, PUnit.unit, _, _ => rfl
  | part :: rest, hl, hwf, p, req, hsame => by
    obtain ⟨hwfRest, hpp, hpwf, hdisj⟩ := partsWF_cons hwf
    have hwfAll : rest.all (·.wf) = true := by
      simp only [partsWF, Bool.and_eq_true] at hwfRest; exact hwfRest.1.2
    have hdec1 : part.decode
        (part.encode (ParamsCons.fst part.unitParam p)
          (encodeParts method rest (ParamsCons.snd (defaultOfNoParams rest) p))).path req =
        .ok (ParamsCons.fst part.unitParam p,
          (encodeParts method rest (ParamsCons.snd (defaultOfNoParams rest) p)).path) :=
      hl.head.decode_encode hpwf (ParamsCons.fst part.unitParam p)
        (encodeParts method rest (ParamsCons.snd (defaultOfNoParams rest) p)) req
        (fun n hs ↦ by
          have hnil : pathPattern rest = [] := by
            simp only [pathPattern, List.filterMap_cons, hs] at hpp ⊢
            cases hr : rest.filterMap (·.pathSeg?) with
            | nil => rfl
            | cons _ _ => simp [hr, pathPatternWF] at hpp
          exact encodeParts_path_nil method rest hl.tail hnil _)
        (fun s hs ↦ hsame s (by simp [hs]))
        (fun s hs ↦ encodeParts_emptyAt method rest hl.tail hwfAll s
          (hl.head.slot_norm s hs) (fun s₀ hs₀ ↦ (ReqSlot.disjoint_symm _ _).symm ▸
            hdisj s hs s₀ hs₀) _)
    have hdec2 : decodeParts rest
        (encodeParts method rest (ParamsCons.snd (defaultOfNoParams rest) p)).path req =
        .ok (ParamsCons.snd (defaultOfNoParams rest) p) :=
      decodeParts_encodeParts_aux method rest hl.tail hwfRest _ req fun s hs ↦
        (hsame s (mem_filterMap_cons_of_mem hs)).trans
          (hl.head.encode_frame hpwf s (ParamsCons.fst part.unitParam p) _
            (by
              rcases List.mem_filterMap.mp hs with ⟨p₀, hp₀, hp₀s⟩
              exact (hl.tail.lawful p₀ hp₀).slot_norm s hp₀s)
            (fun s₀ hs₀ ↦ hdisj s₀ hs₀ s hs))
    have hmk := ParamsCons.mk_fst_snd part.unitParam (defaultOfNoParams rest) p
    simp only [encodeParts, decodeParts, hdec1, hdec2, hmk,
      bind, Except.bind, pure, Except.pure]

/-- Decoding an encoded request always recovers the exact typed request parameters
when every part is lawful and `partsWF parts = true`. -/
theorem decodeParts_encodeParts (method : Std.Http.Method) (parts : List RoutePart)
    (hl : LawfulParts parts) (hwf : partsWF parts = true) (p : Params parts) :
    decodeParts parts (encodeParts method parts p).path (encodeParts method parts p) = .ok p :=
  decodeParts_encodeParts_aux method parts hl hwf p (encodeParts method parts p)
    fun s _ ↦ HttpRequest.SameAt.refl s _

end RequestSpec

end PolyFunServer.Api
