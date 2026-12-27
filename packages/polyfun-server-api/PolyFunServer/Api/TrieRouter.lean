module

public import PolyFunServer.Api.Middleware
public import PolyFunServer.Api.Soundness.Middleware

/-!
# Compiled prefix-trie HTTP router

Compiles an `ApiSpec S_in S_out` into a state-independent prefix trie (`RouteTrie`)
keyed by static path segments, dynamic `.capture` segments, and trailing `.captureAll`
wildcards. Avoids scanning disjoint path subtrees on every request while preserving
exact routing semantics:

* `RouteTrie.mem_lookup_ofList`: trie lookup returns exactly the entries whose static
  `PathPattern` matches `req.path`.
* `RouteTrie.matchRequestAt_compile_ok_iff`: under `api.WellFormedAt s = true`,
  trie matching accepts the exact same typed requests as `ApiSpec.matchRequestAt`.
* `RouteTrie.matchRequestAt_compile_notFound_iff`,
  `RouteTrie.matchRequestAt_compile_badRequest_iff`, and
  `RouteTrie.matchRequestAt_compile_methodNotAllowed_iff`: trie and linear matching agree
  unconditionally on `404` status, `400` status, and the `405` allowed-method set.
  Note: when `api` is non-well-formed, candidate ordering (`literals` before `capture`
  before `catchAll`) can change which overlapping route's `.ok` or `.badRequest` detail
  wins; for `405`, the order of methods in `Allow` may differ from declaration order.
* `RouteTrie.matchRequestAt_compile_encodeRequestAt`: round-trip matching theorem.
* `httpServerFast` / `httpServerFastExcept`: drop-in `Middleware` replacements for
  `httpServer` / `httpServerExcept` compiling the trie once per API, with
  `WithinCharge` and end-to-end client-server round-trip theorems.
-/

@[expose] public section

namespace PolyFunServer.Api

universe v

open PFunctor PolyFunServer.Core

/-! ## State-independent compiled route entries -/

/-- A leaf endpoint paired with its state-independent embedding into `api`'s request sum. -/
structure CompiledRoute {S_in S_out : Type} (api : ApiSpec S_in S_out) : Type 1 where
  /-- Leaf endpoint specification. -/
  ep : Endpoint S_in S_out
  /-- Embedding of this endpoint's request into `api.toTransitionSpec.Req s`. -/
  inject : ∀ s : S_in, ep.toTransitionSpec.Req s → api.toTransitionSpec.Req s

namespace CompiledRoute

/-- Post-compose a route's injection with an embedding into a larger `ApiSpec`. -/
def mapInject {S_in S_out : Type} {a b : ApiSpec S_in S_out}
    (f : ∀ s : S_in, a.toTransitionSpec.Req s → b.toTransitionSpec.Req s)
    (r : CompiledRoute a) : CompiledRoute b where
  ep := r.ep
  inject s req := f s (r.inject s req)

/-- Static path pattern of a compiled route. -/
def pathPattern {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (r : CompiledRoute api) : List PathSeg :=
  RequestSpec.pathPattern r.ep.parts

/-- Match and decode `req` against a single compiled route at state `s`. -/
def matchAt {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (r : CompiledRoute api) (s : S_in) (req : HttpRequest HttpBody) :
    MatchResult (api.toTransitionSpec.Req s) :=
  (r.ep.matchRequestAt s req).map (r.inject s)

end CompiledRoute

namespace ApiSpec

/-- Flatten an `ApiSpec` into its list of state-independent compiled routes. -/
def compiledRoutes {S_in S_out : Type} :
    (api : ApiSpec S_in S_out) → List (CompiledRoute api)
  | .empty => []
  | .endpoint ep => [⟨ep, fun _ r ↦ r⟩]
  | .alt l r =>
    l.compiledRoutes.map (CompiledRoute.mapInject fun _ ↦ Sum.inl) ++
    r.compiledRoutes.map (CompiledRoute.mapInject fun _ ↦ Sum.inr)

/-- Flattening `api.compiledRoutes` recovers `api.endpoints` in declaration order. -/
@[simp]
theorem map_ep_compiledRoutes {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out),
      api.compiledRoutes.map (·.ep) = api.endpoints
  | .empty => rfl
  | .endpoint _ => rfl
  | .alt l r => by
    simp only [compiledRoutes, endpoints, List.map_append, List.map_map]
    rw [← map_ep_compiledRoutes l, ← map_ep_compiledRoutes r]
    rfl

end ApiSpec

/-! ## Prefix trie data structure -/

/-- Prefix-trie node over static `PathSeg` patterns.
At each segment, literal children are checked before single-segment captures, followed by
any trailing `.captureAll` routes rooted at this node. -/
inductive RouteTrie (α : Type 1) : Type 1 where
  /-- Node storing exact-end entries, catch-all entries, an optional capture child, and
  literal-segment children. -/
  | node (exact : List α) (catchAll : List α) (capture : Option (RouteTrie α))
      (literals : List (String × RouteTrie α)) : RouteTrie α

namespace RouteTrie

/-- Empty prefix trie. -/
def empty {α : Type 1} : RouteTrie α :=
  .node [] [] none []

/-- Update or create the child trie associated with literal segment `seg`. -/
def updateLiteral {α : Type 1} (seg : String) (f : RouteTrie α → RouteTrie α) :
    List (String × RouteTrie α) → List (String × RouteTrie α)
  | [] => [(seg, f empty)]
  | (k, child) :: rest =>
    if k == seg then (k, f child) :: rest
    else (k, child) :: updateLiteral seg f rest

/-- Insert `entry` under static path pattern `pat`.
Non-terminal `.captureAll` patterns are ignored because `PathPattern.matchesPath` rejects them. -/
def insert {α : Type 1} (entry : α) : List PathSeg → RouteTrie α → RouteTrie α
  | [], .node ex ca cap lits => .node (entry :: ex) ca cap lits
  | [.captureAll _], .node ex ca cap lits => .node ex (entry :: ca) cap lits
  | .captureAll _ :: _ :: _, t => t
  | .capture _ :: rest, .node ex ca cap lits =>
    let child := insert entry rest (cap.getD empty)
    .node ex ca (some child) lits
  | .lit seg :: rest, .node ex ca cap lits =>
    .node ex ca cap (updateLiteral seg (insert entry rest) lits)

/-- Lookup the child trie for literal segment `seg`. -/
def findLiteral {α : Type 1} (seg : String) :
    List (String × RouteTrie α) → Option (RouteTrie α)
  | [] => none
  | (k, child) :: rest => if k == seg then some child else findLiteral seg rest

/-- Concatenate two lists without allocating when either side is empty. -/
@[inline] def appendFast {α : Type 1} (xs ys : List α) : List α :=
  match xs, ys with
  | [], _ => ys
  | _, [] => xs
  | _, _ => xs ++ ys

@[simp]
private theorem appendFast_eq {α : Type 1} (xs ys : List α) : appendFast xs ys = xs ++ ys := by
  cases xs <;> cases ys <;> simp [appendFast]

/-- Collect all entries whose static path pattern matches `segs`. -/
def lookup {α : Type 1} : RouteTrie α → List String → List α
  | .node ex ca _ _, [] => appendFast ex ca
  | .node _ ca cap lits, seg :: rest =>
    let fromLit := match findLiteral seg lits with | some c => c.lookup rest | none => []
    let fromCap := match cap with | some c => c.lookup rest | none => []
    appendFast (appendFast fromLit fromCap) ca

/-- Build a prefix trie from a list of entries using `patOf` to extract each path pattern. -/
def ofList {α : Type 1} (patOf : α → List PathSeg) (entries : List α) : RouteTrie α :=
  entries.foldr (fun e acc ↦ insert e (patOf e) acc) empty

/-- Compile an `ApiSpec` into a state-independent prefix trie. -/
def compile {S_in S_out : Type} (api : ApiSpec S_in S_out) :
    RouteTrie (CompiledRoute api) :=
  ofList CompiledRoute.pathPattern api.compiledRoutes

/-- Fold `MatchResult.orElse` over candidate compiled routes, short-circuiting immediately
on `.ok` so remaining candidates are not decoded. (A `.badRequest` must still check remaining
candidates in case a later overlapping route returns `.ok`.) -/
def matchCandidates {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (s : S_in) (req : HttpRequest HttpBody) :
    List (CompiledRoute api) → MatchResult (api.toTransitionSpec.Req s)
  | [] => .notFound
  | r :: rs =>
    match r.matchAt s req with
    | .ok v => .ok v
    | res => res.orElse (matchCandidates s req rs)

@[simp]
private theorem matchCandidates_cons {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (s : S_in) (req : HttpRequest HttpBody) (r : CompiledRoute api)
    (rs : List (CompiledRoute api)) :
    matchCandidates s req (r :: rs) = (r.matchAt s req).orElse (matchCandidates s req rs) := by
  simp only [matchCandidates]
  cases r.matchAt s req <;> rfl

/-- Match and decode `req` at state `s` using a compiled prefix trie. -/
def matchRequestAt {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (trie : RouteTrie (CompiledRoute api)) (s : S_in) (req : HttpRequest HttpBody) :
    MatchResult (api.toTransitionSpec.Req s) :=
  matchCandidates s req (trie.lookup req.path)

/-! ## Trie lookup completeness and soundness proofs -/

/-- Looking up any path in the empty trie returns `[]`. -/
@[simp]
theorem lookup_empty {α : Type 1} (segs : List String) :
    (empty (α := α)).lookup segs = [] := by
  cases segs <;> simp [empty, lookup, appendFast_eq, findLiteral]

private theorem findLiteral_updateLiteral_eq {α : Type 1} (seg : String)
    (f : RouteTrie α → RouteTrie α) :
    ∀ (lits : List (String × RouteTrie α)),
      findLiteral seg (updateLiteral seg f lits) =
        some (f ((findLiteral seg lits).getD empty))
  | [] => by simp [updateLiteral, findLiteral]
  | (k, c) :: rest => by
    unfold updateLiteral findLiteral
    by_cases hk : (k == seg) = true
    · simp [hk]
    · simp [hk, findLiteral_updateLiteral_eq seg f rest]

private theorem findLiteral_updateLiteral_ne {α : Type 1} {seg target : String}
    (hne : seg ≠ target) (f : RouteTrie α → RouteTrie α) :
    ∀ (lits : List (String × RouteTrie α)),
      findLiteral target (updateLiteral seg f lits) = findLiteral target lits
  | [] => by
    have h : (seg == target) = false := beq_false_of_ne hne
    simp [updateLiteral, findLiteral, h]
  | (k, c) :: rest => by
    unfold updateLiteral
    by_cases hk : (k == seg) = true
    · have hk' : k = seg := eq_of_beq hk
      have hkt : (k == target) = false := beq_false_of_ne (hk' ▸ hne)
      simp [hk, findLiteral, hkt]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, findLiteral]
      by_cases hkt : (k == target) = true
      · simp [hkt]
      · simp [hkt, findLiteral_updateLiteral_ne hne f rest]

/-- Inserting `entry` under `pat` adds `entry` to `lookup segs` iff `pat` matches `segs`,
leaving every other entry's membership unchanged. -/
theorem mem_lookup_insert {α : Type 1} (entry : α) :
    ∀ (pat : List PathSeg) (t : RouteTrie α) (segs : List String) (x : α),
      x ∈ (insert entry pat t).lookup segs ↔
        (x = entry ∧ PathPattern.matchesPath pat segs = true) ∨ x ∈ t.lookup segs
  | [], .node ex ca cap lits, [], x => by
    simp [insert, lookup, appendFast_eq, PathPattern.matchesPath]
  | [], .node ex ca cap lits, _ :: _, x => by
    simp [insert, lookup, appendFast_eq, PathPattern.matchesPath]
  | [.captureAll _], .node ex ca cap lits, [], x => by
    simp [insert, lookup, appendFast_eq, PathPattern.matchesPath]; tauto
  | [.captureAll _], .node ex ca cap lits, _ :: _, x => by
    simp [insert, lookup, appendFast_eq, PathPattern.matchesPath]; tauto
  | .captureAll _ :: _ :: _, _, _, _ => by
    simp [insert, PathPattern.matchesPath]
  | .capture _ :: _, .node ex ca cap lits, [], x => by
    simp [insert, lookup, PathPattern.matchesPath]
  | .capture _ :: prest, .node ex ca cap lits, _ :: rest, x => by
    simp only [insert, lookup, appendFast_eq, PathPattern.matchesPath, List.mem_append]
    cases cap with
    | none =>
      have ih := mem_lookup_insert entry prest empty rest x
      simp only [lookup_empty, List.not_mem_nil, or_false] at ih
      simp only [Option.getD_none, ih, List.not_mem_nil]; tauto
    | some c =>
      have ih := mem_lookup_insert entry prest c rest x
      simp only [Option.getD_some, ih]; tauto
  | .lit _ :: _, .node ex ca cap lits, [], x => by
    simp [insert, lookup, PathPattern.matchesPath]
  | .lit pseg :: prest, .node ex ca cap lits, seg :: rest, x => by
    simp only [insert, lookup, appendFast_eq, PathPattern.matchesPath, List.mem_append]
    by_cases hseg : pseg = seg
    · subst hseg
      rw [findLiteral_updateLiteral_eq]
      simp only [beq_self_eq_true, Bool.true_and]
      cases hf : findLiteral pseg lits with
      | none =>
        have ih := mem_lookup_insert entry prest empty rest x
        simp only [lookup_empty, List.not_mem_nil, or_false] at ih
        simp only [Option.getD_none, ih, List.not_mem_nil, false_or]; tauto
      | some c =>
        have ih := mem_lookup_insert entry prest c rest x
        simp only [Option.getD_some, ih]; tauto
    · rw [findLiteral_updateLiteral_ne hseg]
      have hbeq : (pseg == seg) = false := beq_false_of_ne hseg
      simp [hbeq]

/-- `ofList` lookup returns exactly those entries in `entries` whose pattern matches `segs`. -/
theorem mem_lookup_ofList {α : Type 1} (patOf : α → List PathSeg) :
    ∀ (entries : List α) (segs : List String) (x : α),
      x ∈ (ofList patOf entries).lookup segs ↔
        x ∈ entries ∧ PathPattern.matchesPath (patOf x) segs = true
  | [], _, _ => by simp [ofList]
  | e :: es, segs, x => by
    change x ∈ (insert e (patOf e) (ofList patOf es)).lookup segs ↔ _
    rw [mem_lookup_insert, mem_lookup_ofList patOf es segs x]
    constructor
    · rintro (⟨rfl, hm⟩ | ⟨hx, hm⟩)
      · exact ⟨by simp, hm⟩
      · exact ⟨by simp [hx], hm⟩
    · rintro ⟨hx, hm⟩
      simp only [List.mem_cons] at hx
      exact hx.elim (fun h ↦ Or.inl ⟨h, h ▸ hm⟩) (fun h ↦ Or.inr ⟨h, hm⟩)

/-- Exact membership characterization of `RouteTrie.compile`. -/
theorem mem_lookup_compile {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (segs : List String) (r : CompiledRoute api) :
    r ∈ (compile api).lookup segs ↔
      r ∈ api.compiledRoutes ∧ PathPattern.matchesPath r.pathPattern segs = true :=
  mem_lookup_ofList CompiledRoute.pathPattern api.compiledRoutes segs r

/-! ## Equivalence with `ApiSpec.matchRequestAt` -/

private theorem matchResult_orElse_eq_ok_iff {α : Type} {x y : MatchResult α} {v : α} :
    x.orElse y = .ok v ↔ x = .ok v ∨ ((∀ a, x ≠ .ok a) ∧ y = .ok v) := by
  cases x <;> cases y <;> simp [MatchResult.orElse]

private theorem matchResult_orElse_eq_notFound_iff {α : Type} {x y : MatchResult α} :
    x.orElse y = .notFound ↔ x = .notFound ∧ y = .notFound := by
  cases x <;> cases y <;> simp [MatchResult.orElse]

private theorem matchResult_map_eq_ok_iff {α β : Type} {f : α → β} {m : MatchResult α} {b : β} :
    m.map f = .ok b ↔ ∃ a, m = .ok a ∧ f a = b := by
  cases m <;> simp [MatchResult.map]

private theorem matchResult_map_eq_notFound_iff {α β : Type} {f : α → β} {m : MatchResult α} :
    m.map f = .notFound ↔ m = .notFound := by
  cases m <;> simp [MatchResult.map]

private theorem endpoint_matchRequestAt_ok_props {S_in S_out : Type}
    {ep : Endpoint S_in S_out} {s : S_in} {req : HttpRequest HttpBody}
    {x : ep.toTransitionSpec.Req s} (h : ep.matchRequestAt s req = .ok x) :
    ep.guard.check s = some x.1.val ∧
      req.method = ep.method ∧
      PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path = true := by
  unfold Endpoint.matchRequestAt at h
  split at h
  · cases h
  rename_i c hc
  split at h
  · rename_i hp
    split at h
    · rename_i hm
      split at h
      · cases h; exact ⟨hc, hm, hp⟩
      · cases h
    · cases h
  · cases h

private theorem endpoint_matchRequestAt_notFound_of_not_matches {S_in S_out : Type}
    {ep : Endpoint S_in S_out} {s : S_in} {req : HttpRequest HttpBody}
    (hnp : PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path = false) :
    ep.matchRequestAt s req = .notFound := by
  unfold Endpoint.matchRequestAt
  split
  · rfl
  · simp [hnp]

private theorem compiledRoute_active {S_in S_out : Type} {api : ApiSpec S_in S_out}
    {c : CompiledRoute api} {s : S_in} {ctx : c.ep.guard.Ctx}
    (hmem : c ∈ api.compiledRoutes) (hchk : c.ep.guard.check s = some ctx) :
    c.ep ∈ api.activeEndpoints s := by
  have hep : c.ep ∈ api.endpoints := by
    rw [← ApiSpec.map_ep_compiledRoutes api]
    exact List.mem_map_of_mem hmem
  simp [ApiSpec.activeEndpoints, hep, hchk]

private theorem compiledRoute_matchAt_active_and_pat {S_in S_out : Type} {api : ApiSpec S_in S_out}
    {c : CompiledRoute api} {s : S_in} {req : HttpRequest HttpBody}
    {v : api.toTransitionSpec.Req s} (hmem : c ∈ api.compiledRoutes)
    (h : c.matchAt s req = .ok v) :
    c.ep ∈ api.activeEndpoints s ∧
      req.method = (RoutePattern.ofEndpoint c.ep).1 ∧
      PathPattern.matchesPath c.pathPattern req.path = true := by
  rw [CompiledRoute.matchAt, matchResult_map_eq_ok_iff] at h
  obtain ⟨x, hx, _⟩ := h
  obtain ⟨hchk, hm, hp⟩ := endpoint_matchRequestAt_ok_props hx
  exact ⟨compiledRoute_active hmem hchk, hm, hp⟩

private theorem matchAt_mapInject_ok_iff {S_in S_out : Type} {a b : ApiSpec S_in S_out}
    (f : ∀ s : S_in, a.toTransitionSpec.Req s → b.toTransitionSpec.Req s)
    (c : CompiledRoute a) (s : S_in) (req : HttpRequest HttpBody)
    (v : b.toTransitionSpec.Req s) :
    (c.mapInject f).matchAt s req = .ok v ↔ ∃ u, c.matchAt s req = .ok u ∧ f s u = v := by
  simp only [CompiledRoute.matchAt, CompiledRoute.mapInject, matchResult_map_eq_ok_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c.inject s x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

private theorem api_matchRequestAt_ok_imp_exists {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody)
      (v : api.toTransitionSpec.Req s),
      api.matchRequestAt s req = .ok v → ∃ c ∈ api.compiledRoutes, c.matchAt s req = .ok v
  | .empty, _, _, v, _ => nomatch v
  | .endpoint ep, s, req, v, h => by
    refine ⟨⟨ep, fun _ r ↦ r⟩, by simp [ApiSpec.compiledRoutes], ?_⟩
    change MatchResult.map (fun r ↦ r) (ep.matchRequestAt s req) = .ok v
    exact matchResult_map_eq_ok_iff.mpr ⟨v, h, rfl⟩
  | .alt l r, s, req, v, h => by
    let v' : l.toTransitionSpec.Req s ⊕ r.toTransitionSpec.Req s := v
    have h' : ((l.matchRequestAt s req).map Sum.inl).orElse ((r.matchRequestAt s req).map Sum.inr) =
        .ok v' := h
    rw [matchResult_orElse_eq_ok_iff] at h'
    rcases h' with hl | ⟨_, hr⟩
    · obtain ⟨u, hu, rfl⟩ := matchResult_map_eq_ok_iff.mp hl
      obtain ⟨c, hc, hcm⟩ := api_matchRequestAt_ok_imp_exists l s req u hu
      refine ⟨c.mapInject (fun _ ↦ Sum.inl), ?_, ?_⟩
      · simp only [ApiSpec.compiledRoutes, List.mem_append, List.mem_map]
        exact Or.inl ⟨c, hc, rfl⟩
      · exact (matchAt_mapInject_ok_iff _ c s req _).mpr ⟨u, hcm, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := matchResult_map_eq_ok_iff.mp hr
      obtain ⟨c, hc, hcm⟩ := api_matchRequestAt_ok_imp_exists r s req u hu
      refine ⟨c.mapInject (fun _ ↦ Sum.inr), ?_, ?_⟩
      · simp only [ApiSpec.compiledRoutes, List.mem_append, List.mem_map]
        exact Or.inr ⟨c, hc, rfl⟩
      · exact (matchAt_mapInject_ok_iff _ c s req _).mpr ⟨u, hcm, rfl⟩

private theorem exists_compiledRoute_imp_api_matchRequestAt_ok {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in), api.WellFormedAt s = true →
      ∀ (req : HttpRequest HttpBody) (c : CompiledRoute api) (v : api.toTransitionSpec.Req s),
        c ∈ api.compiledRoutes → c.matchAt s req = .ok v → api.matchRequestAt s req = .ok v
  | .empty, _, _, _, _, v, _, _ => nomatch v
  | .endpoint ep, s, _, req, c, v, hm, hok => by
    simp only [ApiSpec.compiledRoutes, List.mem_singleton] at hm
    subst hm
    change MatchResult.map (fun r ↦ r) (ep.matchRequestAt s req) = .ok v at hok
    obtain ⟨x, hx, rfl⟩ := matchResult_map_eq_ok_iff.mp hok
    exact hx
  | .alt l r, s, hwf, req, c, v, hm, hok => by
    rw [ApiSpec.wellFormedAt_alt_iff] at hwf
    simp only [ApiSpec.compiledRoutes, List.mem_append, List.mem_map] at hm
    let v' : l.toTransitionSpec.Req s ⊕ r.toTransitionSpec.Req s := v
    change ((l.matchRequestAt s req).map Sum.inl).orElse ((r.matchRequestAt s req).map Sum.inr) =
      .ok v'
    rw [matchResult_orElse_eq_ok_iff]
    rcases hm with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
    · left
      obtain ⟨u, hu, rfl⟩ := (matchAt_mapInject_ok_iff _ c' s req v).mp hok
      have hl := exists_compiledRoute_imp_api_matchRequestAt_ok l s hwf.1 req c' u hc' hu
      exact matchResult_map_eq_ok_iff.mpr ⟨u, hl, rfl⟩
    · right
      obtain ⟨u, hu, rfl⟩ := (matchAt_mapInject_ok_iff _ c' s req v).mp hok
      have ⟨hactR, hmR, hpR⟩ := compiledRoute_matchAt_active_and_pat hc' hu
      refine ⟨?_, ?_⟩
      · intro a ha
        obtain ⟨u', hu', _⟩ := matchResult_map_eq_ok_iff.mp ha
        obtain ⟨cL, hcL, hcmL⟩ := api_matchRequestAt_ok_imp_exists l s req u' hu'
        have ⟨hactL, hmL, hpL⟩ := compiledRoute_matchAt_active_and_pat hcL hcmL
        have hdisj := hwf.2.2 cL.ep hactL c'.ep hactR
        simp only [RoutePattern.disjoint, Bool.or_eq_true, decide_eq_true_eq] at hdisj
        rcases hdisj with hne | hpd
        · exact hne (hmL.symm.trans hmR)
        · exact Bool.false_ne_true
            ((PathPattern.not_matches_of_disjoint hpd hpL).symm.trans hpR)
      · have hr := exists_compiledRoute_imp_api_matchRequestAt_ok r s hwf.2.1 req c' u hc' hu
        exact matchResult_map_eq_ok_iff.mpr ⟨u, hr, rfl⟩

private theorem api_matchRequestAt_ok_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (hwf : api.WellFormedAt s = true)
    (req : HttpRequest HttpBody) (v : api.toTransitionSpec.Req s) :
    api.matchRequestAt s req = .ok v ↔ ∃ c ∈ api.compiledRoutes, c.matchAt s req = .ok v :=
  ⟨api_matchRequestAt_ok_imp_exists api s req v,
    fun ⟨c, hm, hok⟩ ↦ exists_compiledRoute_imp_api_matchRequestAt_ok api s hwf req c v hm hok⟩

private theorem compiledRoute_matchAt_unique {S_in S_out : Type} {api : ApiSpec S_in S_out}
    {s : S_in} (hwf : api.WellFormedAt s = true) {req : HttpRequest HttpBody}
    {c₁ c₂ : CompiledRoute api} (hm₁ : c₁ ∈ api.compiledRoutes) (hm₂ : c₂ ∈ api.compiledRoutes)
    {v₁ v₂ : api.toTransitionSpec.Req s}
    (h₁ : c₁.matchAt s req = .ok v₁) (h₂ : c₂.matchAt s req = .ok v₂) :
    v₁ = v₂ := by
  have heq₁ := exists_compiledRoute_imp_api_matchRequestAt_ok api s hwf req c₁ v₁ hm₁ h₁
  have heq₂ := exists_compiledRoute_imp_api_matchRequestAt_ok api s hwf req c₂ v₂ hm₂ h₂
  exact MatchResult.ok.inj (heq₁.symm.trans heq₂)

private theorem matchCandidates_eq_ok_imp {S_in S_out : Type} {api : ApiSpec S_in S_out}
    {s : S_in} {req : HttpRequest HttpBody} :
    ∀ {cs : List (CompiledRoute api)} {v : api.toTransitionSpec.Req s},
      matchCandidates s req cs = .ok v → ∃ r ∈ cs, r.matchAt s req = .ok v
  | [], _, h => by simp [matchCandidates] at h
  | r :: rs, v, h => by
    rw [matchCandidates_cons, matchResult_orElse_eq_ok_iff] at h
    rcases h with h1 | ⟨_, h2⟩
    · exact ⟨r, by simp, h1⟩
    · obtain ⟨r', hm, hr'⟩ := matchCandidates_eq_ok_imp h2
      exact ⟨r', by simp [hm], hr'⟩

private theorem exists_imp_matchCandidates_eq_ok {S_in S_out : Type} {api : ApiSpec S_in S_out}
    {s : S_in} {req : HttpRequest HttpBody} :
    ∀ {cs : List (CompiledRoute api)} {r : CompiledRoute api} {v : api.toTransitionSpec.Req s},
      r ∈ cs → r.matchAt s req = .ok v →
      (∀ r' ∈ cs, ∀ w, r'.matchAt s req = .ok w → w = v) →
      matchCandidates s req cs = .ok v
  | [], _, _, hm, _, _ => nomatch hm
  | c :: cs, r, v, hm, hok, huniq => by
    rw [matchCandidates_cons, matchResult_orElse_eq_ok_iff]
    cases hc : c.matchAt s req with
    | ok w => exact Or.inl (congrArg MatchResult.ok (huniq c (by simp) w hc))
    | badRequest _ | methodNotAllowed _ | notFound =>
      refine Or.inr ⟨by simp, ?_⟩
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hmem
      · simp [hc] at hok
      · exact exists_imp_matchCandidates_eq_ok hmem hok
          (fun r' hr' w hw ↦ huniq r' (by simp [hr']) w hw)

private theorem matchCandidates_eq_notFound_iff {S_in S_out : Type} {api : ApiSpec S_in S_out}
    {s : S_in} {req : HttpRequest HttpBody} :
    ∀ {cs : List (CompiledRoute api)},
      matchCandidates s req cs = .notFound ↔ ∀ c ∈ cs, c.ep.matchRequestAt s req = .notFound
  | [] => by simp [matchCandidates]
  | c :: cs => by
    rw [matchCandidates_cons, matchResult_orElse_eq_notFound_iff, CompiledRoute.matchAt,
      matchResult_map_eq_notFound_iff, matchCandidates_eq_notFound_iff]
    simp

private theorem api_matchRequestAt_eq_notFound_iff {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody),
      api.matchRequestAt s req = .notFound ↔
        ∀ c ∈ api.compiledRoutes, c.ep.matchRequestAt s req = .notFound
  | .empty, _, _ => by simp [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes]
  | .endpoint ep, s, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.mem_singleton, forall_eq]
    rfl
  | .alt l r, s, req => by
    change ((l.matchRequestAt s req).map Sum.inl).orElse ((r.matchRequestAt s req).map Sum.inr) =
      .notFound ↔ _
    rw [matchResult_orElse_eq_notFound_iff,
      matchResult_map_eq_notFound_iff, matchResult_map_eq_notFound_iff,
      api_matchRequestAt_eq_notFound_iff l, api_matchRequestAt_eq_notFound_iff r]
    simp [ApiSpec.compiledRoutes, CompiledRoute.mapInject, or_imp, forall_and]

/-- **Equivalence theorem.** For any `api` well-formed at state `s`, the compiled prefix trie
accepts the exact same typed requests as `ApiSpec.matchRequestAt`. -/
theorem matchRequestAt_compile_ok_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (hwf : api.WellFormedAt s = true)
    (req : HttpRequest HttpBody) (v : api.toTransitionSpec.Req s) :
    (compile api).matchRequestAt s req = .ok v ↔ api.matchRequestAt s req = .ok v := by
  rw [matchRequestAt, api_matchRequestAt_ok_iff api s hwf req v]
  constructor
  · intro h
    obtain ⟨c, hc, hcm⟩ := matchCandidates_eq_ok_imp h
    exact ⟨c, ((mem_lookup_compile api req.path c).mp hc).1, hcm⟩
  · rintro ⟨c, hc, hcm⟩
    have hpat := (compiledRoute_matchAt_active_and_pat hc hcm).2.2
    have hmemTrie := (mem_lookup_compile api req.path c).mpr ⟨hc, hpat⟩
    refine exists_imp_matchCandidates_eq_ok hmemTrie hcm fun c' hc' w hw ↦ ?_
    exact compiledRoute_matchAt_unique hwf ((mem_lookup_compile api req.path c').mp hc').1 hc hw hcm

/-- **404 equivalence.** Trie and linear matching agree unconditionally on `.notFound`. -/
theorem matchRequestAt_compile_notFound_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody) :
    (compile api).matchRequestAt s req = .notFound ↔ api.matchRequestAt s req = .notFound := by
  rw [matchRequestAt, matchCandidates_eq_notFound_iff, api_matchRequestAt_eq_notFound_iff]
  constructor
  · intro h c hc
    cases hpat : PathPattern.matchesPath c.pathPattern req.path with
    | false => exact endpoint_matchRequestAt_notFound_of_not_matches hpat
    | true => exact h c ((mem_lookup_compile api req.path c).mpr ⟨hc, hpat⟩)
  · intro h c hc
    exact h c ((mem_lookup_compile api req.path c).mp hc).1

private theorem matchResult_orElse_isBadRequest_iff {α : Type} {x y : MatchResult α} :
    (∃ d, x.orElse y = .badRequest d) ↔
      (∀ a, x ≠ .ok a) ∧ (∀ b, y ≠ .ok b) ∧
        ((∃ d, x = .badRequest d) ∨ (∃ d, y = .badRequest d)) := by
  cases x <;> cases y <;> simp [MatchResult.orElse]

private theorem matchResult_map_isBadRequest_iff {α β : Type} {f : α → β} {m : MatchResult α} :
    (∃ d, m.map f = .badRequest d) ↔ ∃ d, m = .badRequest d := by
  cases m <;> simp [MatchResult.map]

private theorem matchResult_map_isOk_iff {α β : Type} {f : α → β} {m : MatchResult α} :
    (∀ b, m.map f ≠ .ok b) ↔ ∀ a, m ≠ .ok a := by
  cases m <;> simp [MatchResult.map]

private theorem matchCandidates_no_ok_iff {S_in S_out : Type} {api : ApiSpec S_in S_out}
    {s : S_in} {req : HttpRequest HttpBody} :
    ∀ {cs : List (CompiledRoute api)},
      (∀ v, matchCandidates s req cs ≠ .ok v) ↔
        ∀ c ∈ cs, ∀ x, c.ep.matchRequestAt s req ≠ .ok x
  | [] => by simp [matchCandidates]
  | c :: cs => by
    rw [matchCandidates_cons]
    have h1 : (∀ v, ((c.matchAt s req).orElse (matchCandidates s req cs)) ≠ .ok v) ↔
        (∀ v, c.matchAt s req ≠ .ok v) ∧ (∀ v, matchCandidates s req cs ≠ .ok v) := by
      cases c.matchAt s req <;> cases matchCandidates s req cs <;> simp [MatchResult.orElse]
    rw [h1, CompiledRoute.matchAt, matchResult_map_isOk_iff, matchCandidates_no_ok_iff]
    simp

private theorem api_matchRequestAt_no_ok_iff {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody),
      (∀ v, api.matchRequestAt s req ≠ .ok v) ↔
        ∀ c ∈ api.compiledRoutes, ∀ x, c.ep.matchRequestAt s req ≠ .ok x
  | .empty, _, _ => by simp [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes]
  | .endpoint ep, s, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.mem_singleton, forall_eq]
    rfl
  | .alt l r, s, req => by
    have h1 : (∀ v : l.toTransitionSpec.Req s ⊕ r.toTransitionSpec.Req s,
          ((l.matchRequestAt s req).map Sum.inl).orElse
            ((r.matchRequestAt s req).map Sum.inr) ≠ .ok v) ↔
        (∀ v : l.toTransitionSpec.Req s ⊕ r.toTransitionSpec.Req s,
          (l.matchRequestAt s req).map Sum.inl ≠ .ok v) ∧
        (∀ v : l.toTransitionSpec.Req s ⊕ r.toTransitionSpec.Req s,
          (r.matchRequestAt s req).map Sum.inr ≠ .ok v) := by
      cases l.matchRequestAt s req <;> cases r.matchRequestAt s req <;>
        simp [MatchResult.orElse, MatchResult.map]
    change (∀ v : l.toTransitionSpec.Req s ⊕ r.toTransitionSpec.Req s,
        ((l.matchRequestAt s req).map Sum.inl).orElse
          ((r.matchRequestAt s req).map Sum.inr) ≠ .ok v) ↔ _
    rw [h1, matchResult_map_isOk_iff, matchResult_map_isOk_iff,
      api_matchRequestAt_no_ok_iff l, api_matchRequestAt_no_ok_iff r]
    simp [ApiSpec.compiledRoutes, CompiledRoute.mapInject, or_imp, forall_and]

private theorem matchCandidates_exists_bad_iff {S_in S_out : Type} {api : ApiSpec S_in S_out}
    {s : S_in} {req : HttpRequest HttpBody} :
    ∀ {cs : List (CompiledRoute api)},
      (∃ d, matchCandidates s req cs = .badRequest d) ↔
        (∀ c ∈ cs, ∀ x, c.ep.matchRequestAt s req ≠ .ok x) ∧
          ∃ c ∈ cs, ∃ d, c.ep.matchRequestAt s req = .badRequest d
  | [] => by simp [matchCandidates]
  | c :: cs => by
    rw [matchCandidates_cons, matchResult_orElse_isBadRequest_iff, CompiledRoute.matchAt,
      matchResult_map_isOk_iff, matchResult_map_isBadRequest_iff, matchCandidates_no_ok_iff,
      matchCandidates_exists_bad_iff]
    constructor
    · rintro ⟨hnc, hncs, hc | ⟨_, hcs⟩⟩
      · exact ⟨fun c' h' ↦ (List.mem_cons.mp h').elim (fun h ↦ h ▸ hnc) (hncs c'),
          ⟨c, List.mem_cons_self, hc⟩⟩
      · exact ⟨fun c' h' ↦ (List.mem_cons.mp h').elim (fun h ↦ h ▸ hnc) (hncs c'),
          let ⟨c', hm, hd⟩ := hcs; ⟨c', List.mem_cons_of_mem _ hm, hd⟩⟩
    · rintro ⟨hall, ⟨c', hm, hd⟩⟩
      refine ⟨hall c List.mem_cons_self, fun y hy ↦ hall y (List.mem_cons_of_mem _ hy), ?_⟩
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact Or.inl hd
      · exact Or.inr ⟨fun y hy ↦ hall y (List.mem_cons_of_mem _ hy), ⟨c', hmem, hd⟩⟩

private theorem api_matchRequestAt_exists_bad_iff {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody),
      (∃ d, api.matchRequestAt s req = .badRequest d) ↔
        (∀ c ∈ api.compiledRoutes, ∀ x, c.ep.matchRequestAt s req ≠ .ok x) ∧
          ∃ c ∈ api.compiledRoutes, ∃ d, c.ep.matchRequestAt s req = .badRequest d
  | .empty, _, _ => by simp [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes]
  | .endpoint ep, s, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.mem_singleton, forall_eq,
      exists_eq_left]
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨(fun x hx ↦ by rw [hd] at hx; cases hx), d, hd⟩
    · exact And.right
  | .alt l r, s, req => by
    change (∃ d, ((l.matchRequestAt s req).map Sum.inl).orElse
        ((r.matchRequestAt s req).map Sum.inr) = .badRequest d) ↔ _
    rw [matchResult_orElse_isBadRequest_iff,
      matchResult_map_isOk_iff, matchResult_map_isOk_iff,
      matchResult_map_isBadRequest_iff, matchResult_map_isBadRequest_iff,
      api_matchRequestAt_no_ok_iff l, api_matchRequestAt_no_ok_iff r,
      api_matchRequestAt_exists_bad_iff l, api_matchRequestAt_exists_bad_iff r]
    simp only [ApiSpec.compiledRoutes, List.mem_append, List.mem_map, CompiledRoute.mapInject]
    constructor
    · rintro ⟨hnl, hnr, ⟨_, ⟨c, hc, hd⟩⟩ | ⟨_, ⟨c, hc, hd⟩⟩⟩
      · refine ⟨fun y hy ↦ ?_, ⟨c.mapInject _, Or.inl ⟨c, hc, rfl⟩, hd⟩⟩
        rcases hy with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
        · exact hnl c' hc'
        · exact hnr c' hc'
      · refine ⟨fun y hy ↦ ?_, ⟨c.mapInject _, Or.inr ⟨c, hc, rfl⟩, hd⟩⟩
        rcases hy with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
        · exact hnl c' hc'
        · exact hnr c' hc'
    · rintro ⟨hall, ⟨_, (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩), hd⟩⟩
      · refine ⟨fun c' hc' ↦ hall _ (Or.inl ⟨c', hc', rfl⟩),
          fun c' hc' ↦ hall _ (Or.inr ⟨c', hc', rfl⟩),
          Or.inl ⟨fun c' hc' ↦ hall _ (Or.inl ⟨c', hc', rfl⟩), ⟨c, hc, hd⟩⟩⟩
      · refine ⟨fun c' hc' ↦ hall _ (Or.inl ⟨c', hc', rfl⟩),
          fun c' hc' ↦ hall _ (Or.inr ⟨c', hc', rfl⟩),
          Or.inr ⟨fun c' hc' ↦ hall _ (Or.inr ⟨c', hc', rfl⟩), ⟨c, hc, hd⟩⟩⟩

private theorem endpoint_matchRequestAt_not_notFound_imp_path {S_in S_out : Type}
    {ep : Endpoint S_in S_out} {s : S_in} {req : HttpRequest HttpBody}
    (hne : ep.matchRequestAt s req ≠ .notFound) :
    PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path = true := by
  cases h : PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path with
  | true => rfl
  | false => exact absurd (endpoint_matchRequestAt_notFound_of_not_matches h) hne

/-- **400 equivalence.** Trie and linear matching agree unconditionally on returning
`.badRequest` (specific error detail order may differ if `api` is not well-formed). -/
theorem matchRequestAt_compile_badRequest_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody) :
    (∃ d, (compile api).matchRequestAt s req = .badRequest d) ↔
      ∃ d, api.matchRequestAt s req = .badRequest d := by
  rw [matchRequestAt, matchCandidates_exists_bad_iff, api_matchRequestAt_exists_bad_iff]
  constructor
  · rintro ⟨hno, ⟨c, hc, d, hd⟩⟩
    refine ⟨fun c' hc' x hx ↦ ?_, ⟨c, ((mem_lookup_compile api req.path c).mp hc).1, d, hd⟩⟩
    have hpat := (endpoint_matchRequestAt_ok_props hx).2.2
    exact hno c' ((mem_lookup_compile api req.path c').mpr ⟨hc', hpat⟩) x hx
  · rintro ⟨hno, ⟨c, hc, d, hd⟩⟩
    have hpat := endpoint_matchRequestAt_not_notFound_imp_path (by rw [hd]; simp)
    exact ⟨fun c' hc' ↦ hno c' ((mem_lookup_compile api req.path c').mp hc').1,
      ⟨c, (mem_lookup_compile api req.path c).mpr ⟨hc, hpat⟩, d, hd⟩⟩

private theorem mem_eraseDupsBy_loop_eq {α : Type} [DecidableEq α] :
    ∀ (xs acc : List α) (m : α),
      m ∈ List.eraseDupsBy.loop (fun a b ↦ decide (a = b)) xs acc ↔ m ∈ xs ∨ m ∈ acc
  | [], acc, m => by simp [List.eraseDupsBy.loop]
  | x :: xs, acc, m => by
    rw [List.eraseDupsBy.loop]
    cases hmem : acc.any (fun a ↦ decide (x = a)) with
    | true =>
      dsimp only [Bool.cond_true]
      rw [mem_eraseDupsBy_loop_eq]
      have hx : x ∈ acc := by
        obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp hmem
        exact (of_decide_eq_true heq) ▸ ha
      constructor
      · rintro (h | h)
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
      · rintro (h | h)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr hx
          · exact Or.inl h'
        · exact Or.inr h
    | false =>
      dsimp only [Bool.cond_false]
      rw [mem_eraseDupsBy_loop_eq]
      simp only [List.mem_cons]
      tauto

private theorem mem_eraseDupsBy_eq_iff {α : Type} [DecidableEq α] (xs : List α) (m : α) :
    m ∈ xs.eraseDupsBy (fun a b ↦ decide (a = b)) ↔ m ∈ xs := by
  simp [List.eraseDupsBy, mem_eraseDupsBy_loop_eq]

private theorem matchResult_orElse_methodNotAllowed_iff {α : Type} {x y : MatchResult α}
    {m : Std.Http.Method} :
    (∃ ms, x.orElse y = .methodNotAllowed ms ∧ m ∈ ms) ↔
      (∀ a, x ≠ .ok a) ∧ (∀ b, y ≠ .ok b) ∧
      (∀ d, x ≠ .badRequest d) ∧ (∀ d, y ≠ .badRequest d) ∧
      ((∃ ms, x = .methodNotAllowed ms ∧ m ∈ ms) ∨
        (∃ ms, y = .methodNotAllowed ms ∧ m ∈ ms)) := by
  cases x <;> cases y <;>
    simp only [MatchResult.orElse, ne_eq, reduceCtorEq, not_false_eq_true, implies_true,
      MatchResult.methodNotAllowed.injEq, exists_eq_left', true_and, false_and, and_false,
      exists_false, or_false, false_or, mem_eraseDupsBy_eq_iff, List.mem_append] <;>
    tauto

private theorem matchResult_map_methodNotAllowed_iff {α β : Type} {f : α → β}
    {r : MatchResult α} {m : Std.Http.Method} :
    (∃ ms, r.map f = .methodNotAllowed ms ∧ m ∈ ms) ↔
      ∃ ms, r = .methodNotAllowed ms ∧ m ∈ ms := by
  cases r <;> simp [MatchResult.map]

private theorem matchResult_map_no_bad_iff {α β : Type} {f : α → β} {r : MatchResult α} :
    (∀ d, r.map f ≠ .badRequest d) ↔ ∀ d, r ≠ .badRequest d := by
  cases r <;> simp [MatchResult.map]

private theorem matchCandidates_no_bad_iff {S_in S_out : Type} {api : ApiSpec S_in S_out}
    {s : S_in} {req : HttpRequest HttpBody} :
    ∀ {cs : List (CompiledRoute api)},
      (∀ d, matchCandidates s req cs ≠ .badRequest d) ↔
        ¬∃ d, matchCandidates s req cs = .badRequest d := by
  intro cs
  simp

private theorem matchCandidates_methodNotAllowed_iff {S_in S_out : Type}
    {api : ApiSpec S_in S_out} {s : S_in} {req : HttpRequest HttpBody}
    {m : Std.Http.Method} :
    ∀ {cs : List (CompiledRoute api)},
      (∃ ms, matchCandidates s req cs = .methodNotAllowed ms ∧ m ∈ ms) ↔
        (∀ c ∈ cs, ∀ x, c.ep.matchRequestAt s req ≠ .ok x) ∧
        (∀ c ∈ cs, ∀ d, c.ep.matchRequestAt s req ≠ .badRequest d) ∧
        ∃ c ∈ cs, ∃ ms, c.ep.matchRequestAt s req = .methodNotAllowed ms ∧ m ∈ ms
  | [] => by simp [matchCandidates]
  | c :: cs => by
    rw [matchCandidates_cons, matchResult_orElse_methodNotAllowed_iff, CompiledRoute.matchAt,
      matchResult_map_isOk_iff, matchResult_map_no_bad_iff, matchResult_map_methodNotAllowed_iff,
      matchCandidates_no_ok_iff, matchCandidates_no_bad_iff, matchCandidates_exists_bad_iff,
      matchCandidates_methodNotAllowed_iff]
    constructor
    · rintro ⟨hnc, hncs, hbc, hbcs, hm | ⟨_, _, hms⟩⟩
      · refine ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hnc) (hncs y),
          fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hbc) (fun hy' d hd ↦
            hbcs ⟨hncs, y, hy', d, hd⟩),
          ⟨c, List.mem_cons_self, hm⟩⟩
      · obtain ⟨y, hy, hmy⟩ := hms
        refine ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hnc) (hncs z),
          fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hbc) (fun hz' d hd ↦
            hbcs ⟨hncs, z, hz', d, hd⟩),
          ⟨y, List.mem_cons_of_mem _ hy, hmy⟩⟩
    · rintro ⟨hno, hnb, ⟨y, hy, hmy⟩⟩
      have hncs : ∀ z ∈ cs, ∀ x, z.ep.matchRequestAt s req ≠ .ok x :=
        fun z hz ↦ hno z (List.mem_cons_of_mem _ hz)
      refine ⟨hno c List.mem_cons_self, hncs, hnb c List.mem_cons_self,
        fun ⟨_, z, hz, d, hd⟩ ↦ hnb z (List.mem_cons_of_mem _ hz) d hd, ?_⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact Or.inl hmy
      · exact Or.inr ⟨hncs, fun z hz ↦ hnb z (List.mem_cons_of_mem _ hz), ⟨y, hmem, hmy⟩⟩

private theorem api_matchRequestAt_methodNotAllowed_iff {S_in S_out : Type}
    {m : Std.Http.Method} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody),
      (∃ ms, api.matchRequestAt s req = .methodNotAllowed ms ∧ m ∈ ms) ↔
        (∀ c ∈ api.compiledRoutes, ∀ x, c.ep.matchRequestAt s req ≠ .ok x) ∧
        (∀ c ∈ api.compiledRoutes, ∀ d, c.ep.matchRequestAt s req ≠ .badRequest d) ∧
        ∃ c ∈ api.compiledRoutes, ∃ ms, c.ep.matchRequestAt s req = .methodNotAllowed ms ∧ m ∈ ms
  | .empty, _, _ => by simp [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes]
  | .endpoint ep, s, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.mem_singleton, forall_eq,
      exists_eq_left]
    constructor
    · rintro ⟨ms, hm, hmem⟩
      exact ⟨(fun x hx ↦ by rw [hm] at hx; cases hx),
        (fun d hd ↦ by rw [hm] at hd; cases hd), ms, hm, hmem⟩
    · exact fun ⟨_, _, h⟩ ↦ h
  | .alt l r, s, req => by
    change (∃ ms, ((l.matchRequestAt s req).map Sum.inl).orElse
        ((r.matchRequestAt s req).map Sum.inr) = .methodNotAllowed ms ∧ m ∈ ms) ↔ _
    have hnbL : (∀ d, l.matchRequestAt s req ≠ .badRequest d) ↔
        ¬∃ d, l.matchRequestAt s req = .badRequest d := by simp
    have hnbR : (∀ d, r.matchRequestAt s req ≠ .badRequest d) ↔
        ¬∃ d, r.matchRequestAt s req = .badRequest d := by simp
    rw [matchResult_orElse_methodNotAllowed_iff,
      matchResult_map_isOk_iff, matchResult_map_isOk_iff,
      matchResult_map_no_bad_iff, matchResult_map_no_bad_iff,
      matchResult_map_methodNotAllowed_iff, matchResult_map_methodNotAllowed_iff,
      api_matchRequestAt_no_ok_iff l, api_matchRequestAt_no_ok_iff r,
      hnbL, hnbR,
      api_matchRequestAt_exists_bad_iff l, api_matchRequestAt_exists_bad_iff r,
      api_matchRequestAt_methodNotAllowed_iff l, api_matchRequestAt_methodNotAllowed_iff r]
    simp only [ApiSpec.compiledRoutes, List.mem_append, List.mem_map, CompiledRoute.mapInject]
    constructor
    · rintro ⟨hnl, hnr, hbl, hbr, ⟨_, _, ⟨c, hc, hmc⟩⟩ | ⟨_, _, ⟨c, hc, hmc⟩⟩⟩
      · refine ⟨fun y hy ↦ ?_, fun y hy d hd ↦ ?_,
          ⟨c.mapInject _, Or.inl ⟨c, hc, rfl⟩, hmc⟩⟩
        · rcases hy with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
          · exact hnl c' hc'
          · exact hnr c' hc'
        · rcases hy with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
          · exact hbl ⟨hnl, c', hc', d, hd⟩
          · exact hbr ⟨hnr, c', hc', d, hd⟩
      · refine ⟨fun y hy ↦ ?_, fun y hy d hd ↦ ?_,
          ⟨c.mapInject _, Or.inr ⟨c, hc, rfl⟩, hmc⟩⟩
        · rcases hy with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
          · exact hnl c' hc'
          · exact hnr c' hc'
        · rcases hy with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
          · exact hbl ⟨hnl, c', hc', d, hd⟩
          · exact hbr ⟨hnr, c', hc', d, hd⟩
    · rintro ⟨hno, hnb, ⟨_, (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩), hmc⟩⟩
      · refine ⟨fun c' hc' ↦ hno _ (Or.inl ⟨c', hc', rfl⟩),
          fun c' hc' ↦ hno _ (Or.inr ⟨c', hc', rfl⟩),
          fun ⟨_, c', hc', d, hd⟩ ↦ hnb _ (Or.inl ⟨c', hc', rfl⟩) d hd,
          fun ⟨_, c', hc', d, hd⟩ ↦ hnb _ (Or.inr ⟨c', hc', rfl⟩) d hd,
          Or.inl ⟨fun c' hc' ↦ hno _ (Or.inl ⟨c', hc', rfl⟩),
            fun c' hc' ↦ hnb _ (Or.inl ⟨c', hc', rfl⟩), ⟨c, hc, hmc⟩⟩⟩
      · refine ⟨fun c' hc' ↦ hno _ (Or.inl ⟨c', hc', rfl⟩),
          fun c' hc' ↦ hno _ (Or.inr ⟨c', hc', rfl⟩),
          fun ⟨_, c', hc', d, hd⟩ ↦ hnb _ (Or.inl ⟨c', hc', rfl⟩) d hd,
          fun ⟨_, c', hc', d, hd⟩ ↦ hnb _ (Or.inr ⟨c', hc', rfl⟩) d hd,
          Or.inr ⟨fun c' hc' ↦ hno _ (Or.inr ⟨c', hc', rfl⟩),
            fun c' hc' ↦ hnb _ (Or.inr ⟨c', hc', rfl⟩), ⟨c, hc, hmc⟩⟩⟩

/-- **405 equivalence.** Trie and linear matching agree unconditionally on `.methodNotAllowed`
and the exact set of allowed HTTP methods (header order may differ from declaration order). -/
theorem matchRequestAt_compile_methodNotAllowed_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody) (m : Std.Http.Method) :
    (∃ ms, (compile api).matchRequestAt s req = .methodNotAllowed ms ∧ m ∈ ms) ↔
      ∃ ms, api.matchRequestAt s req = .methodNotAllowed ms ∧ m ∈ ms := by
  rw [matchRequestAt, matchCandidates_methodNotAllowed_iff,
    api_matchRequestAt_methodNotAllowed_iff]
  constructor
  · rintro ⟨hno, hnb, ⟨c, hc, ms, hm, hmem⟩⟩
    refine ⟨fun c' hc' x hx ↦ ?_, fun c' hc' d hd ↦ ?_,
      ⟨c, ((mem_lookup_compile api req.path c).mp hc).1, ms, hm, hmem⟩⟩
    · exact hno c' ((mem_lookup_compile api req.path c').mpr
        ⟨hc', (endpoint_matchRequestAt_ok_props hx).2.2⟩) x hx
    · exact hnb c' ((mem_lookup_compile api req.path c').mpr
        ⟨hc', endpoint_matchRequestAt_not_notFound_imp_path (by rw [hd]; simp)⟩) d hd
  · rintro ⟨hno, hnb, ⟨c, hc, ms, hm, hmem⟩⟩
    have hpat := endpoint_matchRequestAt_not_notFound_imp_path (by rw [hm]; simp)
    exact ⟨fun c' hc' ↦ hno c' ((mem_lookup_compile api req.path c').mp hc').1,
      fun c' hc' ↦ hnb c' ((mem_lookup_compile api req.path c').mp hc').1,
      ⟨c, (mem_lookup_compile api req.path c).mpr ⟨hc, hpat⟩, ms, hm, hmem⟩⟩

/-- Matching an encoded request at state `s` via the compiled prefix trie always recovers
the exact typed request whenever `api` is lawful and well-formed at `s`. -/
theorem matchRequestAt_compile_encodeRequestAt {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (hl : api.Lawful) (s : S_in) (hwf : api.WellFormedAt s = true)
    (req : api.toTransitionSpec.Req s) :
    (compile api).matchRequestAt s (api.encodeRequestAt s req) = .ok req :=
  (matchRequestAt_compile_ok_iff api s hwf _ req).mpr
    (ApiSpec.matchRequestAt_encodeRequestAt api hl s hwf req)

end RouteTrie

/-! ## Stateless trie-backed HTTP server middleware -/

/-- Server routing middleware backed by a prefix trie compiled once at construction time. -/
@[simps]
def httpServerFast (api : ApiSpec PUnit PUnit) :
    Middleware (HttpWire HttpBody) api.toPFunctor :=
  let trie := RouteTrie.compile api
  { toFun := fun req ↦
      match (trie.matchRequestAt PUnit.unit req).toExcept with
      | .error err => FreeM.pure err.toHttpResponse
      | .ok typedReq =>
        FreeM.liftBind (P := api.toPFunctor) typedReq fun resp ↦
          FreeM.pure (api.encodeResponseAt PUnit.unit typedReq resp) }

/-- Trie-backed server routing middleware for handlers that may short-circuit with `HttpError`. -/
@[simps]
def httpServerFastExcept (api : ApiSpec PUnit PUnit) :
    Middleware (HttpWire HttpBody) (api.toPFunctor.withExcept HttpError) :=
  let trie := RouteTrie.compile api
  { toFun := fun req ↦
      match (trie.matchRequestAt PUnit.unit req).toExcept with
      | .error err => FreeM.pure err.toHttpResponse
      | .ok typedReq =>
        FreeM.liftBind (P := api.toPFunctor.withExcept HttpError) typedReq fun
          | .error httpErr => FreeM.pure httpErr.toHttpResponse
          | .ok resp => FreeM.pure (api.encodeResponseAt PUnit.unit typedReq resp) }

/-- `httpServerFast` invokes the underlying typed API handler at most once per HTTP request. -/
theorem httpServerFast_withinCharge (api : ApiSpec PUnit PUnit) :
    (httpServerFast api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  cases h : ((RouteTrie.compile api).matchRequestAt PUnit.unit req).toExcept with
  | error _ => simp [httpServerFast_apply, h]
  | ok _ =>
    simp only [httpServerFast_apply, h]
    exact ⟨Nat.le_refl _, fun _ ↦ Nat.le_refl _⟩

/-- `httpServerFastExcept` invokes the underlying handler at most once per HTTP request. -/
theorem httpServerFastExcept_withinCharge (api : ApiSpec PUnit PUnit) :
    (httpServerFastExcept api).WithinCharge (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro req
  cases h : ((RouteTrie.compile api).matchRequestAt PUnit.unit req).toExcept with
  | error _ => simp [httpServerFastExcept_apply, h]
  | ok _ =>
    simp only [httpServerFastExcept_apply, h]
    exact ⟨Nat.le_refl _, fun
      | .error _ => Nat.le_refl _
      | .ok _ => Nat.le_refl _⟩

/-- **End-to-end trie-backed HTTP round-trip theorem.** -/
theorem httpClient_apply_httpServerFast {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec PUnit PUnit) (hl : api.Lawful) (hwf : api.WellFormedAt PUnit.unit = true)
    (srv : Handler m api.toPFunctor) (req : api.toPFunctor.A) :
    ((httpClient api).andThen (httpServerFast api)).apply srv req = Except.ok <$> srv req := by
  rw [Middleware.apply_andThen]
  simp only [Middleware.apply, Handler.comp_apply, httpClient_apply, httpServerFast_apply,
    FreeM.liftM_liftBind, bind_assoc,
    RouteTrie.matchRequestAt_compile_encodeRequestAt api hl PUnit.unit hwf req,
    MatchResult.toExcept]
  rw [← bind_pure_comp]
  congr 1
  funext x
  simp [ApiSpec.decodeResponseAt_encodeResponseAt api hl PUnit.unit req x]

/-- End-to-end round-trip for `httpServerFastExcept` when the handler succeeds (`Except.ok`). -/
theorem httpClient_apply_httpServerFastExcept_ok {m : Type → Type v} [Monad m] [LawfulMonad m]
    (api : ApiSpec PUnit PUnit) (hl : api.Lawful) (hwf : api.WellFormedAt PUnit.unit = true)
    (srv : Handler m (api.toPFunctor.withExcept HttpError)) (req : api.toPFunctor.A)
    (val : api.toPFunctor.B req) (hok : srv req = pure (.ok val)) :
    ((httpClient api).andThen (httpServerFastExcept api)).apply srv req = pure (.ok val) := by
  rw [Middleware.apply_andThen]
  simp [Middleware.apply, Handler.comp_apply, httpClient_apply, httpServerFastExcept_apply,
    RouteTrie.matchRequestAt_compile_encodeRequestAt api hl PUnit.unit hwf req,
    MatchResult.toExcept, hok, ApiSpec.decodeResponseAt_encodeResponseAt api hl PUnit.unit req val]

/-- Compile a stateless `ApiGroup.Server` into a trie-backed HTTP wire handler. -/
def ApiGroup.toHttpServerFast {G : Type 1} [ApiGroup.{v} G PUnit PUnit]
    {m : Type → Type v} [Monad m] {g : G} (srv : ApiGroup.Server m g) :
    Handler m (HttpWire HttpBody) :=
  (httpServerFast (HasApiSpec.toApiSpec g)).apply (ApiGroup.toPFunctorHandler srv)

/-- Compile a stateless `ApiGroup.ServerExcept` into a trie-backed HTTP wire handler. -/
def ApiGroup.toHttpServerFastExcept {G : Type 1} [ApiGroup.{v} G PUnit PUnit]
    {m : Type → Type v} [Monad m] {g : G} (srv : ApiGroup.ServerExcept m g) :
    Handler m (HttpWire HttpBody) :=
  (httpServerFastExcept (HasApiSpec.toApiSpec g)).apply
    (Handler.exceptAnswers (ApiGroup.toPFunctorHandler srv))

end PolyFunServer.Api
