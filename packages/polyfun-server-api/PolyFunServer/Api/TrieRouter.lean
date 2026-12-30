module
public import Std.Data.HashMap.RawLemmas
public import PolyFunServer.Api.Soundness.Route
/-!
# Compiled `Type 0` prefix-trie HTTP router (`RouteTrie`)
Compiles any `ApiSpec S_in S_out` into an array of `CompiledRoute`s indexed by a `Type 0`
prefix trie (`FlatTrie`) with O(1) `Std.HashMap.Raw String FlatTrie` literal edges.
-/
@[expose] public section
namespace PolyFunServer.Api
open PolyFunServer.Core
/-- A mounted endpoint paired with its embedding into `api`'s request type. -/
structure CompiledRoute {S_in S_out : Type} (api : ApiSpec S_in S_out) : Type 1 where
  /-- Underlying mounted endpoint (carrying accumulated literal prefix and optic). -/
  mounted : MountedEndpoint S_in S_out
  /-- Embedding matching `mounted` directly into `api.toTransitionSpec.Req s`. -/
  matchAt : ∀ s : S_in, HttpRequest HttpBody → MatchResult (api.toTransitionSpec.Req s)
namespace CompiledRoute
/-- Static path pattern of a compiled route. -/
def pathPattern {S_in S_out : Type} {api : ApiSpec S_in S_out} (r : CompiledRoute api) :
    List PathSeg := RequestSpec.pathPattern r.mounted.parts
/-- Post-compose a route's matcher with a request injection. -/
def mapMatch {S_in S_out : Type} {a b : ApiSpec S_in S_out}
    (f : ∀ s, a.toTransitionSpec.Req s → b.toTransitionSpec.Req s) (r : CompiledRoute a) :
    CompiledRoute b := ⟨r.mounted, fun s req ↦ (r.matchAt s req).map (f s)⟩
/-- Prepend literal prefix segments onto a compiled route. -/
def prependPrefix {S_in S_out : Type} {inner : ApiSpec S_in S_out} (segs : List String)
    (r : CompiledRoute inner) : CompiledRoute (ApiSpec.prefixPath segs inner) :=
  ⟨r.mounted.mountPrefix segs, fun s req ↦
    match stripPathPrefix? segs req.path with
    | none => .notFound | some tail => r.matchAt s { req with path := tail }⟩
/-- Focus a compiled route through `(preview, update)`. -/
def focusRoute {S_in S_out P Q : Type} {inner : ApiSpec S_in S_out} {target : ApiSpec P Q}
    (preview : P → Option S_in) (update : P → S_out → Q)
    (embed : ∀ s s', preview s = some s' →
      inner.toTransitionSpec.Req s' → target.toTransitionSpec.Req s)
    (r : CompiledRoute inner) : CompiledRoute target :=
  ⟨r.mounted.mountFocus preview update, fun s req ↦
    match hp : preview s with
    | none => .notFound | some s' => (r.matchAt s' req).map (embed s s' hp)⟩
end CompiledRoute
namespace ApiSpec
/-- Flatten an `ApiSpec` into its list of compiled routes in declaration order. -/
def compiledRoutes {S_in S_out : Type} : (api : ApiSpec S_in S_out) → List (CompiledRoute api)
  | .empty => []
  | .ep e => [⟨⟨S_in, S_out, StateOptic.id, [], e⟩, fun _ req ↦ e.matchRequestAt req⟩]
  | .alt l r => l.compiledRoutes.map (CompiledRoute.mapMatch fun _ ↦ Sum.inl) ++
      r.compiledRoutes.map (CompiledRoute.mapMatch fun _ ↦ Sum.inr)
  | .prefixPath segs inner => inner.compiledRoutes.map (CompiledRoute.prependPrefix segs)
  | .focusOptic p u _ inner | .focus p u inner =>
    inner.compiledRoutes.map (CompiledRoute.focusRoute p u fun _ _ hp r ↦ ⟨⟨_, hp⟩, r⟩)
@[simp] theorem map_mounted_compiledRoutes {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out), api.compiledRoutes.map (·.mounted) = api.endpoints
  | .empty | .ep _ => rfl
  | .alt l r => by
    simp only [compiledRoutes, endpoints, List.map_append, List.map_map]
    rw [← map_mounted_compiledRoutes l, ← map_mounted_compiledRoutes r]; rfl
  | .prefixPath _ inner => by
    simp only [compiledRoutes, endpoints, List.map_map]
    rw [← map_mounted_compiledRoutes inner]; simp [Function.comp_def, CompiledRoute.prependPrefix]
  | .focusOptic _ _ _ inner | .focus _ _ inner => by
    simp only [compiledRoutes, endpoints, List.map_map]
    rw [← map_mounted_compiledRoutes inner]; simp [Function.comp_def, CompiledRoute.focusRoute]
end ApiSpec
/-- `Type 0` prefix trie with O(1) `Std.HashMap.Raw String FlatTrie` literal edges. -/
inductive FlatTrie : Type where
  /-- Trie node holding exact-end indices, trailing `.captureAll` indices, optional `.capture`
  child, and O(1) hash-indexed literal children. -/
  | node (exact catchAll : List Nat) (capture : Option FlatTrie)
      (literals : Std.HashMap.Raw String FlatTrie)
namespace FlatTrie
/-- Empty `FlatTrie`. -/
def empty : FlatTrie := .node [] [] none (.emptyWithCapacity 0)
/-- Look up candidate route indices in trie specificity order (literal, capture, catch-all). -/
def lookup : FlatTrie → List String → List Nat
  | .node ex ca _ _, [] => ex ++ ca
  | .node _ ca cap lits, seg :: rest =>
    (match lits[seg]? with | some c => lookup c rest | none => []) ++
    (match cap with | some c => lookup c rest | none => []) ++ ca
/-- Look up candidate route indices in ascending declaration order. -/
def lookupSorted (ft : FlatTrie) (segs : List String) : List Nat :=
  (ft.lookup segs).mergeSort (· ≤ ·)

/-- Insert route index `idx` at static path pattern `pat`. -/
def insert (idx : Nat) : List PathSeg → FlatTrie → FlatTrie
  | [], .node ex ca cap lits => .node (idx :: ex) ca cap lits
  | [.captureAll _], .node ex ca cap lits => .node ex (idx :: ca) cap lits
  | .lit s :: r, .node ex ca cap lits =>
    .node ex ca cap (lits.insert s (insert idx r (lits[s]?.getD empty)))
  | .capture _ :: r, .node ex ca cap lits =>
    .node ex ca (some (insert idx r (cap.getD empty))) lits
  | .captureAll _ :: _ :: _, t => t

/-- Build a `FlatTrie` from `pats`, numbering entries starting at `i`. -/
def buildFrom : Nat → List (List PathSeg) → FlatTrie
  | _, [] => empty
  | i, p :: ps => (buildFrom (i + 1) ps).insert i p

/-- Build a `FlatTrie` directly from a list of route static path patterns. -/
def ofPatterns (pats : List (List PathSeg)) : FlatTrie := buildFrom 0 pats

/-- Recursive hash-map well-formedness invariant on `FlatTrie`. -/
inductive WF : FlatTrie → Prop where
  /-- Every node's literal table is well-formed and all child sub-tries are well-formed. -/
  | mk {ex ca cap lits} :
      lits.WF →
      (∀ c, cap = some c → WF c) →
      (∀ (s : String) c, lits[s]? = some c → WF c) →
      WF (.node ex ca cap lits)

theorem lookup_empty : ∀ segs, empty.lookup segs = []
  | [] => rfl
  | _ :: _ => by simp [empty, lookup, Std.HashMap.Raw.getElem?_emptyWithCapacity]

theorem wf_empty : empty.WF :=
  .mk Std.HashMap.Raw.WF.emptyWithCapacity (by simp)
    (fun _ _ h ↦ by rw [Std.HashMap.Raw.getElem?_emptyWithCapacity] at h; cases h)

theorem wf_insert (idx : Nat) : ∀ (pat : List PathSeg) {t : FlatTrie}, t.WF →
    (t.insert idx pat).WF
  | [], _, .mk hl hc hls => .mk hl hc hls
  | [.captureAll _], _, .mk hl hc hls => .mk hl hc hls
  | .captureAll _ :: _ :: _, _, hw => hw
  | .lit s :: r, .node ex ca cap lits, .mk hl hc hls => by
    have hcur : (lits[s]?.getD empty).WF := by
      cases hs : lits[s]? with
      | none => exact wf_empty
      | some c => exact hls s c hs
    refine .mk (hl.insert) hc fun q c hq ↦ ?_
    rw [Std.HashMap.Raw.getElem?_insert hl] at hq
    by_cases hsq : (s == q) = true
    · simp only [hsq, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact wf_insert idx r hcur
    · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at hq; exact hls q c hq
  | .capture _ :: r, .node ex ca cap lits, .mk hl hc hls => by
    have hcur : (cap.getD empty).WF := by
      cases h : cap with | none => exact wf_empty | some c => exact hc c h
    exact .mk hl (fun c h ↦ by cases h; exact wf_insert idx r hcur) hls

private theorem optLookup_eq_getD (c? : Option FlatTrie) (rest : List String) :
    (match c? with | some c => lookup c rest | none => []) = (c?.getD empty).lookup rest := by
  cases c? <;> simp [lookup_empty]

theorem lookup_insert_perm (idx : Nat) :
    ∀ (pat : List PathSeg) {t : FlatTrie}, t.WF → ∀ segs,
      ((t.insert idx pat).lookup segs).Perm
        ((if PathPattern.matchesPath pat segs then [idx] else []) ++ t.lookup segs)
  | [], .node _ _ _ _, _, segs => by
    cases segs <;> simp [insert, lookup, PathPattern.matchesPath]
  | [.captureAll _], .node _ _ _ _, _, segs => by
    cases segs with
    | nil =>
      simp only [insert, lookup, PathPattern.matchesPath, ↓reduceIte, List.singleton_append]
      exact List.perm_middle
    | cons _ _ =>
      simp only [insert, lookup, PathPattern.matchesPath, ↓reduceIte, List.singleton_append]
      exact List.perm_middle
  | .captureAll _ :: _ :: _, _, _, segs => by
    cases segs <;> simp [insert, PathPattern.matchesPath]
  | .lit s :: r, .node _ _ _ _, _, [] | .capture _ :: r, .node _ _ _ _, _, [] => by
    simp [insert, lookup, PathPattern.matchesPath]
  | .lit s :: r, .node ex ca cap lits, .mk hl _ hls, seg :: rest => by
    dsimp only [insert, lookup, PathPattern.matchesPath]
    rw [Std.HashMap.Raw.getElem?_insert hl]
    by_cases hs : (s == seg) = true
    · have heq : s = seg := eq_of_beq hs; subst heq
      have hcur : (lits[s]?.getD empty).WF := by
        cases h : lits[s]? with | none => exact wf_empty | some c => exact hls s c h
      rw [ite_eq_left hs, optLookup_eq_getD lits[s]? rest]
      have ih := lookup_insert_perm idx r hcur rest
      simpa [List.append_assoc] using
        (ih.append (List.Perm.refl _)).append (List.Perm.refl ca)
    · simp [hs]
  | .capture _ :: r, .node ex ca cap lits, .mk _ hc _, seg :: rest => by
    dsimp only [insert, lookup, PathPattern.matchesPath]
    have hcur : (cap.getD empty).WF := by
      cases h : cap with | none => exact wf_empty | some c => exact hc c h
    rw [optLookup_eq_getD cap rest]
    have ih := lookup_insert_perm idx r hcur rest
    have h1 := (List.Perm.append_left
      (match lits[seg]? with | some c => lookup c rest | none => []) ih).append (List.Perm.refl ca)
    by_cases hm : PathPattern.matchesPath r rest = true
    · simp only [hm, ↓reduceIte, List.cons_append] at h1 ⊢
      exact h1.trans (by simp [List.append_assoc])
    · simpa [hm] using h1

theorem wf_buildFrom : ∀ (ps : List (List PathSeg)) (i : Nat), (buildFrom i ps).WF
  | [], _ => wf_empty
  | p :: ps, i => wf_insert i p (wf_buildFrom ps (i + 1))

theorem lookup_buildFrom_perm :
    ∀ (ps : List (List PathSeg)) (i : Nat) (segs : List String),
      ((buildFrom i ps).lookup segs).Perm
        (((List.range ps.length).filter fun k ↦
          (ps[k]?.map (PathPattern.matchesPath · segs)).getD false).map (i + ·))
  | [], _, segs => by simp [buildFrom, lookup_empty]
  | p :: ps, i, segs => by
    have hmap : (((List.range (ps.length + 1)).filter fun k ↦
        ((p :: ps)[k]?.map (PathPattern.matchesPath · segs)).getD false).map (i + ·)) =
        (if PathPattern.matchesPath p segs then [i] else []) ++
        (((List.range ps.length).filter fun k ↦
          (ps[k]?.map (PathPattern.matchesPath · segs)).getD false).map (i + 1 + ·)) := by
      rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
      cases hm : PathPattern.matchesPath p segs <;>
        simp [hm, List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
    rw [buildFrom, List.length_cons, hmap]
    exact (lookup_insert_perm i p (wf_buildFrom ps (i + 1)) segs).trans
      (List.Perm.append_left _ (lookup_buildFrom_perm ps (i + 1) segs))

/-- `FlatTrie.ofPatterns` returns a permutation of matching declaration-ordered indices. -/
theorem lookup_ofPatterns_perm (pats : List (List PathSeg)) (segs : List String) :
    ((ofPatterns pats).lookup segs).Perm
      ((List.range pats.length).filter fun j ↦
        (pats[j]?.map (PathPattern.matchesPath · segs)).getD false) := by
  simpa [ofPatterns] using lookup_buildFrom_perm pats 0 segs

/-- Membership characterization for `FlatTrie.ofPatterns`. -/
theorem mem_lookup_ofPatterns (pats : List (List PathSeg)) (segs : List String) (x : Nat) :
    x ∈ (ofPatterns pats).lookup segs ↔
      ∃ (hx : x < pats.length), PathPattern.matchesPath pats[x] segs = true := by
  rw [(lookup_ofPatterns_perm pats segs).mem_iff]; simp only [List.mem_filter, List.mem_range]
  exact ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, by simpa [List.getElem?_eq_getElem hx] using hm⟩,
    fun ⟨hx, hm⟩ ↦ ⟨hx, by simp [List.getElem?_eq_getElem hx, hm]⟩⟩

end FlatTrie

/-- Compiled prefix-trie router pairing an `Array` of compiled routes with a `FlatTrie` index. -/
structure RouteTrie {S_in S_out : Type} (api : ApiSpec S_in S_out) : Type 1 where
  /-- Flat array of compiled routes in declaration order. -/
  routes : Array (CompiledRoute api)
  /-- Frozen `Type 0` prefix trie storing indices into `routes`. -/
  trie : FlatTrie

namespace RouteTrie

/-- Compile an `ApiSpec` into a `RouteTrie`. -/
def compile {S_in S_out : Type} (api : ApiSpec S_in S_out) : RouteTrie api :=
  let rs := api.compiledRoutes
  { routes := rs.toArray, trie := FlatTrie.ofPatterns (rs.map CompiledRoute.pathPattern) }

/-- Match and decode `req` at state `s` using a compiled `RouteTrie`. -/
def matchRequestAt {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (rt : RouteTrie api) (s : S_in) (req : HttpRequest HttpBody) :
    MatchResult (api.toTransitionSpec.Req s) :=
  MatchResult.foldOrElse
    (((rt.trie.lookupSorted req.path).filterMap (rt.routes[·]?)).map (·.matchAt s req))

private theorem foldOrElse_filter {α : Type _} {β : Type} (xs : List α)
    (p : α → Bool) (f : α → MatchResult β) (hnm : ∀ x ∈ xs, p x = false → f x = .notFound) :
    MatchResult.foldOrElse ((xs.filter p).map f) = MatchResult.foldOrElse (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih fun y hy h ↦ hnm y (List.mem_cons_of_mem _ hy) h
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        MatchResult.foldOrElse, hnm x List.mem_cons_self hp, ih']
      cases MatchResult.foldOrElse (xs.map f) <;> rfl
    · simp [hp, MatchResult.foldOrElse, ih']

private theorem foldOrElse_notFound {α : Type _} {β : Type} (xs : List α)
    (f : α → MatchResult β) (hf : ∀ x ∈ xs, f x = .notFound) :
    MatchResult.foldOrElse (xs.map f) = .notFound := by
  simpa [MatchResult.foldOrElse] using
    (foldOrElse_filter xs (fun _ ↦ false) f fun x hx _ ↦ hf x hx).symm

private theorem focus_foldOrElse_eq {S_in S_out P Q : Type}
    {inner : ApiSpec S_in S_out} {target : ApiSpec P Q} {p : P → Option S_in} {u : P → S_out → Q}
    {embed : ∀ s s', p s = some s' → inner.toTransitionSpec.Req s' → target.toTransitionSpec.Req s}
    (ih : ∀ s' req, inner.matchRequestAt s' req =
      MatchResult.foldOrElse (inner.compiledRoutes.map (·.matchAt s' req)))
    (s : P) (req : HttpRequest HttpBody) :
    (match hp : p s with
      | none => .notFound | some s' => (inner.matchRequestAt s' req).map (embed s s' hp)) =
      MatchResult.foldOrElse (inner.compiledRoutes.map fun x ↦
        (CompiledRoute.focusRoute p u embed x).matchAt s req) := by
  split
  · next hp =>
    exact (foldOrElse_notFound _ _ fun _ _ ↦ by
      simp only [CompiledRoute.focusRoute]; split
      · rfl
      · next _ h0 => rw [hp] at h0; cases h0).symm
  · next s' hp =>
    rw [ih s' req, ← MatchResult.foldOrElse_map, List.map_map]; congr 1
    exact List.map_congr_left fun _ _ ↦ by
      simp only [Function.comp_def, CompiledRoute.focusRoute]; split
      · next h0 => rw [hp] at h0; cases h0
      · next _ h0 => cases Option.some.inj (h0.symm.trans hp); rfl

/-- Monoid homomorphism relating `ApiSpec.matchRequestAt` directly to `api.compiledRoutes`. -/
theorem api_matchRequestAt_eq_foldOrElse {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody),
      api.matchRequestAt s req = MatchResult.foldOrElse (api.compiledRoutes.map (·.matchAt s req))
  | .empty, _, _ => rfl
  | .ep e, _, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.map_cons, List.map_nil,
      MatchResult.foldOrElse]; cases e.matchRequestAt req <;> rfl
  | .alt l r, s, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.map_append,
      MatchResult.foldOrElse_append, List.map_map, Function.comp_def, CompiledRoute.mapMatch]
    rw [api_matchRequestAt_eq_foldOrElse l, api_matchRequestAt_eq_foldOrElse r,
      ← MatchResult.foldOrElse_map Sum.inl, ← MatchResult.foldOrElse_map Sum.inr]
    simp only [List.map_map, Function.comp_def]; congr 1
  | .prefixPath segs inner, s, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.map_map, Function.comp_def]
    cases hs : stripPathPrefix? segs req.path with
    | none =>
      exact (foldOrElse_notFound _ _ fun _ _ ↦ by simp [CompiledRoute.prependPrefix, hs]).symm
    | some tail =>
      simpa only [ApiSpec.toTransitionSpec, CompiledRoute.prependPrefix, hs] using
        api_matchRequestAt_eq_foldOrElse inner s { req with path := tail }
  | .focusOptic p u gp inner, s, req => by
    dsimp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes]; rw [List.map_map]
    exact focus_foldOrElse_eq (target := .focusOptic p u gp inner) (u := u)
      (embed := fun _ x h r ↦ ⟨⟨x, h⟩, r⟩) (api_matchRequestAt_eq_foldOrElse inner) s req
  | .focus p u inner, s, req => by
    dsimp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes]; rw [List.map_map]
    exact focus_foldOrElse_eq (target := .focus p u inner) (u := u)
      (embed := fun _ x h r ↦ ⟨⟨x, h⟩, r⟩) (api_matchRequestAt_eq_foldOrElse inner) s req

private theorem compiledRoute_notFound {S_in S_out : Type} :
    ∀ {api : ApiSpec S_in S_out} {c : CompiledRoute api}, c ∈ api.compiledRoutes →
      ∀ s req, PathPattern.matchesPath c.pathPattern req.path = false → c.matchAt s req = .notFound
  | .empty, _, hc, _, _, _ => by cases hc
  | .ep e, _, hc, _, req, hnm => by
    simp only [ApiSpec.compiledRoutes, List.mem_singleton] at hc; subst hc
    dsimp only [CompiledRoute.matchAt]; unfold Endpoint.matchRequestAt
    have hf : PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path = false := hnm
    simp [hf]; rfl
  | .alt _ _, _, hc, s, req, hnm => by
    rcases (by simpa [ApiSpec.compiledRoutes] using hc) with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
      simp [CompiledRoute.mapMatch, compiledRoute_notFound hc' s req hnm, MatchResult.map]
  | .prefixPath segs _, _, hc, s, req, hnm => by
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (by simpa [ApiSpec.compiledRoutes] using hc)
    simp only [CompiledRoute.prependPrefix]; cases hs : stripPathPrefix? segs req.path with
    | none => rfl
    | some tail =>
      exact compiledRoute_notFound hc' s { req with path := tail } (by
        simpa [CompiledRoute.pathPattern, CompiledRoute.prependPrefix, MountedEndpoint.mountPrefix,
          MountedEndpoint.parts, List.append_assoc, pathPattern_map_lit_append,
          matchesPath_append_lit, hs] using hnm)
  | .focusOptic _ _ _ _, _, hc, _, _, hnm | .focus _ _ _, _, hc, _, _, hnm => by
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (by simpa [ApiSpec.compiledRoutes] using hc)
    simp only [CompiledRoute.focusRoute]; split
    · rfl
    · next s' _ => simp [compiledRoute_notFound hc' s' _ hnm, MatchResult.map]

private theorem filter_range_filterMap_eq {α : Type _} (xs : List α) (p : α → Bool) :
    ((List.range xs.length).filter fun i ↦ (xs[i]?.map p).getD false).filterMap
      (xs.toArray[·]?) = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some, List.filter_map]
    cases p x <;> simpa [List.filterMap_map, Function.comp_def, List.getElem?_toArray] using ih

/-- Sorted trie lookup returns the exact declaration-ordered subsequence of matching routes. -/
theorem candidates_eq_filter {S_in S_out : Type} (api : ApiSpec S_in S_out) (path : List String) :
    ((compile api).trie.lookupSorted path).filterMap ((compile api).routes[·]?) =
      api.compiledRoutes.filter fun r ↦ PathPattern.matchesPath r.pathPattern path := by
  dsimp only [compile, FlatTrie.lookupSorted]; let rs := api.compiledRoutes
  let idxs := (List.range rs.length).filter fun i ↦
    (rs[i]?.map fun r ↦ PathPattern.matchesPath r.pathPattern path).getD false
  have hperm' : ((FlatTrie.ofPatterns (rs.map CompiledRoute.pathPattern)).lookup path).Perm idxs :=
    by simpa [idxs, List.getElem?_map, Option.map_map, Function.comp_def] using
      FlatTrie.lookup_ofPatterns_perm (rs.map CompiledRoute.pathPattern) path
  have hpw := List.pairwise_mergeSort (le := fun x y : Nat ↦ decide (x ≤ y))
    (by intro _ _ _ h1 h2; simp at h1 h2 ⊢; omega) (by intro _ _; simp; omega)
    ((FlatTrie.ofPatterns (rs.map CompiledRoute.pathPattern)).lookup path)
  have hsort : ((FlatTrie.ofPatterns (rs.map CompiledRoute.pathPattern)).lookup path).mergeSort
      (· ≤ ·) = idxs := ((List.mergeSort_perm _ _).trans hperm').eq_of_pairwise
    (fun _ _ _ _ ↦ Nat.le_antisymm) (by simpa using hpw)
    ((List.pairwise_lt_range.filter _).imp Nat.le_of_lt)
  exact (congrArg (List.filterMap (rs.toArray[·]?)) hsort).trans
    (filter_range_filterMap_eq rs fun r ↦ PathPattern.matchesPath r.pathPattern path)

/-- `RouteTrie.matchRequestAt` equals `ApiSpec.matchRequestAt` unconditionally. -/
theorem matchRequestAt_compile_eq {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody) :
    (compile api).matchRequestAt s req = api.matchRequestAt s req := by
  rw [matchRequestAt, api_matchRequestAt_eq_foldOrElse, candidates_eq_filter]
  exact foldOrElse_filter _ _ _ fun c hc hnm ↦ compiledRoute_notFound hc s req hnm

/-- Round-trip matching theorem for a compiled `RouteTrie`. -/
theorem matchRequestAt_compile_encodeRequestAt {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (hl : api.Lawful) (s : S_in) (hwf : api.WellFormedAt s = true)
    (req : api.toTransitionSpec.Req s) :
    (compile api).matchRequestAt s (api.encodeRequestAt s req) = .ok req := by
  rw [matchRequestAt_compile_eq]; exact ApiSpec.matchRequestAt_encodeRequestAt api hl s hwf req

/-- Inspect whether `req` matches any route in a compiled `RouteTrie`, ignoring state optics. -/
def routeHintIgnoringGuards {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (rt : RouteTrie api) (req : HttpRequest HttpBody) : ApiSpec.RouteHint :=
  let cands := (rt.trie.lookupSorted req.path).filterMap (rt.routes[·]?)
  if cands.isEmpty then .notFound
  else if cands.any fun c ↦ decide (c.mounted.method = req.method) then .matched
  else .methodNotAllowed ((cands.map (·.mounted.method)).eraseDupsBy fun a b ↦ decide (a = b))

/-- `RouteTrie.routeHintIgnoringGuards` equals `ApiSpec.routeHintIgnoringGuards` identically. -/
theorem routeHintIgnoringGuards_compile_eq {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (req : HttpRequest HttpBody) :
    (compile api).routeHintIgnoringGuards req = api.routeHintIgnoringGuards req := by
  dsimp only [routeHintIgnoringGuards, ApiSpec.routeHintIgnoringGuards]
  have hm : (((compile api).trie.lookupSorted req.path).filterMap ((compile api).routes[·]?)).map
      (·.mounted) = api.endpoints.filter
        (fun m ↦ PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path) := by
    rw [candidates_eq_filter, ← ApiSpec.map_mounted_compiledRoutes api, List.filter_map]; rfl
  simp only [← hm, List.isEmpty_map, List.any_map, List.map_map, Function.comp_def]

/-- Any `.ok` match from a compiled `RouteTrie` witnesses an active matching endpoint. -/
theorem matchRequestAt_compile_ok_witness {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody)
    (v : api.toTransitionSpec.Req s) (hmatch : (compile api).matchRequestAt s req = .ok v) :
    ∃ ep ∈ api.endpoints, ep.isActive s = true ∧ ep.method = req.method ∧
      PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path = true := by
  rw [matchRequestAt_compile_eq] at hmatch
  obtain ⟨ep, hact, hmeth, hpat⟩ := ApiSpec.matchRequestAt_witness_active api s req v hmatch
  obtain ⟨hep, hia⟩ := List.mem_filter.mp hact
  exact ⟨ep, hep, hia, hmeth.symm, hpat⟩

end RouteTrie

end PolyFunServer.Api
