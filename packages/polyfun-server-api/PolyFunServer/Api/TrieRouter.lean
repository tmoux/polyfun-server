module

public import Std.Data.HashMap.Lemmas
public import PolyFunServer.Api.Soundness.Route

/-!
# Compiled `Type 0` prefix-trie HTTP router (`RouteTrie`)

Compiles any `ApiSpec S_in S_out` into an array of state-independent `CompiledRoute`s indexed by
a flat `Type 0` prefix trie (`FlatTrie`: `Array TrieNode` with O(1) `Std.HashMap String Nat`
literal edges). A permutation proof over `PathTrie.insert` implies trie lookup returns the exact
declaration-ordered subsequence of matching routes after sorting (`lookupSorted`), yielding
unconditional equality with `ApiSpec.matchRequestAt` and `ApiSpec.routeHintIgnoringGuards`.
-/

@[expose] public section

namespace PolyFunServer.Api

open PolyFunServer.Core

/-! ## Compiled route entries -/

/-- A mounted endpoint paired with its embedding into `api`'s request type. -/
structure CompiledRoute {S_in S_out : Type} (api : ApiSpec S_in S_out) : Type 1 where
  /-- Underlying mounted endpoint (carrying accumulated literal prefix and optic). -/
  mounted : MountedEndpoint S_in S_out
  /-- Embedding matching `mounted` directly into `api.toTransitionSpec.Req s`. -/
  matchAt : ∀ s : S_in, HttpRequest HttpBody → MatchResult (api.toTransitionSpec.Req s)

namespace CompiledRoute

/-- Static path pattern of a compiled route. -/
def pathPattern {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (r : CompiledRoute api) : List PathSeg :=
  RequestSpec.pathPattern r.mounted.parts

/-- Post-compose a route's matcher with a request injection. -/
def mapMatch {S_in S_out : Type} {a b : ApiSpec S_in S_out}
    (f : ∀ s, a.toTransitionSpec.Req s → b.toTransitionSpec.Req s)
    (r : CompiledRoute a) : CompiledRoute b :=
  ⟨r.mounted, fun s req ↦ (r.matchAt s req).map (f s)⟩

/-- Prepend literal prefix segments onto a compiled route. -/
def prependPrefix {S_in S_out : Type} {inner : ApiSpec S_in S_out}
    (segs : List String) (r : CompiledRoute inner) :
    CompiledRoute (ApiSpec.prefixPath segs inner) :=
  ⟨r.mounted.mountPrefix segs, fun s req ↦
    match stripPathPrefix? segs req.path with
    | none => .notFound
    | some tail => r.matchAt s { req with path := tail }⟩

/-- Focus a compiled route through `(preview, update)`. -/
def focusRoute {S_in S_out P Q : Type} {inner : ApiSpec S_in S_out}
    {target : ApiSpec P Q} (preview : P → Option S_in) (update : P → S_out → Q)
    (embed : ∀ s s', preview s = some s' →
      inner.toTransitionSpec.Req s' → target.toTransitionSpec.Req s)
    (r : CompiledRoute inner) : CompiledRoute target :=
  ⟨r.mounted.mountFocus preview update, fun s req ↦
    match hp : preview s with
    | none => .notFound
    | some s' => (r.matchAt s' req).map (embed s s' hp)⟩

end CompiledRoute

namespace ApiSpec

/-- Flatten an `ApiSpec` into its list of compiled routes in declaration order. -/
def compiledRoutes {S_in S_out : Type} :
    (api : ApiSpec S_in S_out) → List (CompiledRoute api)
  | .empty => []
  | .ep e => [⟨⟨S_in, S_out, StateOptic.id, [], e⟩, fun _ req ↦ e.matchRequestAt req⟩]
  | .alt l r =>
    l.compiledRoutes.map (CompiledRoute.mapMatch fun _ ↦ Sum.inl) ++
    r.compiledRoutes.map (CompiledRoute.mapMatch fun _ ↦ Sum.inr)
  | .prefixPath segs inner => inner.compiledRoutes.map (CompiledRoute.prependPrefix segs)
  | .focusOptic p u _ inner =>
    inner.compiledRoutes.map (CompiledRoute.focusRoute p u fun _ _ hp r ↦ ⟨⟨_, hp⟩, r⟩)
  | .focus p u inner =>
    inner.compiledRoutes.map (CompiledRoute.focusRoute p u fun _ _ hp r ↦ ⟨⟨_, hp⟩, r⟩)

/-- Flattening `api.compiledRoutes` recovers `api.endpoints` in declaration order. -/
@[simp] theorem map_mounted_compiledRoutes {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out), api.compiledRoutes.map (·.mounted) = api.endpoints
  | .empty | .ep _ => rfl
  | .alt l r => by
    simp only [compiledRoutes, endpoints, List.map_append, List.map_map]
    rw [← map_mounted_compiledRoutes l, ← map_mounted_compiledRoutes r]; rfl
  | .prefixPath _ inner => by
    simp only [compiledRoutes, endpoints, List.map_map]
    rw [← map_mounted_compiledRoutes inner]
    simp [Function.comp_def, CompiledRoute.prependPrefix]
  | .focusOptic _ _ _ inner | .focus _ _ inner => by
    simp only [compiledRoutes, endpoints, List.map_map]
    rw [← map_mounted_compiledRoutes inner]
    simp [Function.comp_def, CompiledRoute.focusRoute]

end ApiSpec

/-! ## `Type 0` staging trie (`PathTrie`) -/

/-- Pure `Type 0` staging trie over `Nat` route indices. -/
inductive PathTrie : Type where
  /-- Node holding exact-end indices, catch-all indices, capture child, and literal edges. -/
  | node (exact : List Nat) (catchAll : List Nat) (capture : Option PathTrie)
      (literals : List (String × PathTrie)) : PathTrie

namespace PathTrie

/-- Empty staging trie. -/
def empty : PathTrie := .node [] [] none []

/-- Update or insert the child trie for literal segment `seg`. -/
def updateLiteral (seg : String) (f : PathTrie → PathTrie) :
    List (String × PathTrie) → List (String × PathTrie)
  | [] => [(seg, f empty)]
  | (k, child) :: rest =>
    if k == seg then (k, f child) :: rest else (k, child) :: updateLiteral seg f rest

/-- Insert route index `idx` under static path pattern `pat`. -/
def insert (idx : Nat) : List PathSeg → PathTrie → PathTrie
  | [], .node ex ca cap lits => .node (idx :: ex) ca cap lits
  | [.captureAll _], .node ex ca cap lits => .node ex (idx :: ca) cap lits
  | .captureAll _ :: _ :: _, t => t
  | .capture _ :: rest, .node ex ca cap lits =>
    .node ex ca (some (insert idx rest (cap.getD empty))) lits
  | .lit seg :: rest, .node ex ca cap lits =>
    .node ex ca cap (updateLiteral seg (insert idx rest) lits)

/-- Collect candidate route indices matching `segs`. -/
def lookup : PathTrie → List String → List Nat
  | .node ex ca _ _, [] => ex ++ ca
  | .node _ ca cap lits, seg :: rest =>
    let fromLit := match lits.find? (·.1 == seg) with | some (_, c) => c.lookup rest | none => []
    let fromCap := match cap with | some c => c.lookup rest | none => []
    fromLit ++ fromCap ++ ca

/-- Looking up any path in the empty `PathTrie` returns `[]`. -/
@[simp] theorem lookup_empty (segs : List String) : empty.lookup segs = [] := by
  cases segs <;> rfl

/-- Build a staging trie from indexed path patterns. -/
def ofList (pats : List (List PathSeg)) : PathTrie := go 0 pats
where
  /-- Insert `pats` starting at route index `i`. -/
  go (i : Nat) : List (List PathSeg) → PathTrie
    | [] => empty
    | pat :: rest => insert i pat (go (i + 1) rest)

private theorem find_updateLiteral (seg target : String) (f : PathTrie → PathTrie) :
    ∀ (lits : List (String × PathTrie)),
      (updateLiteral seg f lits).find? (·.1 == target) =
        if seg = target then
          some (seg, f (((lits.find? (·.1 == seg)).map Prod.snd).getD empty))
        else lits.find? (·.1 == target)
  | [] => by by_cases h : seg = target <;> simp [updateLiteral, h, beq_false_of_ne]
  | (k, _) :: rest => by
    unfold updateLiteral
    by_cases hk : (k == seg) = true
    · have hkeq : k = seg := eq_of_beq hk
      by_cases hst : seg = target <;> simp [hkeq, hst, beq_false_of_ne]
    · by_cases hkt : (k == target) = true
      · simp [hk, hkt, show seg ≠ target from fun h ↦ hk (h ▸ hkt)]
      · simp [hk, hkt, find_updateLiteral seg target f rest]

private theorem lookup_insert_spec (idx : Nat) :
    ∀ (pat : List PathSeg) (t : PathTrie) (segs : List String),
      (PathPattern.matchesPath pat segs = true →
        ((insert idx pat t).lookup segs).Perm (idx :: t.lookup segs)) ∧
      (PathPattern.matchesPath pat segs = false →
        (insert idx pat t).lookup segs = t.lookup segs)
  | [], .node _ _ _ _, [] | [], .node _ _ _ _, _ :: _ => by
    simp [insert, lookup, PathPattern.matchesPath]
  | [.captureAll _], .node _ _ _ _, [] => by
    simp [insert, lookup, PathPattern.matchesPath, List.perm_middle]
  | [.captureAll _], .node _ _ _ _, _ :: _ => by
    simp only [insert, lookup, PathPattern.matchesPath, forall_true_left,
      Bool.true_eq_false, IsEmpty.forall_iff, and_true, List.append_assoc]
    exact (List.Perm.append_left _ List.perm_middle).trans List.perm_middle
  | .captureAll _ :: _ :: _, _, _ | .capture _ :: _, .node _ _ _ _, []
  | .lit _ :: _, .node _ _ _ _, [] => by simp [insert, lookup, PathPattern.matchesPath]
  | .capture _ :: prest, .node _ _ cap _, _ :: rest => by
    cases cap with
    | none =>
      have ih := lookup_insert_spec idx prest empty rest
      simp only [insert, lookup, PathPattern.matchesPath, Option.getD_none, lookup_empty] at ih ⊢
      exact ⟨fun hm ↦ (List.Perm.append_right _ (List.Perm.append_left _ (ih.1 hm))).trans
          (by rw [List.append_assoc, List.append_nil]; exact List.perm_middle),
        fun hm ↦ by simp [ih.2 hm]⟩
    | some c =>
      have ih := lookup_insert_spec idx prest c rest
      simp only [insert, lookup, PathPattern.matchesPath, Option.getD_some] at ih ⊢
      exact ⟨fun hm ↦ (List.Perm.append_right _ (List.Perm.append_left _ (ih.1 hm))).trans
          (by simp only [List.append_assoc, List.cons_append]; exact List.perm_middle),
        fun hm ↦ by simp [ih.2 hm]⟩
  | .lit s :: prest, .node _ _ _ lits, seg :: rest => by
    simp only [insert, lookup, PathPattern.matchesPath, find_updateLiteral]
    by_cases hs : s = seg
    · subst hs
      cases hf : lits.find? (·.1 == s) with
      | none =>
        have ih := lookup_insert_spec idx prest empty rest
        simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, Option.map_none, Option.getD_none,
          lookup_empty] at ih ⊢
        exact ⟨fun hm ↦ List.Perm.append_right _ (List.Perm.append_right _ (ih.1 hm)),
          fun hm ↦ by simp [ih.2 hm]⟩
      | some p =>
        have ih := lookup_insert_spec idx prest p.2 rest
        simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, Option.map_some,
          Option.getD_some] at ih ⊢
        exact ⟨fun hm ↦ List.Perm.append_right _ (List.Perm.append_right _ (ih.1 hm)),
          fun hm ↦ by simp [ih.2 hm]⟩
    · simp [hs, beq_false_of_ne hs]

/-- `PathTrie.ofList.go` returns a permutation of matching indices in `start ..< start + len`. -/
theorem lookup_ofList_go_perm (start : Nat) (pats : List (List PathSeg)) (segs : List String) :
    ((ofList.go start pats).lookup segs).Perm
      (((List.range pats.length).filter fun j ↦
        (pats[j]?.map (PathPattern.matchesPath · segs)).getD false).map (start + ·)) := by
  induction pats generalizing start with
  | nil => simp [ofList.go]
  | cons pat rest ih =>
    rw [ofList.go, List.length_cons, List.range_succ_eq_map, List.filter_cons]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.filter_map]
    have hrest : (((List.range rest.length).filter
        ((fun j ↦ (Option.map (PathPattern.matchesPath · segs) (pat :: rest)[j]?).getD false) ∘
          Nat.succ)).map Nat.succ).map (start + ·) =
        (((List.range rest.length).filter fun j ↦
          (rest[j]?.map (PathPattern.matchesPath · segs)).getD false).map (start + 1 + ·)) := by
      simp only [List.map_map, Function.comp_def, List.getElem?_cons_succ]
      congr 1; funext j; omega
    have hih := ih (start + 1)
    cases hm : PathPattern.matchesPath pat segs
    · simp only [Bool.false_eq_true, ↓reduceIte, hrest,
        (lookup_insert_spec start pat _ segs).2 hm]
      exact hih
    · simp only [↓reduceIte, List.map_cons, Nat.add_zero, hrest]
      exact ((lookup_insert_spec start pat _ segs).1 hm).trans (List.Perm.cons start hih)

/-- Membership characterization for `PathTrie.ofList.go`. -/
theorem mem_lookup_ofList_go (start : Nat) (pats : List (List PathSeg))
    (segs : List String) (x : Nat) :
    x ∈ (ofList.go start pats).lookup segs ↔
      ∃ (j : Nat) (hj : j < pats.length),
        x = start + j ∧ PathPattern.matchesPath pats[j] segs = true := by
  rw [(lookup_ofList_go_perm start pats segs).mem_iff]
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨j, ⟨hj, hm⟩, h⟩ ↦ ⟨j, hj, h.symm, by simpa [List.getElem?_eq_getElem hj] using hm⟩,
    fun ⟨j, hj, h, hm⟩ ↦ ⟨j, ⟨hj, by simp [List.getElem?_eq_getElem hj, hm]⟩, h.symm⟩⟩

end PathTrie

/-! ## Frozen arena trie (`FlatTrie`) with O(1) `Std.HashMap` literal edges -/

/-- Flat `Type 0` trie node with O(1) `Std.HashMap String Nat` literal edges. -/
structure TrieNode : Type where
  /-- Indices of exact-end routes. -/
  exact : List Nat := []
  /-- Indices of trailing `.captureAll` routes rooted here. -/
  catchAll : List Nat := []
  /-- Optional child node index for single-segment `.capture`. -/
  capture : Option Nat := none
  /-- Hash-indexed child nodes for literal path segments. -/
  literals : Std.HashMap String Nat := {}

/-- Frozen array-backed prefix trie with O(1) per-segment literal dispatch. -/
structure FlatTrie : Type where
  /-- Arena of trie nodes. -/
  nodes : Array TrieNode
  /-- Root node index inside `nodes`. -/
  root : Nat := 0

namespace FlatTrie

/-- Look up candidate route indices starting at `nodeId`. Recurses strictly on `segs`. -/
def lookupAt (nodes : Array TrieNode) (nodeId : Nat) : List String → List Nat
  | [] => match nodes[nodeId]? with | some n => n.exact ++ n.catchAll | none => []
  | seg :: rest =>
    match nodes[nodeId]? with
    | none => []
    | some n =>
      let fromLit := match n.literals[seg]? with | some c => lookupAt nodes c rest | none => []
      let fromCap := match n.capture with | some c => lookupAt nodes c rest | none => []
      fromLit ++ fromCap ++ n.catchAll

/-- Look up candidate route indices from the root of `ft`. -/
def lookup (ft : FlatTrie) (segs : List String) : List Nat := lookupAt ft.nodes ft.root segs

/-- Look up candidate indices in ascending declaration order (no extra allocation for ≤ 1 hit). -/
def lookupSorted (ft : FlatTrie) (segs : List String) : List Nat :=
  match ft.lookup segs with
  | [] => []
  | [x] => [x]
  | xs => xs.mergeSort (· ≤ ·)

/-- Monotonic arena extension: pushing new nodes preserves every prior index. -/
def ArrayExtends (a b : Array TrieNode) : Prop :=
  a.size ≤ b.size ∧ ∀ i, i < a.size → b[i]? = a[i]?

private theorem ArrayExtends.trans {a b c : Array TrieNode}
    (h1 : ArrayExtends a b) (h2 : ArrayExtends b c) : ArrayExtends a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi ↦ (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

private theorem ArrayExtends.push (a : Array TrieNode) (n : TrieNode) :
    ArrayExtends a (a.push n) :=
  ⟨by simp [Array.size_push], fun _ hi ↦
    (Array.getElem?_push_lt hi).trans (Array.getElem?_eq_getElem hi).symm⟩

/-- Child trie found in a literal edge list has strictly smaller `sizeOf`. -/
theorem sizeOf_snd_lt_of_find? {lits : List (String × PathTrie)} {seg : String}
    {p : String × PathTrie} (h : lits.find? (·.1 == seg) = some p) :
    sizeOf p.2 < sizeOf lits := by
  have hlt := List.sizeOf_lt_of_mem (List.mem_of_find?_eq_some h)
  cases p; simp only [Prod.mk.sizeOf_spec] at hlt ⊢; omega

/-- Kripke semantic representation predicate relating `nodes[id]` to a `PathTrie`. -/
def TreeIn (nodes : Array TrieNode) (id : Nat) : PathTrie → Prop
  | .node ex ca cap lits =>
    ∃ n, nodes[id]? = some n ∧ n.exact = ex ∧ n.catchAll = ca ∧
      (match cap, n.capture with
       | none, none => True | some ct, some cid => TreeIn nodes cid ct | _, _ => False) ∧
      (∀ seg, (lits.find? (·.1 == seg) = none ↔ n.literals[seg]? = none) ∧
        ∀ p lid (h : lits.find? (·.1 == seg) = some p), n.literals[seg]? = some lid →
          have _ : sizeOf p.2 < sizeOf lits := sizeOf_snd_lt_of_find? h
          TreeIn nodes lid p.2)
termination_by t => sizeOf t
decreasing_by · simp_wf; omega
              · simp_wf; omega

private theorem TreeIn.mono {a b : Array TrieNode} (hab : ArrayExtends a b) :
    ∀ {id : Nat} {t : PathTrie}, TreeIn a id t → TreeIn b id t
  | id, .node _ _ cap lits, h => by
    unfold TreeIn at h ⊢
    rcases h with ⟨⟨ex', ca', ncap, nlits⟩, hn, hex, hca, hcap, hlit⟩
    have hlt : id < a.size := (Array.getElem?_eq_some_iff.mp hn).1
    refine ⟨⟨ex', ca', ncap, nlits⟩, (hab.2 id hlt).trans hn, hex, hca, ?_, fun seg ↦
      ⟨(hlit seg).1, fun p lid hf hm ↦ ?_⟩⟩
    · cases hce : cap with
      | none => rw [hce] at hcap; cases ncap <;> trivial
      | some ct =>
        rw [hce] at hcap; have _ : sizeOf ct < sizeOf cap := by rw [hce]; simp
        cases ncap with | none => cases hcap | some _ => exact TreeIn.mono hab hcap
    · have _ : sizeOf p.2 < sizeOf lits := sizeOf_snd_lt_of_find? hf
      exact TreeIn.mono hab ((hlit seg).2 p lid hf hm)
termination_by _ t => sizeOf t
decreasing_by · simp_wf; omega
              · simp_wf; omega

/-- Arena lookup matches staging `PathTrie.lookup` whenever `TreeIn` holds. -/
theorem lookupAt_of_TreeIn (nodes : Array TrieNode) :
    ∀ (segs : List String) {id : Nat} {t : PathTrie},
      TreeIn nodes id t → lookupAt nodes id segs = t.lookup segs
  | [], _, .node _ _ _ _, h => by
    unfold TreeIn at h; rcases h with ⟨_, hn, hex, hca, _, _⟩
    simp [lookupAt, PathTrie.lookup, hn, hex, hca]
  | seg :: rest, _, .node _ _ cap lits, h => by
    unfold TreeIn at h; rcases h with ⟨⟨_, _, ncap, nlits⟩, hn, _, hca, hcap, hlit⟩
    dsimp only at hca hcap hlit
    have hL : (match nlits[seg]? with | some c => lookupAt nodes c rest | none => []) =
        (match lits.find? (·.1 == seg) with | some (_, c) => c.lookup rest | none => []) := by
      obtain ⟨hnone, hsome⟩ := hlit seg
      cases hf : lits.find? (·.1 == seg) with
      | none => simp [hnone.mp hf]
      | some p =>
        cases hm : nlits[seg]? with
        | none => exact absurd (hnone.mpr hm) (by simp [hf])
        | some lid => exact lookupAt_of_TreeIn nodes rest (hsome p lid hf hm)
    cases cap <;> cases ncap <;> try cases hcap
    · simp [lookupAt, PathTrie.lookup, hn, hca, hL]
    · simp [lookupAt, PathTrie.lookup, hn, hca, hL, lookupAt_of_TreeIn nodes rest hcap]

/-- Freeze a `PathTrie` into a flat `Array TrieNode` arena with `Std.HashMap` literal edges. -/
def freezeAux : PathTrie → Array TrieNode → Nat × Array TrieNode
  | .node ex ca cap lits, acc =>
    let (cap?, acc1) := match cap with
      | none => (none, acc)
      | some c => let (cid, acc') := freezeAux c acc; (some cid, acc')
    let (litMap, acc2) := freezeLits lits acc1
    (acc2.size, acc2.push { exact := ex, catchAll := ca, capture := cap?, literals := litMap })
where
  /-- Freeze literal edge association list right-to-left so earlier duplicate keys win. -/
  freezeLits : List (String × PathTrie) → Array TrieNode → Std.HashMap String Nat × Array TrieNode
    | [], acc => ({}, acc)
    | (k, c) :: rest, acc =>
      let (mp1, acc1) := freezeLits rest acc
      let (cid, acc2) := freezeAux c acc1
      (mp1.insert k cid, acc2)

/-- Freeze a `PathTrie` into a `FlatTrie`. -/
def freeze (t : PathTrie) : FlatTrie := let (root, nodes) := freezeAux t #[]; { nodes, root }

private abbrev LitsIn (nodes : Array TrieNode) (lits : List (String × PathTrie))
    (mp : Std.HashMap String Nat) : Prop :=
  ∀ seg, (lits.find? (·.1 == seg) = none ↔ mp[seg]? = none) ∧
    ∀ p lid, lits.find? (·.1 == seg) = some p → mp[seg]? = some lid → TreeIn nodes lid p.2

private theorem freezeNode_spec (ex ca : List Nat) (cap : Option PathTrie)
    (lits : List (String × PathTrie)) (acc acc1 : Array TrieNode) (cap? : Option Nat)
    (hExt1 : ArrayExtends acc acc1)
    (hCap : match cap, cap? with
      | none, none => True | some ct, some cid => TreeIn acc1 cid ct | _, _ => False)
    (hExt2 : ArrayExtends acc1 (freezeAux.freezeLits lits acc1).2)
    (hLits : LitsIn (freezeAux.freezeLits lits acc1).2 lits (freezeAux.freezeLits lits acc1).1) :
    let r := freezeAux.freezeLits lits acc1
    let nd : TrieNode := { exact := ex, catchAll := ca, capture := cap?, literals := r.1 }
    ArrayExtends acc (r.2.push nd) ∧ TreeIn (r.2.push nd) r.2.size (.node ex ca cap lits) := by
  dsimp only
  have hPush := ArrayExtends.push (freezeAux.freezeLits lits acc1).2
    ⟨ex, ca, cap?, (freezeAux.freezeLits lits acc1).1⟩
  refine ⟨(hExt1.trans hExt2).trans hPush, ?_⟩
  unfold TreeIn
  refine ⟨⟨ex, ca, cap?, (freezeAux.freezeLits lits acc1).1⟩, by simp, rfl, rfl, ?_, fun seg ↦
    ⟨(hLits seg).1, fun p lid hf hm ↦ TreeIn.mono hPush ((hLits seg).2 p lid hf hm)⟩⟩
  match cap, cap?, hCap with
  | none, none, _ => trivial
  | some _, some _, hc => exact TreeIn.mono (hExt2.trans hPush) hc

mutual
  private theorem freezeAux_spec : ∀ (t : PathTrie) (acc : Array TrieNode),
      ArrayExtends acc (freezeAux t acc).2 ∧ TreeIn (freezeAux t acc).2 (freezeAux t acc).1 t
    | .node ex ca cap lits, acc => by
      cases cap with
      | none =>
        have ⟨hE2, hL⟩ := freezeLits_spec lits acc
        exact freezeNode_spec ex ca none lits acc acc none ⟨Nat.le_refl _, fun _ _ ↦ rfl⟩
          trivial hE2 hL
      | some c =>
        have ⟨hE1, hT⟩ := freezeAux_spec c acc
        have ⟨hE2, hL⟩ := freezeLits_spec lits (freezeAux c acc).2
        exact freezeNode_spec ex ca (some c) lits acc _ _ hE1 hT hE2 hL

  private theorem freezeLits_spec : ∀ (lits : List (String × PathTrie)) (acc : Array TrieNode),
      ArrayExtends acc (freezeAux.freezeLits lits acc).2 ∧
      LitsIn (freezeAux.freezeLits lits acc).2 lits (freezeAux.freezeLits lits acc).1
    | [], acc => ⟨⟨Nat.le_refl _, fun _ _ ↦ rfl⟩, fun _ ↦ by simp [freezeAux.freezeLits]⟩
    | (k, c) :: rest, acc => by
      dsimp only [freezeAux.freezeLits]
      have ⟨hExt1, hRest⟩ := freezeLits_spec rest acc
      have ⟨hExt2, hC⟩ := freezeAux_spec c (freezeAux.freezeLits rest acc).2
      refine ⟨hExt1.trans hExt2, fun seg ↦ ?_⟩
      rw [Std.HashMap.getElem?_insert]
      by_cases hk : (k == seg) = true
      · simp [hk, hC]
      · have hkf : (k == seg) = false := Bool.eq_false_iff.mpr hk
        simp only [hkf, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
        exact ⟨(hRest seg).1, fun p lid hf hm ↦ TreeIn.mono hExt2 ((hRest seg).2 p lid hf hm)⟩
end

/-- Freezing a `PathTrie` into a `FlatTrie` preserves lookup results identically. -/
theorem lookup_freeze (t : PathTrie) (segs : List String) :
    (freeze t).lookup segs = t.lookup segs :=
  lookupAt_of_TreeIn _ segs (freezeAux_spec t #[]).2

end FlatTrie

/-! ## Compiled `RouteTrie` and exact equivalence with `ApiSpec` -/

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
  { routes := rs.toArray
    trie := FlatTrie.freeze (PathTrie.ofList (rs.map CompiledRoute.pathPattern)) }

/-- Fold `MatchResult.orElse` over candidate routes, short-circuiting on `.ok`. -/
def matchCandidates {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (s : S_in) (req : HttpRequest HttpBody) :
    List (CompiledRoute api) → MatchResult (api.toTransitionSpec.Req s)
  | [] => .notFound
  | r :: rs =>
    match r.matchAt s req with
    | .ok v => .ok v
    | res => res.orElse (matchCandidates s req rs)

private theorem matchCandidates_eq_foldOrElse {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (s : S_in) (req : HttpRequest HttpBody) (cs : List (CompiledRoute api)) :
    matchCandidates s req cs = MatchResult.foldOrElse (cs.map (·.matchAt s req)) := by
  induction cs with
  | nil => rfl
  | cons r rs ih =>
    simp only [matchCandidates, List.map_cons, MatchResult.foldOrElse, ← ih]
    cases r.matchAt s req <;> rfl

/-- Match and decode `req` at state `s` using a compiled `RouteTrie`. -/
def matchRequestAt {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (rt : RouteTrie api) (s : S_in) (req : HttpRequest HttpBody) :
    MatchResult (api.toTransitionSpec.Req s) :=
  matchCandidates s req ((rt.trie.lookupSorted req.path).filterMap (rt.routes[·]?))

private theorem foldOrElse_filter_of_notFound {α : Type _} {β : Type} (xs : List α)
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

private theorem foldOrElse_map_notFound {α : Type _} {β : Type} (xs : List α)
    (f : α → MatchResult β) (hf : ∀ x ∈ xs, f x = .notFound) :
    MatchResult.foldOrElse (xs.map f) = .notFound := by
  simpa [MatchResult.foldOrElse] using
    (foldOrElse_filter_of_notFound xs (fun _ ↦ false) f fun x hx _ ↦ hf x hx).symm

private theorem focus_foldOrElse_eq {S_in S_out P Q : Type}
    {inner : ApiSpec S_in S_out} {target : ApiSpec P Q}
    {p : P → Option S_in} {u : P → S_out → Q}
    {embed : ∀ s s', p s = some s' →
      inner.toTransitionSpec.Req s' → target.toTransitionSpec.Req s}
    (ih : ∀ s' req, inner.matchRequestAt s' req =
      MatchResult.foldOrElse (inner.compiledRoutes.map (·.matchAt s' req)))
    (s : P) (req : HttpRequest HttpBody) :
    (match hp : p s with
      | none => .notFound
      | some s' => (inner.matchRequestAt s' req).map (embed s s' hp)) =
      MatchResult.foldOrElse
        (inner.compiledRoutes.map fun x ↦
          (CompiledRoute.focusRoute p u embed x).matchAt s req) := by
  split
  · next hp =>
    exact (foldOrElse_map_notFound inner.compiledRoutes _ fun _ _ ↦ by
      simp only [CompiledRoute.focusRoute]; split
      · rfl
      · next _ h0 => rw [hp] at h0; cases h0).symm
  · next s' hp =>
    rw [ih s' req, ← MatchResult.foldOrElse_map, List.map_map]
    congr 1; exact List.map_congr_left fun _ _ ↦ by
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
      exact (foldOrElse_map_notFound inner.compiledRoutes _ fun _ _ ↦ by
        simp [CompiledRoute.prependPrefix, hs]).symm
    | some tail =>
      have hinner := api_matchRequestAt_eq_foldOrElse inner s { req with path := tail }
      dsimp only [ApiSpec.toTransitionSpec, CompiledRoute.prependPrefix] at hinner ⊢
      simpa only [hs] using hinner
  | .focusOptic p u gp inner, s, req => by
    dsimp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes]
    rw [List.map_map]
    exact focus_foldOrElse_eq (target := .focusOptic p u gp inner) (u := u)
      (embed := fun _ x h r ↦ ⟨⟨x, h⟩, r⟩) (api_matchRequestAt_eq_foldOrElse inner) s req
  | .focus p u inner, s, req => by
    dsimp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes]
    rw [List.map_map]
    exact focus_foldOrElse_eq (target := .focus p u inner) (u := u)
      (embed := fun _ x h r ↦ ⟨⟨x, h⟩, r⟩) (api_matchRequestAt_eq_foldOrElse inner) s req

private theorem compiledRoute_notFound_of_not_matches {S_in S_out : Type} :
    ∀ {api : ApiSpec S_in S_out} {c : CompiledRoute api},
      c ∈ api.compiledRoutes → ∀ (s : S_in) (req : HttpRequest HttpBody),
        PathPattern.matchesPath c.pathPattern req.path = false → c.matchAt s req = .notFound
  | .empty, _, hc, _, _, _ => by cases hc
  | .ep e, _, hc, _, req, hnm => by
    simp only [ApiSpec.compiledRoutes, List.mem_singleton] at hc; subst hc
    dsimp only [CompiledRoute.matchAt]; unfold Endpoint.matchRequestAt
    have hf : PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path = false := hnm
    simp [hf]; rfl
  | .alt _ _, _, hc, s, req, hnm => by
    simp only [ApiSpec.compiledRoutes, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
      simp [CompiledRoute.mapMatch, compiledRoute_notFound_of_not_matches hc' s req hnm,
        MatchResult.map]
  | .prefixPath segs _, _, hc, s, req, hnm => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩; simp only [CompiledRoute.prependPrefix]
    cases hs : stripPathPrefix? segs req.path with
    | none => rfl
    | some tail =>
      have hnm' : PathPattern.matchesPath c'.pathPattern tail = false := by
        simpa [CompiledRoute.pathPattern, CompiledRoute.prependPrefix, MountedEndpoint.mountPrefix,
          MountedEndpoint.parts, List.append_assoc, pathPattern_map_lit_append,
          matchesPath_append_lit, hs] using hnm
      exact compiledRoute_notFound_of_not_matches hc' s { req with path := tail } hnm'
  | .focusOptic _ _ _ _, _, hc, _, _, hnm | .focus _ _ _, _, hc, _, _, hnm => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩; simp only [CompiledRoute.focusRoute]; split
    · rfl
    · next s' _ =>
      simp [compiledRoute_notFound_of_not_matches hc' s' _ hnm, MatchResult.map]

private theorem filter_range_filterMap_eq {α : Type _} (xs : List α) (p : α → Bool) :
    ((List.range xs.length).filter fun i ↦ (xs[i]?.map p).getD false).filterMap
        (xs.toArray[·]?) = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some, List.filter_map]
    cases p x <;> simpa [List.filterMap_map, Function.comp_def, List.getElem?_toArray] using ih

/-- Sorted trie lookup returns the exact declaration-ordered subsequence of matching routes. -/
theorem candidates_eq_filter {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (path : List String) :
    ((compile api).trie.lookupSorted path).filterMap ((compile api).routes[·]?) =
      api.compiledRoutes.filter fun r ↦ PathPattern.matchesPath r.pathPattern path := by
  dsimp only [compile, FlatTrie.lookupSorted]
  rw [FlatTrie.lookup_freeze]
  let rs := api.compiledRoutes
  let idxs := (List.range rs.length).filter fun i ↦
    (rs[i]?.map fun r ↦ PathPattern.matchesPath r.pathPattern path).getD false
  have hperm : ((PathTrie.ofList (rs.map CompiledRoute.pathPattern)).lookup path).Perm idxs := by
    have h := PathTrie.lookup_ofList_go_perm 0 (rs.map CompiledRoute.pathPattern) path
    simpa [PathTrie.ofList, idxs, List.getElem?_map, Option.map_map, Function.comp_def] using h
  have hle : idxs.Pairwise (· ≤ ·) := (List.pairwise_lt_range.filter _).imp Nat.le_of_lt
  have hsort :
      (match (PathTrie.ofList (rs.map CompiledRoute.pathPattern)).lookup path with
       | [] => [] | [x] => [x] | xs => xs.mergeSort (· ≤ ·)) = idxs := by
    cases hq : (PathTrie.ofList (rs.map CompiledRoute.pathPattern)).lookup path with
    | nil => exact (hq ▸ hperm).eq_of_pairwise (fun _ _ _ _ ↦ Nat.le_antisymm) (by simp) hle
    | cons a t =>
      cases t with
      | nil => exact (hq ▸ hperm).eq_of_pairwise (fun _ _ _ _ ↦ Nat.le_antisymm) (by simp) hle
      | cons b rest =>
        have hpw : ((a :: b :: rest).mergeSort (fun x y : Nat ↦ decide (x ≤ y))).Pairwise
            (· ≤ ·) := by
          simpa using List.pairwise_mergeSort (le := fun x y : Nat ↦ decide (x ≤ y))
            (by intro x y z hxy hyz; simp at hxy hyz ⊢; omega)
            (by intro x y; simp; omega) (a :: b :: rest)
        exact ((List.mergeSort_perm (a :: b :: rest) _).trans (hq ▸ hperm)).eq_of_pairwise
          (fun _ _ _ _ ↦ Nat.le_antisymm) hpw hle
  exact (congrArg (List.filterMap (rs.toArray[·]?)) hsort).trans
    (filter_range_filterMap_eq rs fun r ↦ PathPattern.matchesPath r.pathPattern path)

/-- `RouteTrie.matchRequestAt` equals `ApiSpec.matchRequestAt` unconditionally. -/
theorem matchRequestAt_compile_eq {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody) :
    (compile api).matchRequestAt s req = api.matchRequestAt s req := by
  rw [matchRequestAt, matchCandidates_eq_foldOrElse, api_matchRequestAt_eq_foldOrElse,
    candidates_eq_filter]
  exact foldOrElse_filter_of_notFound _ _ _ fun c hc hnm ↦
    compiledRoute_notFound_of_not_matches hc s req hnm

/-- Round-trip matching theorem for a compiled `RouteTrie`. -/
theorem matchRequestAt_compile_encodeRequestAt {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (hl : api.Lawful) (s : S_in) (hwf : api.WellFormedAt s = true)
    (req : api.toTransitionSpec.Req s) :
    (compile api).matchRequestAt s (api.encodeRequestAt s req) = .ok req := by
  rw [matchRequestAt_compile_eq]; exact ApiSpec.matchRequestAt_encodeRequestAt api hl s hwf req

/-- Inspect whether `req` matches any route in a compiled `RouteTrie`, ignoring state optics.
Matches `ApiSpec.routeHintIgnoringGuards` identically, including `Allow` method ordering. -/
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

/-- Any `.ok` match from a compiled `RouteTrie` witnesses an active matching endpoint in
`api.endpoints` (without requiring `WellFormedAt`). -/
theorem matchRequestAt_compile_ok_witness {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody)
    (v : api.toTransitionSpec.Req s)
    (hmatch : (compile api).matchRequestAt s req = .ok v) :
    ∃ ep ∈ api.endpoints, ep.isActive s = true ∧ ep.method = req.method ∧
      PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path = true := by
  rw [matchRequestAt_compile_eq] at hmatch
  obtain ⟨ep, hact, hmeth, hpat⟩ := ApiSpec.matchRequestAt_witness_active api s req v hmatch
  obtain ⟨hep, hia⟩ := List.mem_filter.mp hact
  exact ⟨ep, hep, hia, hmeth.symm, hpat⟩

end RouteTrie

end PolyFunServer.Api
