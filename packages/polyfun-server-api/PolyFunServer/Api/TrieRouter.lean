module

public import Std.Data.HashMap.Lemmas
public import PolyFunServer.Api.Soundness.Route

/-!
# Compiled `Type 0` prefix-trie HTTP router (`RouteTrie`)

Compiles any `ApiSpec S_in S_out` into an array of state-independent `CompiledRoute`s indexed by
a flat `Type 0` prefix trie (`FlatTrie`: `Array TrieNode` with O(1) `Std.HashMap String Nat`
literal edges). Proves exact equivalence to `ApiSpec.matchRequestAt` via a single monoid
homomorphism over `MatchResult.foldOrElse` and a Kripke invariant for `PathTrie.freeze`.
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
    (r : CompiledRoute a) : CompiledRoute b where
  mounted := r.mounted
  matchAt s req := (r.matchAt s req).map (f s)

/-- Prepend literal prefix segments onto a compiled route. -/
def prependPrefix {S_in S_out : Type} {inner : ApiSpec S_in S_out}
    (segs : List String) (r : CompiledRoute inner) :
    CompiledRoute (ApiSpec.prefixPath segs inner) where
  mounted := r.mounted.mountPrefix segs
  matchAt s req :=
    match stripPathPrefix? segs req.path with
    | none => .notFound
    | some tail => r.matchAt s { req with path := tail }

/-- Focus a compiled route through `(preview, update)`. -/
def focusRoute {S_in S_out P Q : Type} {inner : ApiSpec S_in S_out}
    {target : ApiSpec P Q} (preview : P → Option S_in) (update : P → S_out → Q)
    (embed : ∀ s s', preview s = some s' →
      inner.toTransitionSpec.Req s' → target.toTransitionSpec.Req s)
    (r : CompiledRoute inner) : CompiledRoute target where
  mounted := r.mounted.mountFocus preview update
  matchAt s req :=
    match hp : preview s with
    | none => .notFound
    | some s' => (r.matchAt s' req).map (embed s s' hp)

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
    ∀ (api : ApiSpec S_in S_out),
      api.compiledRoutes.map (·.mounted) = api.endpoints
  | .empty => rfl
  | .ep _ => rfl
  | .alt l r => by
    simp only [compiledRoutes, endpoints, List.map_append, List.map_map]
    rw [← map_mounted_compiledRoutes l, ← map_mounted_compiledRoutes r]
    rfl
  | .prefixPath segs inner => by
    simp only [compiledRoutes, endpoints, List.map_map]
    rw [← map_mounted_compiledRoutes inner]; simp [Function.comp_def, CompiledRoute.prependPrefix]
  | .focusOptic p u _ inner => by
    simp only [compiledRoutes, endpoints, List.map_map]
    rw [← map_mounted_compiledRoutes inner]; simp [Function.comp_def, CompiledRoute.focusRoute]
  | .focus p u inner => by
    simp only [compiledRoutes, endpoints, List.map_map]
    rw [← map_mounted_compiledRoutes inner]; simp [Function.comp_def, CompiledRoute.focusRoute]

end ApiSpec

/-! ## `Type 0` staging trie (`PathTrie`) frozen into `Array` + `Std.HashMap` (`FlatTrie`) -/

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
    if k == seg then (k, f child) :: rest
    else (k, child) :: updateLiteral seg f rest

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
def ofList (pats : List (List PathSeg)) : PathTrie :=
  go 0 pats
where
  /-- Insert `pats` starting at route index `i`. -/
  go (i : Nat) : List (List PathSeg) → PathTrie
    | [] => empty
    | pat :: rest => insert i pat (go (i + 1) rest)

private theorem find_updateLiteral_eq (seg : String) (f : PathTrie → PathTrie) :
    ∀ (lits : List (String × PathTrie)),
      (updateLiteral seg f lits).find? (·.1 == seg) =
        some (seg, f (((lits.find? (·.1 == seg)).map Prod.snd).getD empty))
  | [] => by simp [updateLiteral]
  | (k, c) :: rest => by
    unfold updateLiteral
    by_cases hk : (k == seg) = true
    · have hkeq : k = seg := eq_of_beq hk
      simp [hkeq]
    · simp [hk, find_updateLiteral_eq seg f rest]

private theorem find_updateLiteral_ne {seg target : String} (hne : seg ≠ target)
    (f : PathTrie → PathTrie) :
    ∀ (lits : List (String × PathTrie)),
      (updateLiteral seg f lits).find? (·.1 == target) = lits.find? (·.1 == target)
  | [] => by simp [updateLiteral, beq_false_of_ne hne]
  | (k, c) :: rest => by
    unfold updateLiteral
    by_cases hk : (k == seg) = true
    · have hkt : (k == target) = false := beq_false_of_ne (eq_of_beq hk ▸ hne)
      simp [hk, hkt]
    · by_cases hkt : (k == target) = true <;> simp [hk, hkt, find_updateLiteral_ne hne f rest]

/-- Lookup after `PathTrie.insert` matches `idx` iff `pat` matches `segs`, plus prior entries. -/
theorem mem_lookup_insert (idx : Nat) :
    ∀ (pat : List PathSeg) (t : PathTrie) (segs : List String) (x : Nat),
      x ∈ (insert idx pat t).lookup segs ↔
        (x = idx ∧ PathPattern.matchesPath pat segs = true) ∨ x ∈ t.lookup segs
  | [], .node _ _ _ _, [], _
  | [], .node _ _ _ _, _ :: _, _ => by
    simp [insert, lookup, PathPattern.matchesPath]
  | [.captureAll _], .node _ _ _ _, [], _
  | [.captureAll _], .node _ _ _ _, _ :: _, _ => by
    simp [insert, lookup, PathPattern.matchesPath]; tauto
  | .captureAll _ :: _ :: _, _, _, _ => by simp [insert, PathPattern.matchesPath]
  | .capture _ :: _, .node _ _ _ _, [], _ => by simp [insert, lookup, PathPattern.matchesPath]
  | .capture _ :: prest, .node _ _ cap _, _ :: rest, x => by
    simp only [insert, lookup, PathPattern.matchesPath, List.mem_append]
    cases cap with
    | none =>
      rw [Option.getD_none, mem_lookup_insert idx prest empty rest x]
      simp only [lookup_empty, List.not_mem_nil, or_false]
      tauto
    | some c => simp [mem_lookup_insert idx prest c rest x]; tauto
  | .lit _ :: _, .node _ _ _ _, [], _ => by simp [insert, lookup, PathPattern.matchesPath]
  | .lit s :: prest, .node _ _ _ lits, seg :: rest, x => by
    simp only [insert, lookup, PathPattern.matchesPath, Bool.and_eq_true, beq_iff_eq,
      List.mem_append]
    by_cases hs : s = seg
    · subst hs
      rw [find_updateLiteral_eq s (insert idx prest) lits]
      cases hf : lits.find? (·.1 == s) with
      | none =>
        rw [Option.map_none, Option.getD_none, mem_lookup_insert idx prest empty rest x]
        simp only [lookup_empty, List.not_mem_nil]
        tauto
      | some p => simp [mem_lookup_insert idx prest p.2 rest x]; tauto
    · rw [find_updateLiteral_ne hs (insert idx prest) lits]
      simp [hs]

/-- Membership characterization for `PathTrie.ofList.go`. -/
theorem mem_lookup_ofList_go (start : Nat) (pats : List (List PathSeg))
    (segs : List String) (x : Nat) :
    x ∈ (ofList.go start pats).lookup segs ↔
      ∃ (j : Nat) (hj : j < pats.length),
        x = start + j ∧ PathPattern.matchesPath pats[j] segs = true := by
  induction pats generalizing start with
  | nil => simp [ofList.go, lookup_empty]
  | cons pat rest ih =>
    rw [ofList.go, mem_lookup_insert, ih (start + 1)]
    constructor
    · rintro (⟨rfl, hm⟩ | ⟨j, hj, rfl, hm⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by omega, hm⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, by omega, hm⟩
    · rintro ⟨j, hj, rfl, hm⟩
      cases j with
      | zero => exact Or.inl ⟨by omega, hm⟩
      | succ k => exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hj, by omega, hm⟩

end PathTrie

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
  | [] =>
    match nodes[nodeId]? with
    | some n => n.exact ++ n.catchAll
    | none => []
  | seg :: rest =>
    match nodes[nodeId]? with
    | none => []
    | some n =>
      let fromLit := match n.literals[seg]? with | some c => lookupAt nodes c rest | none => []
      let fromCap := match n.capture with | some c => lookupAt nodes c rest | none => []
      fromLit ++ fromCap ++ n.catchAll

/-- Look up candidate route indices from the root of `ft`. -/
def lookup (ft : FlatTrie) (segs : List String) : List Nat :=
  lookupAt ft.nodes ft.root segs

/-- Monotonic arena extension: pushing new nodes preserves every prior index. -/
def ArrayExtends (a b : Array TrieNode) : Prop :=
  a.size ≤ b.size ∧ ∀ i, i < a.size → b[i]? = a[i]?

private theorem ArrayExtends.refl (a : Array TrieNode) : ArrayExtends a a :=
  ⟨Nat.le_refl _, fun _ _ ↦ rfl⟩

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
  have hmem := List.mem_of_find?_eq_some h
  have hlt := List.sizeOf_lt_of_mem hmem
  cases p; simp only [Prod.mk.sizeOf_spec] at hlt ⊢; omega

/-- Kripke semantic representation predicate relating `nodes[id]` to a `PathTrie`. -/
def TreeIn (nodes : Array TrieNode) (id : Nat) : PathTrie → Prop
  | .node ex ca cap lits =>
    id < nodes.size ∧
    ∃ n, nodes[id]? = some n ∧ n.exact = ex ∧ n.catchAll = ca ∧
      (match cap, n.capture with
       | none, none => True
       | some ct, some cid => TreeIn nodes cid ct
       | _, _ => False) ∧
      (∀ seg,
        (lits.find? (·.1 == seg) = none ↔ n.literals[seg]? = none) ∧
        ∀ p lid (h : lits.find? (·.1 == seg) = some p),
          n.literals[seg]? = some lid →
          have _ : sizeOf p.2 < sizeOf lits := sizeOf_snd_lt_of_find? h
          TreeIn nodes lid p.2)
termination_by t => sizeOf t
decreasing_by
  · simp_wf; omega
  · simp_wf; omega

private theorem TreeIn.mono {a b : Array TrieNode} (hab : ArrayExtends a b) :
    ∀ {id : Nat} {t : PathTrie}, TreeIn a id t → TreeIn b id t
  | id, .node _ _ cap lits, h => by
    unfold TreeIn at h ⊢
    rcases h with ⟨hlt, ⟨ex', ca', ncap, nlits⟩, hn, hex, hca, hcap, hlit⟩
    dsimp only at hcap hlit
    refine ⟨Nat.lt_of_lt_of_le hlt hab.1, ⟨ex', ca', ncap, nlits⟩,
      (hab.2 id hlt).trans hn, hex, hca, ?_, fun seg ↦ ?_⟩
    · cases hce : cap with
      | none =>
        rw [hce] at hcap
        cases ncap <;> trivial
      | some ct =>
        rw [hce] at hcap
        have _ : sizeOf ct < sizeOf cap := by rw [hce]; simp
        cases ncap with
        | none => cases hcap
        | some cid => exact TreeIn.mono hab hcap
    · refine ⟨(hlit seg).1, fun p lid hf hm ↦ ?_⟩
      have _ : sizeOf p.2 < sizeOf lits := sizeOf_snd_lt_of_find? hf
      exact TreeIn.mono hab ((hlit seg).2 p lid hf hm)
termination_by _ t => sizeOf t
decreasing_by
  · simp_wf; omega
  · simp_wf; omega

/-- Arena lookup matches staging `PathTrie.lookup` whenever `TreeIn` holds. -/
theorem lookupAt_of_TreeIn (nodes : Array TrieNode) :
    ∀ (segs : List String) {id : Nat} {t : PathTrie},
      TreeIn nodes id t → lookupAt nodes id segs = t.lookup segs
  | [], _, .node _ _ _ _, h => by
    unfold TreeIn at h
    rcases h with ⟨_, _, hn, hex, hca, _, _⟩
    simp [lookupAt, PathTrie.lookup, hn, hex, hca]
  | seg :: rest, _, .node _ _ cap lits, h => by
    unfold TreeIn at h
    rcases h with ⟨_, ⟨ex', ca', ncap, nlits⟩, hn, _, hca, hcap, hlit⟩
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
    cases cap with
    | none =>
      cases ncap with
      | none => simp [lookupAt, PathTrie.lookup, hn, hca, hL]
      | some _ => cases hcap
    | some ct =>
      cases ncap with
      | none => cases hcap
      | some cid =>
        have hC := lookupAt_of_TreeIn nodes rest hcap
        simp [lookupAt, PathTrie.lookup, hn, hca, hL, hC]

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
def freeze (t : PathTrie) : FlatTrie :=
  let (root, nodes) := freezeAux t #[]
  { nodes, root }

private theorem freezeNode_spec (ex ca : List Nat) (cap : Option PathTrie)
    (lits : List (String × PathTrie)) (acc acc1 : Array TrieNode) (cap? : Option Nat)
    (hExt1 : ArrayExtends acc acc1)
    (hCap : match cap, cap? with
      | none, none => True
      | some ct, some cid => TreeIn acc1 cid ct
      | _, _ => False)
    (hExt2 : ArrayExtends acc1 (freezeAux.freezeLits lits acc1).2)
    (hLits : ∀ seg,
      (lits.find? (·.1 == seg) = none ↔ (freezeAux.freezeLits lits acc1).1[seg]? = none) ∧
      ∀ p lid, lits.find? (·.1 == seg) = some p →
        (freezeAux.freezeLits lits acc1).1[seg]? = some lid →
        TreeIn (freezeAux.freezeLits lits acc1).2 lid p.2) :
    let litRes := freezeAux.freezeLits lits acc1
    let node : TrieNode :=
      { exact := ex, catchAll := ca, capture := cap?, literals := litRes.1 }
    ArrayExtends acc (litRes.2.push node) ∧
    TreeIn (litRes.2.push node) litRes.2.size (.node ex ca cap lits) := by
  dsimp only
  have hPush := ArrayExtends.push (freezeAux.freezeLits lits acc1).2
    { exact := ex, catchAll := ca, capture := cap?,
      literals := (freezeAux.freezeLits lits acc1).1 }
  refine ⟨(hExt1.trans hExt2).trans hPush, ?_⟩
  unfold TreeIn
  refine ⟨by simp [Array.size_push],
    { exact := ex, catchAll := ca, capture := cap?,
      literals := (freezeAux.freezeLits lits acc1).1 },
    by simp, rfl, rfl, ?_, fun seg ↦ ?_⟩
  · match cap, cap?, hCap with
    | none, none, _ => trivial
    | some _, some _, hc => exact TreeIn.mono (hExt2.trans hPush) hc
  · exact ⟨(hLits seg).1, fun p lid hf hm ↦ TreeIn.mono hPush ((hLits seg).2 p lid hf hm)⟩

mutual
  private theorem freezeAux_spec :
      ∀ (t : PathTrie) (acc : Array TrieNode),
        ArrayExtends acc (freezeAux t acc).2 ∧
        TreeIn (freezeAux t acc).2 (freezeAux t acc).1 t
    | .node ex ca cap lits, acc => by
      cases cap with
      | none =>
        dsimp only [freezeAux]
        have ⟨hE2, hL⟩ := freezeLits_spec lits acc
        exact freezeNode_spec ex ca none lits acc acc none (ArrayExtends.refl acc) trivial hE2 hL
      | some c =>
        dsimp only [freezeAux]
        have ⟨hE1, hT⟩ := freezeAux_spec c acc
        have ⟨hE2, hL⟩ := freezeLits_spec lits (freezeAux c acc).2
        exact freezeNode_spec ex ca (some c) lits acc _ _ hE1 hT hE2 hL

  private theorem freezeLits_spec :
      ∀ (lits : List (String × PathTrie)) (acc : Array TrieNode),
        ArrayExtends acc (freezeAux.freezeLits lits acc).2 ∧
        ∀ seg,
          (lits.find? (·.1 == seg) = none ↔
            (freezeAux.freezeLits lits acc).1[seg]? = none) ∧
          ∀ p lid, lits.find? (·.1 == seg) = some p →
            (freezeAux.freezeLits lits acc).1[seg]? = some lid →
            TreeIn (freezeAux.freezeLits lits acc).2 lid p.2
    | [], acc => ⟨ArrayExtends.refl acc, fun _ ↦ by simp [freezeAux.freezeLits]⟩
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

/-! ## Compiled `RouteTrie` and parity with `ApiSpec.matchRequestAt` -/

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
  matchCandidates s req ((rt.trie.lookup req.path).filterMap (rt.routes[·]?))

private theorem foldOrElse_map_notFound {α : Type _} {β : Type} (xs : List α)
    (f : α → MatchResult β) (hf : ∀ x ∈ xs, f x = MatchResult.notFound) :
    MatchResult.foldOrElse (xs.map f) = MatchResult.notFound := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, MatchResult.foldOrElse, hf x List.mem_cons_self,
      ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))]
    rfl

private theorem focus_foldOrElse_none {S_in S_out P Q : Type}
    {inner : ApiSpec S_in S_out} {target : ApiSpec P Q}
    {p : P → Option S_in} {u : P → S_out → Q}
    {embed : ∀ s s', p s = some s' →
      inner.toTransitionSpec.Req s' → target.toTransitionSpec.Req s}
    {s : P} {req : HttpRequest HttpBody} (hp : p s = none) :
    MatchResult.notFound = MatchResult.foldOrElse
      (inner.compiledRoutes.map fun x ↦
        (CompiledRoute.focusRoute p u embed x).matchAt s req) :=
  (foldOrElse_map_notFound inner.compiledRoutes _ fun _ _ ↦ by
    simp only [CompiledRoute.focusRoute]
    split
    · rfl
    · next _ h0 => rw [hp] at h0; cases h0).symm

private theorem foldOrElse_map_eq {α : Type _} {β γ : Type} (xs : List α)
    (g : α → MatchResult β) (f : β → γ) (h : α → MatchResult γ)
    (heq : ∀ x ∈ xs, (g x).map f = h x) :
    (MatchResult.foldOrElse (xs.map g)).map f = MatchResult.foldOrElse (xs.map h) := by
  rw [← MatchResult.foldOrElse_map, List.map_map]
  congr 1; exact List.map_congr_left heq

private theorem focus_foldOrElse_some {S_in S_out P Q : Type}
    {inner : ApiSpec S_in S_out} {target : ApiSpec P Q}
    {p : P → Option S_in} {u : P → S_out → Q}
    {embed : ∀ s s', p s = some s' →
      inner.toTransitionSpec.Req s' → target.toTransitionSpec.Req s}
    {s : P} {s' : S_in} {req : HttpRequest HttpBody} (hp : p s = some s')
    (ih : inner.matchRequestAt s' req =
      MatchResult.foldOrElse (inner.compiledRoutes.map (·.matchAt s' req))) :
    (inner.matchRequestAt s' req).map (embed s s' hp) =
      MatchResult.foldOrElse
        (inner.compiledRoutes.map fun x ↦
          (CompiledRoute.focusRoute p u embed x).matchAt s req) := by
  rw [ih]
  refine foldOrElse_map_eq inner.compiledRoutes _ _ _ fun _ _ ↦ ?_
  simp only [CompiledRoute.focusRoute]
  split
  · next h0 => rw [hp] at h0; cases h0
  · next _ h0 => cases Option.some.inj (h0.symm.trans hp); rfl

/-- Monoid homomorphism relating `ApiSpec.matchRequestAt` directly to `api.compiledRoutes`. -/
theorem api_matchRequestAt_eq_foldOrElse {S_in S_out : Type} :
    ∀ (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody),
      api.matchRequestAt s req = MatchResult.foldOrElse (api.compiledRoutes.map (·.matchAt s req))
  | .empty, _, _ => rfl
  | .ep e, _, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.map_cons, List.map_nil,
      MatchResult.foldOrElse]
    cases e.matchRequestAt req <;> rfl
  | .alt l r, s, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.map_append,
      MatchResult.foldOrElse_append, List.map_map, Function.comp_def, CompiledRoute.mapMatch]
    rw [api_matchRequestAt_eq_foldOrElse l, api_matchRequestAt_eq_foldOrElse r,
      ← MatchResult.foldOrElse_map Sum.inl, ← MatchResult.foldOrElse_map Sum.inr]
    simp only [List.map_map, Function.comp_def]
    congr 1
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
  | .focusOptic p u gp inner, _, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.map_map, Function.comp_def]
    split
    · next hp => exact focus_foldOrElse_none hp
    · next s' hp =>
      exact focus_foldOrElse_some (target := .focusOptic p u gp inner) (u := u)
        (embed := fun _ x h r ↦ ⟨⟨x, h⟩, r⟩) hp (api_matchRequestAt_eq_foldOrElse inner s' req)
  | .focus p u inner, _, req => by
    simp only [ApiSpec.matchRequestAt, ApiSpec.compiledRoutes, List.map_map, Function.comp_def]
    split
    · next hp => exact focus_foldOrElse_none hp
    · next s' hp =>
      exact focus_foldOrElse_some (target := .focus p u inner) (u := u)
        (embed := fun _ x h r ↦ ⟨⟨x, h⟩, r⟩) hp (api_matchRequestAt_eq_foldOrElse inner s' req)

private theorem focusRoute_notFound {S_in S_out P Q : Type}
    {inner : ApiSpec S_in S_out} {target : ApiSpec P Q}
    {p : P → Option S_in} {u : P → S_out → Q}
    {embed : ∀ s s', p s = some s' →
      inner.toTransitionSpec.Req s' → target.toTransitionSpec.Req s}
    {c' : CompiledRoute inner} {s : P} {req : HttpRequest HttpBody}
    (ih : ∀ s', PathPattern.matchesPath c'.pathPattern req.path = false →
      c'.matchAt s' req = .notFound)
    (hnm : PathPattern.matchesPath (CompiledRoute.focusRoute p u embed c').pathPattern req.path =
      false) :
    (CompiledRoute.focusRoute p u embed c').matchAt s req = .notFound := by
  simp only [CompiledRoute.focusRoute]
  split
  · rfl
  · next s' _ => simp [ih s' hnm, MatchResult.map]

private theorem compiledRoute_notFound_of_not_matches {S_in S_out : Type} :
    ∀ {api : ApiSpec S_in S_out} {c : CompiledRoute api},
      c ∈ api.compiledRoutes → ∀ (s : S_in) (req : HttpRequest HttpBody),
        PathPattern.matchesPath c.pathPattern req.path = false → c.matchAt s req = .notFound
  | .empty, _, hc, _, _, _ => by cases hc
  | .ep e, _, hc, _, req, hnm => by
    simp only [ApiSpec.compiledRoutes, List.mem_singleton] at hc
    subst hc
    dsimp only [CompiledRoute.matchAt]
    unfold Endpoint.matchRequestAt
    have hf : PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path = false := hnm
    simp [hf]; rfl
  | .alt _ _, _, hc, s, req, hnm => by
    simp only [ApiSpec.compiledRoutes, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
      simp [CompiledRoute.mapMatch, compiledRoute_notFound_of_not_matches hc' s req hnm,
        MatchResult.map]
  | .prefixPath segs _, _, hc, s, req, hnm => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    simp only [CompiledRoute.prependPrefix]
    cases hs : stripPathPrefix? segs req.path with
    | none => rfl
    | some tail =>
      have hnm' : PathPattern.matchesPath c'.pathPattern tail = false := by
        simpa [CompiledRoute.pathPattern, CompiledRoute.prependPrefix,
          MountedEndpoint.mountPrefix, MountedEndpoint.parts, List.append_assoc,
          pathPattern_map_lit_append, matchesPath_append_lit, hs] using hnm
      exact compiledRoute_notFound_of_not_matches hc' s { req with path := tail } hnm'
  | .focusOptic _ _ _ _, _, hc, _, _, hnm => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    exact focusRoute_notFound (fun s' h ↦ compiledRoute_notFound_of_not_matches hc' s' _ h) hnm
  | .focus _ _ _, _, hc, _, _, hnm => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    exact focusRoute_notFound (fun s' h ↦ compiledRoute_notFound_of_not_matches hc' s' _ h) hnm

private theorem focusRoute_match_props {S_in S_out P Q : Type}
    {inner : ApiSpec S_in S_out} {target : ApiSpec P Q}
    {p : P → Option S_in} {u : P → S_out → Q}
    {embed : ∀ s s', p s = some s' →
      inner.toTransitionSpec.Req s' → target.toTransitionSpec.Req s}
    {c' : CompiledRoute inner} {s : P} {req : HttpRequest HttpBody}
    (ih : ∀ s', c'.matchAt s' req ≠ .notFound →
      c'.mounted.isActive s' = true ∧ PathPattern.matchesPath c'.pathPattern req.path = true)
    (hne : (CompiledRoute.focusRoute p u embed c').matchAt s req ≠ .notFound) :
    (CompiledRoute.focusRoute p u embed c').mounted.isActive s = true ∧
      PathPattern.matchesPath (CompiledRoute.focusRoute p u embed c').pathPattern req.path =
        true := by
  simp only [CompiledRoute.focusRoute] at hne
  split at hne
  · exact absurd rfl hne
  · next s' hp =>
    obtain ⟨ha, hpat⟩ := ih s' fun h0 ↦ hne (by simp [h0, MatchResult.map])
    exact ⟨by simpa [CompiledRoute.focusRoute, MountedEndpoint.isActive,
      MountedEndpoint.mountFocus, StateOptic.comp, StateOptic.ofPair, hp] using ha, hpat⟩

private theorem compiledRoute_match_props {S_in S_out : Type} :
    ∀ {api : ApiSpec S_in S_out} {c : CompiledRoute api},
      c ∈ api.compiledRoutes → ∀ (s : S_in) (req : HttpRequest HttpBody),
        c.matchAt s req ≠ .notFound →
        c.mounted.isActive s = true ∧
          PathPattern.matchesPath c.pathPattern req.path = true
  | .empty, _, hc, _, _, _ => by cases hc
  | .ep e, _, hc, _, req, hne => by
    simp only [ApiSpec.compiledRoutes, List.mem_singleton] at hc
    subst hc
    refine ⟨by simp [MountedEndpoint.isActive, StateOptic.id], ?_⟩
    cases hm : PathPattern.matchesPath (RequestSpec.pathPattern e.parts) req.path
    · exact absurd
        (by dsimp only [CompiledRoute.matchAt]; unfold Endpoint.matchRequestAt; simp [hm]; rfl)
        hne
    · simpa [CompiledRoute.pathPattern, MountedEndpoint.parts] using hm
  | .alt _ _, _, hc, s, req, hne => by
    simp only [ApiSpec.compiledRoutes, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
      exact compiledRoute_match_props hc' s req fun h0 ↦ hne (by
        simp [CompiledRoute.mapMatch, h0, MatchResult.map])
  | .prefixPath segs _, _, hc, s, req, hne => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    simp only [CompiledRoute.prependPrefix] at hne
    cases hs : stripPathPrefix? segs req.path with
    | none => simp [hs] at hne
    | some tail =>
      simp only [hs] at hne
      obtain ⟨ha, hp⟩ := compiledRoute_match_props hc' s { req with path := tail } hne
      exact ⟨by simpa [CompiledRoute.prependPrefix, MountedEndpoint.isActive,
        MountedEndpoint.mountPrefix] using ha,
        by simpa [CompiledRoute.pathPattern, CompiledRoute.prependPrefix,
          MountedEndpoint.mountPrefix, MountedEndpoint.parts, List.append_assoc,
          pathPattern_map_lit_append, matchesPath_append_lit, hs] using hp⟩
  | .focusOptic _ _ _ _, _, hc, _, _, hne => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    exact focusRoute_match_props (fun s' h ↦ compiledRoute_match_props hc' s' _ h) hne
  | .focus _ _ _, _, hc, _, _, hne => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    exact focusRoute_match_props (fun s' h ↦ compiledRoute_match_props hc' s' _ h) hne

private theorem focusRoute_ok_props {S_in S_out P Q : Type}
    {inner : ApiSpec S_in S_out} {target : ApiSpec P Q}
    {p : P → Option S_in} {u : P → S_out → Q}
    {embed : ∀ s s', p s = some s' →
      inner.toTransitionSpec.Req s' → target.toTransitionSpec.Req s}
    {c' : CompiledRoute inner} {s : P} {req : HttpRequest HttpBody}
    {v : target.toTransitionSpec.Req s}
    (ih : ∀ s' w, c'.matchAt s' req = .ok w →
      c'.mounted.isActive s' = true ∧ req.method = c'.mounted.method ∧
        PathPattern.matchesPath c'.pathPattern req.path = true)
    (hok : (CompiledRoute.focusRoute p u embed c').matchAt s req = .ok v) :
    (CompiledRoute.focusRoute p u embed c').mounted.isActive s = true ∧
      req.method = (CompiledRoute.focusRoute p u embed c').mounted.method ∧
      PathPattern.matchesPath (CompiledRoute.focusRoute p u embed c').pathPattern req.path =
        true := by
  simp only [CompiledRoute.focusRoute] at hok
  split at hok
  · cases hok
  · next s' hp =>
    cases hm : c'.matchAt s' req <;> simp [hm, MatchResult.map] at hok
    obtain ⟨ha, hmeth, hpat⟩ := ih s' _ hm
    exact ⟨by simpa [CompiledRoute.focusRoute, MountedEndpoint.isActive,
      MountedEndpoint.mountFocus, StateOptic.comp, StateOptic.ofPair, hp] using ha, hmeth, hpat⟩

private theorem compiledRoute_ok_props {S_in S_out : Type} :
    ∀ {api : ApiSpec S_in S_out} {c : CompiledRoute api},
      c ∈ api.compiledRoutes → ∀ (s : S_in) (req : HttpRequest HttpBody) (v),
        c.matchAt s req = .ok v →
        c.mounted.isActive s = true ∧
          req.method = c.mounted.method ∧
          PathPattern.matchesPath c.pathPattern req.path = true
  | .empty, _, hc, _, _, _, _ => by cases hc
  | .ep e, _, hc, _, req, _, hok => by
    simp only [ApiSpec.compiledRoutes, List.mem_singleton] at hc
    subst hc
    dsimp only [CompiledRoute.matchAt] at hok
    unfold Endpoint.matchRequestAt at hok
    split at hok <;> try cases hok
    split at hok <;> try cases hok
    exact ⟨by simp [MountedEndpoint.isActive, StateOptic.id], ‹_›, ‹_›⟩
  | .alt _ _, _, hc, s, req, _, hok => by
    simp only [ApiSpec.compiledRoutes, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
      (simp only [CompiledRoute.mapMatch] at hok
       cases hm : c'.matchAt s req <;> simp [hm, MatchResult.map] at hok
       exact compiledRoute_ok_props hc' s req _ hm)
  | .prefixPath segs _, _, hc, s, req, _, hok => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    simp only [CompiledRoute.prependPrefix] at hok
    cases hs : stripPathPrefix? segs req.path with
    | none => simp [hs] at hok
    | some tail =>
      simp only [hs] at hok
      obtain ⟨ha, hmeth, hp⟩ := compiledRoute_ok_props hc' s { req with path := tail } _ hok
      exact ⟨by simpa [CompiledRoute.prependPrefix, MountedEndpoint.isActive,
        MountedEndpoint.mountPrefix] using ha, hmeth,
        by simpa [CompiledRoute.pathPattern, CompiledRoute.prependPrefix,
          MountedEndpoint.mountPrefix, MountedEndpoint.parts, List.append_assoc,
          pathPattern_map_lit_append, matchesPath_append_lit, hs] using hp⟩
  | .focusOptic _ _ _ _, _, hc, _, _, _, hok => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    exact focusRoute_ok_props (fun s' _ h ↦ compiledRoute_ok_props hc' s' _ _ h) hok
  | .focus _ _ _, _, hc, _, _, _, hok => by
    simp only [ApiSpec.compiledRoutes, List.mem_map] at hc
    rcases hc with ⟨c', hc', rfl⟩
    exact focusRoute_ok_props (fun s' _ h ↦ compiledRoute_ok_props hc' s' _ _ h) hok

/-- Trie lookup returns exactly those compiled routes whose path pattern matches `path`. -/
theorem mem_candidates_iff {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (path : List String) (c : CompiledRoute api) :
    let rt := compile api
    c ∈ (rt.trie.lookup path).filterMap (rt.routes[·]?) ↔
      c ∈ api.compiledRoutes ∧ PathPattern.matchesPath c.pathPattern path = true := by
  dsimp only [compile]
  rw [FlatTrie.lookup_freeze]
  simp only [List.mem_filterMap, PathTrie.ofList, PathTrie.mem_lookup_ofList_go,
    List.length_map, List.getElem_map, Nat.zero_add, List.getElem?_toArray]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl, hm⟩, hc⟩
    rw [List.getElem?_eq_getElem hj] at hc
    cases Option.some.inj hc
    exact ⟨List.getElem_mem hj, hm⟩
  · rintro ⟨hmem, hm⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨j, ⟨j, hj, rfl, hm⟩, by simp [List.getElem?_eq_getElem hj]⟩

private theorem orElse_eq_notFound_iff {α : Type} (x y : MatchResult α) :
    x.orElse y = .notFound ↔ x = .notFound ∧ y = .notFound := by
  cases x <;> cases y <;> simp [MatchResult.orElse]

private theorem foldOrElse_eq_notFound_iff {α : Type} (xs : List (MatchResult α)) :
    MatchResult.foldOrElse xs = .notFound ↔ ∀ x ∈ xs, x = .notFound := by
  induction xs with
  | nil => simp [MatchResult.foldOrElse]
  | cons x xs ih =>
    simp [MatchResult.foldOrElse, orElse_eq_notFound_iff, ih]

private theorem orElse_no_ok_iff {α : Type} (x y : MatchResult α) :
    (∀ v, x.orElse y ≠ .ok v) ↔ (∀ v, x ≠ .ok v) ∧ (∀ v, y ≠ .ok v) := by
  cases x <;> cases y <;> simp [MatchResult.orElse]

private theorem foldOrElse_no_ok_iff {α : Type} (xs : List (MatchResult α)) :
    (∀ v, MatchResult.foldOrElse xs ≠ .ok v) ↔ ∀ x ∈ xs, ∀ v, x ≠ .ok v := by
  induction xs with
  | nil => simp [MatchResult.foldOrElse]
  | cons x xs ih =>
    constructor
    · intro h
      have ⟨hx, hxs⟩ := (orElse_no_ok_iff x _).mp h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact ih.mp hxs y hy'
    · intro h
      exact (orElse_no_ok_iff x _).mpr
        ⟨h x List.mem_cons_self, ih.mpr fun y hy ↦ h y (List.mem_cons_of_mem _ hy)⟩

private theorem orElse_eq_ok_iff {α : Type} (x y : MatchResult α) (v : α) :
    x.orElse y = .ok v ↔ x = .ok v ∨ ((∀ w, x ≠ .ok w) ∧ y = .ok v) := by
  cases x <;> cases y <;> simp [MatchResult.orElse]

private theorem foldOrElse_eq_ok_imp_mem {α : Type} (xs : List (MatchResult α)) (v : α) :
    MatchResult.foldOrElse xs = .ok v → MatchResult.ok v ∈ xs := by
  induction xs with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    rcases (orElse_eq_ok_iff x _ v).mp h with rfl | ⟨_, hy⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hy)

private theorem mem_ok_imp_foldOrElse_eq_ok {α : Type} (xs : List (MatchResult α)) (v : α)
    (hmem : MatchResult.ok v ∈ xs) (huniq : ∀ w, MatchResult.ok w ∈ xs → w = v) :
    MatchResult.foldOrElse xs = .ok v := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rfl
    · have hih := ih hrest fun w hw ↦ huniq w (List.mem_cons_of_mem _ hw)
      cases x with
      | ok w => cases huniq w List.mem_cons_self; rfl
      | badRequest _ | methodNotAllowed _ | notFound =>
        simp [MatchResult.foldOrElse, MatchResult.orElse, hih]

private theorem orElse_exists_bad_iff {α : Type} (x y : MatchResult α) :
    (∃ d, x.orElse y = .badRequest d) ↔
      ((∀ v, x ≠ .ok v) ∧ (∀ v, y ≠ .ok v)) ∧
        ((∃ d, x = .badRequest d) ∨ ∃ d, y = .badRequest d) := by
  cases x <;> cases y <;> simp [MatchResult.orElse]

private theorem foldOrElse_exists_bad_iff {α : Type} (xs : List (MatchResult α)) :
    (∃ d, MatchResult.foldOrElse xs = .badRequest d) ↔
      (∀ v, MatchResult.ok v ∉ xs) ∧ ∃ d, MatchResult.badRequest d ∈ xs := by
  induction xs with
  | nil => simp [MatchResult.foldOrElse]
  | cons x xs ih =>
    simp only [MatchResult.foldOrElse, orElse_exists_bad_iff, foldOrElse_no_ok_iff, ih]
    constructor
    · rintro ⟨⟨hx, hxs⟩, ⟨d, rfl⟩ | ⟨_, d, hd⟩⟩
      · exact ⟨fun v hv ↦ by
          rcases List.mem_cons.mp hv with h | hv'
          · exact hx v h.symm
          · exact hxs _ hv' v rfl, d, List.mem_cons_self⟩
      · exact ⟨fun v hv ↦ by
          rcases List.mem_cons.mp hv with h | hv'
          · exact hx v h.symm
          · exact hxs _ hv' v rfl, d, List.mem_cons_of_mem _ hd⟩
    · rintro ⟨hno, d, hd⟩
      refine ⟨⟨fun v hx ↦ hno v (hx ▸ List.mem_cons_self),
        fun y hy v hy' ↦ hno v (List.mem_cons_of_mem _ (hy' ▸ hy))⟩, ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact Or.inl ⟨d, rfl⟩
      · exact Or.inr ⟨fun v hv ↦ hno v (List.mem_cons_of_mem _ hv), d, hd'⟩

private theorem orElse_mna_mem_iff {α : Type} (x y : MatchResult α) (m : Std.Http.Method) :
    (∃ ms, x.orElse y = .methodNotAllowed ms ∧ m ∈ ms) ↔
      (∀ v, x ≠ .ok v) ∧ (∀ v, y ≠ .ok v) ∧
      (∀ d, x ≠ .badRequest d) ∧ (∀ d, y ≠ .badRequest d) ∧
      ((∃ ms, x = .methodNotAllowed ms ∧ m ∈ ms) ∨
        ∃ ms, y = .methodNotAllowed ms ∧ m ∈ ms) := by
  cases x <;> cases y <;> simp [MatchResult.orElse]

private theorem foldOrElse_methodNotAllowed_iff {α : Type} (xs : List (MatchResult α))
    (m : Std.Http.Method) :
    (∃ ms, MatchResult.foldOrElse xs = .methodNotAllowed ms ∧ m ∈ ms) ↔
      (∀ v, MatchResult.ok v ∉ xs) ∧ (∀ d, MatchResult.badRequest d ∉ xs) ∧
      ∃ ms, MatchResult.methodNotAllowed ms ∈ xs ∧ m ∈ ms := by
  induction xs with
  | nil => simp [MatchResult.foldOrElse]
  | cons x xs ih =>
    have hnoB_iff : (∀ d, MatchResult.foldOrElse xs ≠ .badRequest d) ↔
        (∀ v, MatchResult.ok v ∉ xs) → ∀ d, MatchResult.badRequest d ∉ xs := by
      constructor
      · intro h hno d hd
        rcases (foldOrElse_exists_bad_iff xs).mpr ⟨hno, d, hd⟩ with ⟨d', hd'⟩
        exact h d' hd'
      · intro h d hd
        rcases (foldOrElse_exists_bad_iff xs).mp ⟨d, hd⟩ with ⟨hno, d', hd'⟩
        exact h hno d' hd'
    simp only [MatchResult.foldOrElse, orElse_mna_mem_iff, foldOrElse_no_ok_iff, ih]
    constructor
    · rintro ⟨hxO, hxsO, hxB, hxsB, hdisj⟩
      have hnoO : ∀ v, MatchResult.ok v ∉ x :: xs := fun v hv ↦ by
        rcases List.mem_cons.mp hv with h | hv'
        · exact hxO v h.symm
        · exact hxsO _ hv' v rfl
      have hnoOT : ∀ v, MatchResult.ok v ∉ xs := fun v hv ↦ hnoO v (List.mem_cons_of_mem _ hv)
      have hnoB : ∀ d, MatchResult.badRequest d ∉ x :: xs := fun d hd ↦ by
        rcases List.mem_cons.mp hd with h | hd'
        · exact hxB d h.symm
        · exact hnoB_iff.mp hxsB hnoOT d hd'
      rcases hdisj with ⟨ms, rfl, hm⟩ | ⟨_, _, ms, hms, hm⟩
      · exact ⟨hnoO, hnoB, ms, List.mem_cons_self, hm⟩
      · exact ⟨hnoO, hnoB, ms, List.mem_cons_of_mem _ hms, hm⟩
    · rintro ⟨hnoO, hnoB, ms, hms, hm⟩
      have hnoOT : ∀ v, MatchResult.ok v ∉ xs := fun v hv ↦ hnoO v (List.mem_cons_of_mem _ hv)
      have hnoBT : ∀ d, MatchResult.badRequest d ∉ xs :=
        fun d hd ↦ hnoB d (List.mem_cons_of_mem _ hd)
      refine ⟨fun v hx ↦ hnoO v (hx ▸ List.mem_cons_self),
        fun y hy v hy' ↦ hnoO v (List.mem_cons_of_mem _ (hy' ▸ hy)),
        fun d hx ↦ hnoB d (hx ▸ List.mem_cons_self),
        hnoB_iff.mpr fun _ ↦ hnoBT, ?_⟩
      rcases List.mem_cons.mp hms with rfl | hms'
      · exact Or.inl ⟨ms, rfl, hm⟩
      · exact Or.inr ⟨hnoOT, hnoBT, ms, hms', hm⟩

private theorem pairwise_disjoint_getElem {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (s : S_in) : ∀ (xs : List (CompiledRoute api)),
      ((xs.map (·.mounted)).filter (·.isActive s) |>.map RoutePattern.ofMounted).Pairwise
        (fun a b ↦ RoutePattern.disjoint a b) →
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
        xs[i].mounted.isActive s = true → xs[j].mounted.isActive s = true →
        RoutePattern.disjoint (RoutePattern.ofMounted xs[i].mounted)
          (RoutePattern.ofMounted xs[j].mounted) = true
  | [], _, _, _, hi, _, _, _, _ => by cases hi
  | x :: rest, hp, 0, 0, _, _, hne, _, _ => absurd rfl hne
  | x :: rest, hp, 0, j' + 1, _, hj, _, hai, haj => by
    have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
    have hai' : x.mounted.isActive s = true := hai
    simp only [List.map_cons, List.filter_cons, hai', ↓reduceIte, List.pairwise_cons] at hp
    exact hp.1 _ (List.mem_map.mpr ⟨rest[j']'hj' |>.mounted,
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨rest[j']'hj', List.getElem_mem hj', rfl⟩, haj⟩, rfl⟩)
  | x :: rest, hp, i' + 1, 0, hi, _, _, hai, haj => by
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have haj' : x.mounted.isActive s = true := haj
    simp only [List.map_cons, List.filter_cons, haj', ↓reduceIte, List.pairwise_cons] at hp
    have hd := hp.1 _ (List.mem_map.mpr ⟨rest[i']'hi' |>.mounted,
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨rest[i']'hi', List.getElem_mem hi', rfl⟩, hai⟩, rfl⟩)
    exact (RoutePattern.disjoint_symm _ _).symm ▸ hd
  | x :: rest, hp, i' + 1, j' + 1, hi, hj, hne, hai, haj => by
    have hp' : ((rest.map (·.mounted)).filter (·.isActive s) |>.map
        RoutePattern.ofMounted).Pairwise (fun a b ↦ RoutePattern.disjoint a b) := by
      cases hxa : x.mounted.isActive s <;>
        simp only [List.map_cons, List.filter_cons, hxa, ↓reduceIte,
          Bool.false_eq_true, List.pairwise_cons] at hp
      · exact hp
      · exact hp.2
    exact pairwise_disjoint_getElem s rest hp' i' j'
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega) hai haj

/-- Under `api.WellFormedAt s = true`, `RouteTrie` matching accepts the exact same typed
requests as `ApiSpec.matchRequestAt`. -/
theorem matchRequestAt_compile_ok_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (hwf : api.WellFormedAt s = true)
    (req : HttpRequest HttpBody) (v : api.toTransitionSpec.Req s) :
    (compile api).matchRequestAt s req = .ok v ↔ api.matchRequestAt s req = .ok v := by
  rw [matchRequestAt, matchCandidates_eq_foldOrElse, api_matchRequestAt_eq_foldOrElse]
  have hmem_ok : ∀ w,
      MatchResult.ok w ∈ (((compile api).trie.lookup req.path).filterMap
        ((compile api).routes[·]?)).map (·.matchAt s req) ↔
      MatchResult.ok w ∈ api.compiledRoutes.map (·.matchAt s req) := fun w ↦ by
    simp only [List.mem_map, mem_candidates_iff]
    exact ⟨fun ⟨c, ⟨hc, _⟩, hok⟩ ↦ ⟨c, hc, hok⟩,
      fun ⟨c, hc, hok⟩ ↦ ⟨c, ⟨hc, (compiledRoute_ok_props hc s req w hok).2.2⟩, hok⟩⟩
  have huniq : ∀ w₁ w₂,
      MatchResult.ok w₁ ∈ api.compiledRoutes.map (·.matchAt s req) →
      MatchResult.ok w₂ ∈ api.compiledRoutes.map (·.matchAt s req) → w₁ = w₂ := by
    intro w₁ w₂ h1 h2
    simp only [List.mem_map] at h1 h2
    rcases h1 with ⟨c₁, hc₁, hok₁⟩; rcases h2 with ⟨c₂, hc₂, hok₂⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
    by_cases hij : i = j
    · subst hij; exact MatchResult.ok.inj (hok₁.symm.trans hok₂)
    · obtain ⟨ha₁, hm₁, hp₁⟩ := compiledRoute_ok_props (List.getElem_mem hi) s req w₁ hok₁
      obtain ⟨ha₂, hm₂, hp₂⟩ := compiledRoute_ok_props (List.getElem_mem hj) s req w₂ hok₂
      have hpw : ((api.compiledRoutes.map (·.mounted)).filter (·.isActive s) |>.map
          RoutePattern.ofMounted).Pairwise (fun a b ↦ RoutePattern.disjoint a b) := by
        simp only [ApiSpec.WellFormedAt, ApiSpec.endpointsWF, ApiSpec.activeEndpoints,
          Bool.and_eq_true] at hwf
        rw [ApiSpec.map_mounted_compiledRoutes]
        exact of_decide_eq_true hwf.2
      have hdisj := pairwise_disjoint_getElem s api.compiledRoutes hpw i j hi hj hij ha₁ ha₂
      simp only [RoutePattern.disjoint, RoutePattern.ofMounted, MountedEndpoint.routePattern,
        Bool.or_eq_true] at hdisj
      rcases hdisj with hmne | hpd
      · exact absurd (hm₁.symm.trans hm₂) (of_decide_eq_true hmne)
      · dsimp only [CompiledRoute.pathPattern] at hp₁ hp₂
        exact absurd hp₂ (by rw [PathPattern.not_matches_of_disjoint hpd hp₁]; decide)
  constructor
  · intro h
    have hmem := (hmem_ok v).mp (foldOrElse_eq_ok_imp_mem _ v h)
    exact mem_ok_imp_foldOrElse_eq_ok _ v hmem fun w hw ↦ huniq w v hw hmem
  · intro h
    have hmem := foldOrElse_eq_ok_imp_mem _ v h
    have hmemT := (hmem_ok v).mpr hmem
    exact mem_ok_imp_foldOrElse_eq_ok _ v hmemT fun w hw ↦ huniq w v ((hmem_ok w).mp hw) hmem

/-- `RouteTrie` and linear matching agree unconditionally on `404 Not Found`. -/
theorem matchRequestAt_compile_notFound_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody) :
    (compile api).matchRequestAt s req = .notFound ↔ api.matchRequestAt s req = .notFound := by
  rw [matchRequestAt, matchCandidates_eq_foldOrElse, api_matchRequestAt_eq_foldOrElse,
    foldOrElse_eq_notFound_iff, foldOrElse_eq_notFound_iff]
  simp only [List.mem_map, mem_candidates_iff]
  constructor
  · intro h _ hmem
    rcases hmem with ⟨c, hc, rfl⟩
    cases hm : PathPattern.matchesPath c.pathPattern req.path
    · exact compiledRoute_notFound_of_not_matches hc s req hm
    · exact h _ ⟨c, ⟨hc, hm⟩, rfl⟩
  · intro h _ hmem
    rcases hmem with ⟨c, ⟨hc, _⟩, rfl⟩
    exact h _ ⟨c, hc, rfl⟩

/-- `RouteTrie` and linear matching agree unconditionally on `400 Bad Request`. -/
theorem matchRequestAt_compile_badRequest_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody) :
    (∃ d, (compile api).matchRequestAt s req = .badRequest d) ↔
      ∃ d, api.matchRequestAt s req = .badRequest d := by
  rw [matchRequestAt, matchCandidates_eq_foldOrElse, api_matchRequestAt_eq_foldOrElse,
    foldOrElse_exists_bad_iff, foldOrElse_exists_bad_iff]
  have hnon : ∀ (r : MatchResult (api.toTransitionSpec.Req s)),
      r ≠ .notFound → ∀ c ∈ api.compiledRoutes, c.matchAt s req = r →
      PathPattern.matchesPath c.pathPattern req.path = true :=
    fun _ hne _ hc heq ↦ (compiledRoute_match_props hc s req (heq.symm ▸ hne)).2
  simp only [List.mem_map, mem_candidates_iff]
  constructor <;> rintro ⟨hno, d, c, hcm, hd⟩
  · exact ⟨fun v ⟨c2, hc2, hok⟩ ↦ hno v ⟨c2, ⟨hc2, hnon (.ok v) (by simp) c2 hc2 hok⟩, hok⟩,
      d, c, hcm.1, hd⟩
  · exact ⟨fun v ⟨c2, hcm2, hok⟩ ↦ hno v ⟨c2, hcm2.1, hok⟩,
      d, c, ⟨hcm, hnon (.badRequest d) (by simp) c hcm hd⟩, hd⟩

/-- `RouteTrie` and linear matching agree unconditionally on the `405 Allow` method set. -/
theorem matchRequestAt_compile_methodNotAllowed_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody) (m : Std.Http.Method) :
    (∃ ms, (compile api).matchRequestAt s req = .methodNotAllowed ms ∧ m ∈ ms) ↔
      ∃ ms, api.matchRequestAt s req = .methodNotAllowed ms ∧ m ∈ ms := by
  rw [matchRequestAt, matchCandidates_eq_foldOrElse, api_matchRequestAt_eq_foldOrElse,
    foldOrElse_methodNotAllowed_iff, foldOrElse_methodNotAllowed_iff]
  have hnon : ∀ (r : MatchResult (api.toTransitionSpec.Req s)),
      r ≠ .notFound → ∀ c ∈ api.compiledRoutes, c.matchAt s req = r →
      PathPattern.matchesPath c.pathPattern req.path = true :=
    fun _ hne _ hc heq ↦ (compiledRoute_match_props hc s req (heq.symm ▸ hne)).2
  simp only [List.mem_map, mem_candidates_iff]
  constructor <;> rintro ⟨hnoO, hnoB, ms, ⟨c, hcm, hms⟩, hm⟩
  · exact ⟨fun v ⟨c2, hc2, hok⟩ ↦ hnoO v ⟨c2, ⟨hc2, hnon (.ok v) (by simp) c2 hc2 hok⟩, hok⟩,
      fun d ⟨c2, hc2, hb⟩ ↦ hnoB d ⟨c2, ⟨hc2, hnon (.badRequest d) (by simp) c2 hc2 hb⟩, hb⟩,
      ms, ⟨c, hcm.1, hms⟩, hm⟩
  · exact ⟨fun v ⟨c2, hcm2, hok⟩ ↦ hnoO v ⟨c2, hcm2.1, hok⟩,
      fun d ⟨c2, hcm2, hb⟩ ↦ hnoB d ⟨c2, hcm2.1, hb⟩,
      ms, ⟨c, ⟨hcm, hnon (.methodNotAllowed ms) (by simp) c hcm hms⟩, hms⟩, hm⟩

/-- Round-trip matching theorem for a compiled `RouteTrie`. -/
theorem matchRequestAt_compile_encodeRequestAt {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (hl : api.Lawful) (s : S_in) (hwf : api.WellFormedAt s = true)
    (req : api.toTransitionSpec.Req s) :
    (compile api).matchRequestAt s (api.encodeRequestAt s req) = .ok req :=
  (matchRequestAt_compile_ok_iff api s hwf _ req).mpr
    (ApiSpec.matchRequestAt_encodeRequestAt api hl s hwf req)

/-- Inspect whether `req` matches any route in a compiled `RouteTrie`, ignoring state optics.
On `.methodNotAllowed`, allowed methods are returned in trie traversal order (set-equivalent to
`ApiSpec.routeHintIgnoringGuards`). -/
def routeHintIgnoringGuards {S_in S_out : Type} {api : ApiSpec S_in S_out}
    (rt : RouteTrie api) (req : HttpRequest HttpBody) : ApiSpec.RouteHint :=
  let cands := (rt.trie.lookup req.path).filterMap (rt.routes[·]?)
  if cands.isEmpty then .notFound
  else if cands.any fun c ↦ decide (c.mounted.method = req.method) then .matched
  else .methodNotAllowed ((cands.map (·.mounted.method)).eraseDupsBy fun a b ↦ decide (a = b))

private theorem mem_cands_mounted_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (req : HttpRequest HttpBody) (ep : MountedEndpoint S_in S_out) :
    let rt := compile api
    ep ∈ ((rt.trie.lookup req.path).filterMap (rt.routes[·]?)).map (·.mounted) ↔
      ep ∈ api.endpoints.filter
        (fun m ↦ PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path) := by
  simp only [List.mem_map, mem_candidates_iff, List.mem_filter,
    ← ApiSpec.map_mounted_compiledRoutes api, CompiledRoute.pathPattern]
  exact ⟨fun ⟨c, ⟨hc, hp⟩, heq⟩ ↦ ⟨⟨c, hc, heq⟩, heq ▸ hp⟩,
    fun ⟨⟨c, hc, heq⟩, hp⟩ ↦ ⟨c, ⟨hc, heq ▸ hp⟩, heq⟩⟩

private theorem routeHint_cands_empty_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (req : HttpRequest HttpBody) :
    (((compile api).trie.lookup req.path).filterMap ((compile api).routes[·]?)).isEmpty =
      (api.endpoints.filter
        (fun m ↦ PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path)).isEmpty := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff,
    List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  have h := mem_cands_mounted_iff api req
  constructor
  · intro hc ep hep
    obtain ⟨c, hcm, _⟩ := List.mem_map.mp ((h ep).mpr hep)
    exact hc c hcm
  · intro hp c hc
    exact hp c.mounted ((h c.mounted).mp (List.mem_map_of_mem hc))

private theorem routeHint_cands_any_method_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (req : HttpRequest HttpBody) :
    (((compile api).trie.lookup req.path).filterMap ((compile api).routes[·]?)).any
        (fun c ↦ decide (c.mounted.method = req.method)) =
      (api.endpoints.filter
        (fun m ↦ PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path)).any
        (fun m ↦ decide (m.method = req.method)) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hm⟩
    exact ⟨c.mounted, (mem_cands_mounted_iff api req c.mounted).mp (List.mem_map_of_mem hc), hm⟩
  · rintro ⟨ep, hep, hm⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((mem_cands_mounted_iff api req ep).mpr hep)
    exact ⟨c, hc, hm⟩

/-- `RouteTrie.routeHintIgnoringGuards` agrees with `ApiSpec.routeHintIgnoringGuards` on
`.notFound`. -/
theorem routeHintIgnoringGuards_compile_notFound_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (req : HttpRequest HttpBody) :
    (compile api).routeHintIgnoringGuards req = .notFound ↔
      api.routeHintIgnoringGuards req = .notFound := by
  dsimp only [routeHintIgnoringGuards, ApiSpec.routeHintIgnoringGuards]
  rw [routeHint_cands_empty_iff api req]
  by_cases he : (api.endpoints.filter
      (fun m ↦ PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path)).isEmpty = true
  · simp [he]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> simp

/-- `RouteTrie.routeHintIgnoringGuards` agrees with `ApiSpec.routeHintIgnoringGuards` on
`.matched`. -/
theorem routeHintIgnoringGuards_compile_matched_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (req : HttpRequest HttpBody) :
    (compile api).routeHintIgnoringGuards req = .matched ↔
      api.routeHintIgnoringGuards req = .matched := by
  dsimp only [routeHintIgnoringGuards, ApiSpec.routeHintIgnoringGuards]
  rw [routeHint_cands_empty_iff api req, routeHint_cands_any_method_iff api req]
  by_cases he : (api.endpoints.filter
      (fun m ↦ PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path)).isEmpty = true
  · simp [he]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    by_cases ha : (api.endpoints.filter
        (fun m ↦ PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path)).any
        (fun m ↦ decide (m.method = req.method)) = true <;> simp [ha]

private theorem mem_eraseDupsBy_loop_decide {α : Type} [DecidableEq α] (a : α) :
    ∀ (l acc : List α),
      a ∈ List.eraseDupsBy.loop (fun x y ↦ decide (x = y)) l acc ↔ a ∈ l ∨ a ∈ acc
  | [], acc => by simp [List.eraseDupsBy.loop]
  | x :: xs, acc => by
    simp only [List.eraseDupsBy.loop]
    split
    · rename_i hmem
      have hx : x ∈ acc := by simpa using hmem
      rw [mem_eraseDupsBy_loop_decide a xs acc]
      constructor
      · rintro (h | h) <;> [exact Or.inl (List.mem_cons_of_mem _ h); exact Or.inr h]
      · rintro (h | h)
        · rcases List.mem_cons.mp h with rfl | h' <;> [exact Or.inr hx; exact Or.inl h']
        · exact Or.inr h
    · rw [mem_eraseDupsBy_loop_decide a xs (x :: acc)]; simp; tauto

private theorem mem_eraseDupsBy_decide {α : Type} [DecidableEq α] (a : α) (l : List α) :
    a ∈ l.eraseDupsBy (fun x y ↦ decide (x = y)) ↔ a ∈ l := by
  simpa [List.eraseDupsBy] using mem_eraseDupsBy_loop_decide a l []

/-- `RouteTrie.routeHintIgnoringGuards` agrees with `ApiSpec.routeHintIgnoringGuards` on the
`Allow` method set of `.methodNotAllowed`. -/
theorem routeHintIgnoringGuards_compile_methodNotAllowed_iff {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (req : HttpRequest HttpBody) (m : Std.Http.Method) :
    (∃ ms, (compile api).routeHintIgnoringGuards req = .methodNotAllowed ms ∧ m ∈ ms) ↔
      ∃ ms, api.routeHintIgnoringGuards req = .methodNotAllowed ms ∧ m ∈ ms := by
  dsimp only [routeHintIgnoringGuards, ApiSpec.routeHintIgnoringGuards]
  rw [routeHint_cands_empty_iff api req, routeHint_cands_any_method_iff api req]
  by_cases he : (api.endpoints.filter
      (fun m ↦ PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path)).isEmpty = true
  · simp [he]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    by_cases ha : (api.endpoints.filter
        (fun m ↦ PathPattern.matchesPath (RequestSpec.pathPattern m.parts) req.path)).any
        (fun m ↦ decide (m.method = req.method)) = true
    · simp [ha]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, ApiSpec.RouteHint.methodNotAllowed.injEq,
        exists_eq_left', mem_eraseDupsBy_decide, List.mem_map]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c.mounted,
          (mem_cands_mounted_iff api req c.mounted).mp (List.mem_map_of_mem hc), rfl⟩
      · rintro ⟨ep, hep, rfl⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((mem_cands_mounted_iff api req ep).mpr hep)
        exact ⟨c, hc, rfl⟩

/-- Any `.ok` match from a compiled `RouteTrie` witnesses an active matching endpoint in
`api.endpoints` (without requiring `WellFormedAt`). -/
theorem matchRequestAt_compile_ok_witness {S_in S_out : Type}
    (api : ApiSpec S_in S_out) (s : S_in) (req : HttpRequest HttpBody)
    (v : api.toTransitionSpec.Req s)
    (hmatch : (compile api).matchRequestAt s req = .ok v) :
    ∃ ep ∈ api.endpoints, ep.isActive s = true ∧ ep.method = req.method ∧
      PathPattern.matchesPath (RequestSpec.pathPattern ep.parts) req.path = true := by
  rw [matchRequestAt, matchCandidates_eq_foldOrElse] at hmatch
  obtain ⟨c, hcand, hok⟩ := List.mem_map.mp (foldOrElse_eq_ok_imp_mem _ v hmatch)
  have hc := ((mem_candidates_iff api req.path c).mp hcand).1
  obtain ⟨ha, hm, hp⟩ := compiledRoute_ok_props hc s req v hok
  have hep : c.mounted ∈ api.endpoints := by
    rw [← ApiSpec.map_mounted_compiledRoutes api]
    exact List.mem_map_of_mem hc
  exact ⟨c.mounted, hep, ha, hm.symm, hp⟩

end RouteTrie

end PolyFunServer.Api
