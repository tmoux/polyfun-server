module

public import Std.Data.HashMap.Lemmas
public import PolyFunServer.Api.Soundness.Route

/-!
# Compiled `Type 0` prefix-trie HTTP router (`RouteTrie`)

Compiles any `ApiSpec S_in S_out` into an array of state-independent `CompiledRoute`s indexed by
a single flat `Type 0` prefix trie (`FlatTrie`: `Array TrieNode` with O(1) `Std.HashMap String Nat`
literal edges), built directly in one pass via `FlatTrie.ofPatterns`. A direct permutation proof
implies trie lookup returns the exact declaration-ordered subsequence of matching routes after
sorting (`lookupSorted`), yielding unconditional equality with `ApiSpec.matchRequestAt` and
`ApiSpec.routeHintIgnoringGuards`.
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

/-! ## Single-structure arena trie (`FlatTrie`) with O(1) `Std.HashMap` literal edges -/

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

/-- Array-backed prefix trie with O(1) per-segment literal dispatch. -/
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

/-- Every child node index stored inside `nodes` lies strictly below `nodes.size`. -/
def ArenaClosed (nodes : Array TrieNode) : Prop :=
  ∀ (i : Nat) (nd : TrieNode), nodes[i]? = some nd →
    (∀ (c : Nat), nd.capture = some c → c < nodes.size) ∧
    (∀ (seg : String) (c : Nat), nd.literals[seg]? = some c → c < nodes.size)

private theorem ArrayExtends.trans {a b c : Array TrieNode}
    (h1 : ArrayExtends a b) (h2 : ArrayExtends b c) : ArrayExtends a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi ↦ (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

private theorem ArrayExtends.push (a : Array TrieNode) (nd : TrieNode) :
    ArrayExtends a (a.push nd) :=
  ⟨by simp [Array.size_push], fun _ hi ↦ by simp [Array.getElem?_push_lt hi]⟩

private theorem ArenaClosed.push {a : Array TrieNode} (hc : ArenaClosed a) (nd : TrieNode)
    (hcap : ∀ (c : Nat), nd.capture = some c → c < a.size)
    (hlit : ∀ (seg : String) (c : Nat), nd.literals[seg]? = some c → c < a.size) :
    ArenaClosed (a.push nd) := fun i n hi ↦ by
  by_cases hlt : i < a.size
  · have ha : a[i]? = some n := by
      rw [Array.getElem?_eq_getElem hlt]; rwa [Array.getElem?_push_lt hlt] at hi
    have ⟨hc', hl'⟩ := hc i n ha
    exact ⟨fun c h ↦ by simp only [Array.size_push]; exact Nat.lt_succ_of_lt (hc' c h),
           fun s c h ↦ by simp only [Array.size_push]; exact Nat.lt_succ_of_lt (hl' s c h)⟩
  · have heq : i = a.size := by have := (Array.getElem?_eq_some_iff.mp hi).1; simp at this; omega
    subst heq
    have hnd : n = nd := by simpa using hi.symm
    subst hnd
    exact ⟨fun c h ↦ by simpa [Array.size_push] using Nat.lt_succ_of_lt (hcap c h),
           fun s c h ↦ by simpa [Array.size_push] using Nat.lt_succ_of_lt (hlit s c h)⟩

private theorem lookupAt_mono {a b : Array TrieNode} (hab : ArrayExtends a b)
    (hclosed : ArenaClosed a) :
    ∀ (segs : List String) (id : Nat), id < a.size →
      lookupAt b id segs = lookupAt a id segs
  | [], id, hid => by simp [lookupAt, hab.2 id hid]
  | seg :: rest, id, hid => by
    simp only [lookupAt, hab.2 id hid]
    cases hn : a[id]? with
    | none => rfl
    | some nd =>
      have ⟨hc, hl⟩ := hclosed id nd hn
      have hL : (match nd.literals[seg]? with | some c => lookupAt b c rest | none => []) =
          (match nd.literals[seg]? with | some c => lookupAt a c rest | none => []) := by
        cases hlm : nd.literals[seg]? with
        | none => rfl
        | some c => exact lookupAt_mono hab hclosed rest c (hl seg c hlm)
      have hC : (match nd.capture with | some c => lookupAt b c rest | none => []) =
          (match nd.capture with | some c => lookupAt a c rest | none => []) := by
        cases hcm : nd.capture with
        | none => rfl
        | some c => exact lookupAt_mono hab hclosed rest c (hc c hcm)
      simp [hL, hC]

/-- Filter `(idx, pat)` pairs to those matching `segs`, extracting `idx`. -/
private def filterMatches (entries : List (Nat × List PathSeg)) (segs : List String) : List Nat :=
  entries.filterMap fun (idx, pat) ↦ if PathPattern.matchesPath pat segs then some idx else none

/-- Route indices matching the empty path at the current node. -/
def exactEntries (entries : List (Nat × List PathSeg)) : List Nat :=
  entries.filterMap fun | (i, []) => some i | _ => none

/-- Route indices matching a trailing `.captureAll` at the current node. -/
def catchAllEntries (entries : List (Nat × List PathSeg)) : List Nat :=
  entries.filterMap fun | (i, [.captureAll _]) => some i | _ => none

/-- Leading single-segment `.capture` entries stripped of one segment. -/
def capEntries (entries : List (Nat × List PathSeg)) : List (Nat × List PathSeg) :=
  entries.filterMap fun | (i, .capture _ :: r) => some (i, r) | _ => none

/-- Leading `.lit` entries matching `seg`, stripped of one segment. -/
private def litEntries (seg : String) (entries : List (Nat × List PathSeg)) :
    List (Nat × List PathSeg) :=
  entries.filterMap fun | (i, .lit s :: r) => if s == seg then some (i, r) else none | _ => none

/-- Insert `(idx, rest)` into an association list of literal edge buckets. -/
def insertLitGroup (seg : String) (item : Nat × List PathSeg) :
    List (String × List (Nat × List PathSeg)) → List (String × List (Nat × List PathSeg))
  | [] => [(seg, [item])]
  | (k, xs) :: more =>
    if k == seg then (k, item :: xs) :: more else (k, xs) :: insertLitGroup seg item more

/-- Partition all leading `.lit seg :: rest` entries by segment name. -/
def groupLiterals : List (Nat × List PathSeg) → List (String × List (Nat × List PathSeg))
  | [] => []
  | (idx, .lit seg :: rest) :: more => insertLitGroup seg (idx, rest) (groupLiterals more)
  | _ :: more => groupLiterals more

/-- Index `pats` starting at `start` as `(idx, pat)` pairs. -/
def indexFrom (start : Nat) : List (List PathSeg) → List (Nat × List PathSeg)
  | [] => []
  | p :: ps => (start, p) :: indexFrom (start + 1) ps

/-- Build a `FlatTrie` arena directly in one pass from fuel-bounded `(idx, pat)` entries. -/
def ofPatternsAux (fuel : Nat) (entries : List (Nat × List PathSeg))
    (acc : Array TrieNode) : Nat × Array TrieNode :=
  match fuel with
  | 0 => (acc.size, acc.push {})
  | f + 1 =>
    let capEs := capEntries entries
    let (cap?, acc1) := if capEs.isEmpty then (none, acc)
      else let (cid, a') := ofPatternsAux f capEs acc; (some cid, a')
    let (litMap, acc2) := buildLitMap f (groupLiterals entries) acc1
    let nd : TrieNode :=
      { exact := exactEntries entries, catchAll := catchAllEntries entries
        capture := cap?, literals := litMap }
    (acc2.size, acc2.push nd)
where
  /-- Build literal-edge `Std.HashMap String Nat` and append child nodes to `acc`. -/
  buildLitMap (f : Nat) : List (String × List (Nat × List PathSeg)) →
      Array TrieNode → Std.HashMap String Nat × Array TrieNode
    | [], acc => ({}, acc)
    | (k, es) :: rest, acc =>
      let (mp1, acc1) := buildLitMap f rest acc
      let (cid, acc2) := ofPatternsAux f es acc1
      (mp1.insert k cid, acc2)

/-- Build a `FlatTrie` directly from a list of route static path patterns. -/
def ofPatterns (pats : List (List PathSeg)) : FlatTrie :=
  let maxLen := pats.foldl (fun acc p ↦ max acc p.length) 0
  let (root, nodes) := ofPatternsAux (maxLen + 1) (indexFrom 0 pats) #[]
  { nodes, root }

private theorem find_insertLitGroup (seg target : String) (item : Nat × List PathSeg) :
    ∀ (gs : List (String × List (Nat × List PathSeg))),
      (((insertLitGroup seg item gs).find? (·.1 == target)).map Prod.snd).getD [] =
        if seg = target then item :: ((gs.find? (·.1 == target)).map Prod.snd).getD []
        else ((gs.find? (·.1 == target)).map Prod.snd).getD []
  | [] => by by_cases h : seg = target <;> simp [insertLitGroup, h, beq_false_of_ne]
  | (k, xs) :: rest => by
    unfold insertLitGroup
    by_cases hk : (k == seg) = true
    · have hkeq : k = seg := eq_of_beq hk
      by_cases hst : seg = target <;> simp [hkeq, hst, beq_false_of_ne]
    · by_cases hkt : (k == target) = true
      · simp [hk, hkt, show seg ≠ target from fun h ↦ hk (h ▸ hkt)]
      · simp [hk, hkt, find_insertLitGroup seg target item rest]

private theorem groupLiterals_lookup_eq (entries : List (Nat × List PathSeg)) (seg : String) :
    (((groupLiterals entries).find? (·.1 == seg)).map Prod.snd).getD [] =
      litEntries seg entries := by
  induction entries with
  | nil => rfl
  | cons e more ih =>
    rcases e with ⟨i, pat⟩
    rcases pat with _ | ⟨p, r⟩
    · simpa [groupLiterals, litEntries] using ih
    · cases p with
      | capture _ | captureAll _ => simpa [groupLiterals, litEntries] using ih
      | lit s =>
        simp only [groupLiterals, litEntries, find_insertLitGroup, List.filterMap_cons] at ih ⊢
        rw [ih]
        by_cases hs : s = seg <;> simp [hs, beq_false_of_ne]

private theorem groupLiterals_len_lt (entries : List (Nat × List PathSeg)) (f : Nat)
    (hf : ∀ e ∈ entries, e.2.length < f + 1) :
    ∀ g ∈ groupLiterals entries, ∀ e ∈ g.2, e.2.length < f := by
  induction entries with
  | nil => intro g hg; cases hg
  | cons hd tl ih =>
    have htl := ih fun e he ↦ hf e (List.mem_cons_of_mem _ he)
    have hhd : hd.2.length < f + 1 := hf hd List.mem_cons_self
    rcases hd with ⟨i, pat⟩
    rcases pat with _ | ⟨p, r⟩
    · exact htl
    · cases p with
      | capture _ | captureAll _ => exact htl
      | lit s =>
        have hr : r.length < f := by simpa using hhd
        have hmem : ∀ (gs : List (String × List (Nat × List PathSeg))),
            (∀ g ∈ gs, ∀ e ∈ g.2, e.2.length < f) →
            ∀ g ∈ insertLitGroup s (i, r) gs, ∀ e ∈ g.2, e.2.length < f := fun gs hgs ↦ by
          induction gs with
          | nil =>
            intro g hg e he; simp only [insertLitGroup, List.mem_singleton] at hg; subst hg
            simp only [List.mem_singleton] at he; subst he; exact hr
          | cons kv rest ihr =>
            intro g hg e he; unfold insertLitGroup at hg
            by_cases hk : (kv.1 == s) = true
            · simp only [hk, ↓reduceIte, List.mem_cons] at hg
              rcases hg with rfl | hgr
              · rcases List.mem_cons.mp he with rfl | hre
                · exact hr
                · exact hgs kv List.mem_cons_self e hre
              · exact hgs g (List.mem_cons_of_mem _ hgr) e he
            · simp only [hk, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hg
              rcases hg with rfl | hgr
              · exact hgs kv List.mem_cons_self e he
              · exact ihr (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) g hgr e he
        exact hmem (groupLiterals tl) htl

private theorem filterMatches_nil (entries : List (Nat × List PathSeg)) :
    (exactEntries entries ++ catchAllEntries entries).Perm (filterMatches entries []) := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨i, pat⟩
    rcases pat with _ | ⟨seg, tl⟩
    · simpa [exactEntries, catchAllEntries, filterMatches, PathPattern.matchesPath] using
        List.Perm.cons i ih
    · cases seg with
      | lit _ | capture _ =>
        simpa [exactEntries, catchAllEntries, filterMatches, PathPattern.matchesPath] using ih
      | captureAll _ =>
        cases tl with
        | nil =>
          simp only [exactEntries, catchAllEntries, filterMatches, List.filterMap_cons,
            PathPattern.matchesPath, ↓reduceIte]
          exact List.perm_middle.trans (List.Perm.cons i ih)
        | cons _ _ =>
          simpa [exactEntries, catchAllEntries, filterMatches, PathPattern.matchesPath] using ih

private theorem filterMatches_cons (entries : List (Nat × List PathSeg))
    (seg : String) (rest : List String) :
    (filterMatches (litEntries seg entries) rest ++ filterMatches (capEntries entries) rest ++
      catchAllEntries entries).Perm (filterMatches entries (seg :: rest)) := by
  induction entries with
  | nil => rfl
  | cons e more ih =>
    rcases e with ⟨i, pat⟩
    rcases pat with _ | ⟨p, ps⟩
    · simpa [litEntries, capEntries, catchAllEntries, filterMatches, PathPattern.matchesPath]
        using ih
    · cases p with
      | lit s =>
        simp only [litEntries, capEntries, catchAllEntries, filterMatches, List.filterMap_cons,
          PathPattern.matchesPath] at ih ⊢
        by_cases hs : (s == seg) = true
        · simp only [hs, ↓reduceIte, Bool.true_and]
          by_cases hm : PathPattern.matchesPath ps rest = true
          · simpa [hm] using List.Perm.cons i ih
          · simpa [Bool.eq_false_iff.mpr hm] using ih
        · simpa [Bool.eq_false_iff.mpr hs] using ih
      | capture _ =>
        simp only [litEntries, capEntries, catchAllEntries, filterMatches, List.filterMap_cons,
          PathPattern.matchesPath] at ih ⊢
        by_cases hm : PathPattern.matchesPath ps rest = true
        · simp only [hm, ↓reduceIte, List.append_assoc, List.cons_append]
          exact List.perm_middle.trans (List.Perm.cons i (by simpa [List.append_assoc] using ih))
        · simpa [Bool.eq_false_iff.mpr hm] using ih
      | captureAll _ =>
        cases ps with
        | nil =>
          simp only [litEntries, capEntries, catchAllEntries, filterMatches, List.filterMap_cons,
            PathPattern.matchesPath, ↓reduceIte] at ih ⊢
          exact List.perm_middle.trans (List.Perm.cons i ih)
        | cons _ _ =>
          simpa [litEntries, capEntries, catchAllEntries, filterMatches, PathPattern.matchesPath]
            using ih

private abbrev LitMapSpec (nodes : Array TrieNode)
    (gs : List (String × List (Nat × List PathSeg))) (mp : Std.HashMap String Nat) : Prop :=
  ∀ seg,
    (match mp[seg]? with
     | none => (((gs.find? (·.1 == seg)).map Prod.snd).getD []) = []
     | some cid => cid < nodes.size ∧ ∀ rest,
       (lookupAt nodes cid rest).Perm
         (filterMatches (((gs.find? (·.1 == seg)).map Prod.snd).getD []) rest))

private theorem buildNode_spec (entries : List (Nat × List PathSeg))
    (acc acc1 acc2 : Array TrieNode) (cap? : Option Nat) (litMap : Std.HashMap String Nat)
    (hExt1 : ArrayExtends acc acc1) (hCl1 : ArenaClosed acc1)
    (hCap : match cap? with
      | none => capEntries entries = []
      | some cid => cid < acc1.size ∧ ∀ rest,
        (lookupAt acc1 cid rest).Perm (filterMatches (capEntries entries) rest))
    (hExt2 : ArrayExtends acc1 acc2) (hCl2 : ArenaClosed acc2)
    (hLits : LitMapSpec acc2 (groupLiterals entries) litMap) :
    let nd : TrieNode := { exact := exactEntries entries, catchAll := catchAllEntries entries
                           capture := cap?, literals := litMap }
    ArrayExtends acc (acc2.push nd) ∧ ArenaClosed (acc2.push nd) ∧ acc2.size < (acc2.push nd).size ∧
    ∀ segs, (lookupAt (acc2.push nd) acc2.size segs).Perm (filterMatches entries segs) := by
  dsimp only
  set nd : TrieNode := { exact := exactEntries entries, catchAll := catchAllEntries entries
                         capture := cap?, literals := litMap }
  have hPush : ArrayExtends acc2 (acc2.push nd) := ArrayExtends.push acc2 nd
  have hCl : ArenaClosed (acc2.push nd) := hCl2.push nd
    (fun c hc ↦ by cases cap? with
      | none => cases hc | some _ => cases hc; exact Nat.lt_of_lt_of_le hCap.1 hExt2.1)
    (fun s c hc ↦ by have hs := hLits s; simp only [nd] at hc; rw [hc] at hs; exact hs.1)
  refine ⟨(hExt1.trans hExt2).trans hPush, hCl, by simp [Array.size_push], fun segs ↦ ?_⟩
  cases segs with
  | nil => simp only [lookupAt, Array.getElem?_push_size]; exact filterMatches_nil entries
  | cons seg rest =>
    simp only [lookupAt, Array.getElem?_push_size]
    have hL : (match nd.literals[seg]? with
        | some c => lookupAt (acc2.push nd) c rest | none => []).Perm
        (filterMatches (litEntries seg entries) rest) := by
      have hs := hLits seg; rw [← groupLiterals_lookup_eq entries seg]
      cases hlm : litMap[seg]? with
      | none => simp only [hlm] at hs ⊢; rw [hs]; rfl
      | some c =>
        simp only [nd, hlm] at hs ⊢; rw [lookupAt_mono hPush hCl2 rest c hs.1]; exact hs.2 rest
    have hC : (match nd.capture with
        | some c => lookupAt (acc2.push nd) c rest | none => []).Perm
        (filterMatches (capEntries entries) rest) := by
      cases cap? with
      | none => simp only [nd] at hCap ⊢; rw [hCap]; rfl
      | some c =>
        simp only [nd]; rw [lookupAt_mono (hExt2.trans hPush) hCl1 rest c hCap.1]; exact hCap.2 rest
    exact ((hL.append hC).append (List.Perm.refl _)).trans (filterMatches_cons entries seg rest)

mutual
private theorem ofPatternsAux_spec : ∀ (fuel : Nat) (entries : List (Nat × List PathSeg))
    (acc : Array TrieNode), ArenaClosed acc → (∀ e ∈ entries, e.2.length < fuel) →
    let (root, nodes) := ofPatternsAux fuel entries acc
    ArrayExtends acc nodes ∧ ArenaClosed nodes ∧ root < nodes.size ∧
    ∀ segs, (lookupAt nodes root segs).Perm (filterMatches entries segs)
  | 0, entries, acc, hcl, hfuel => by
    have hempty : entries = [] := by
      cases entries with
      | nil => rfl
      | cons e _ => exact absurd (hfuel e List.mem_cons_self) (by omega)
    subst hempty; rw [ofPatternsAux]
    refine ⟨ArrayExtends.push acc {}, hcl.push {} (by simp) (by simp), by simp [Array.size_push],
      fun segs ↦ ?_⟩
    cases segs <;> simp [lookupAt, filterMatches]
  | f + 1, entries, acc, hcl, hfuel => by
    have hcapLen : ∀ e ∈ capEntries entries, e.2.length < f := fun e he ↦ by
      rcases List.mem_filterMap.mp he with ⟨⟨i, pat⟩, hm, hfm⟩
      rcases pat with _ | ⟨p, r⟩
      · cases hfm
      · cases p with
        | lit _ | captureAll _ => cases hfm
        | capture _ => cases hfm; simpa using hfuel (i, _) hm
    have hlitLen := groupLiterals_len_lt entries f hfuel
    rw [ofPatternsAux]
    by_cases hc : (capEntries entries).isEmpty = true
    · obtain ⟨hE2, hCl2, hL⟩ := buildLitMap_spec f (groupLiterals entries) acc hcl hlitLen
      simpa [hc] using buildNode_spec entries acc acc _ none _
        ⟨Nat.le_refl _, fun _ _ ↦ rfl⟩ hcl (List.isEmpty_iff.mp hc) hE2 hCl2 hL
    · have ⟨hE1, hCl1, hCid, hCP⟩ := ofPatternsAux_spec f (capEntries entries) acc hcl hcapLen
      obtain ⟨hE2, hCl2, hL⟩ := buildLitMap_spec f (groupLiterals entries)
        (ofPatternsAux f (capEntries entries) acc).2 hCl1 hlitLen
      simpa [hc] using buildNode_spec entries acc _ _
        (some (ofPatternsAux f (capEntries entries) acc).1) _ hE1 hCl1 ⟨hCid, hCP⟩ hE2 hCl2 hL
termination_by fuel => (fuel, 0)
decreasing_by all_goals simp_wf; omega

private theorem buildLitMap_spec (f : Nat) : ∀ (gs : List (String × List (Nat × List PathSeg)))
    (acc : Array TrieNode), ArenaClosed acc → (∀ g ∈ gs, ∀ e ∈ g.2, e.2.length < f) →
    let r := ofPatternsAux.buildLitMap f gs acc
    ArrayExtends acc r.2 ∧ ArenaClosed r.2 ∧ LitMapSpec r.2 gs r.1
  | [], acc, hcl, _ => by
    rw [ofPatternsAux.buildLitMap]
    exact ⟨⟨Nat.le_refl _, fun _ _ ↦ rfl⟩, hcl, fun _ ↦ by simp⟩
  | (k, es) :: rest, acc, hcl, hlen => by
    rw [ofPatternsAux.buildLitMap]
    have ⟨hE1, hCl1, hR⟩ := buildLitMap_spec f rest acc hcl
      fun g hg ↦ hlen g (List.mem_cons_of_mem _ hg)
    have ⟨hE2, hCl2, hCid, hP⟩ := ofPatternsAux_spec f es
      (ofPatternsAux.buildLitMap f rest acc).2 hCl1 (hlen (k, es) List.mem_cons_self)
    refine ⟨hE1.trans hE2, hCl2, fun seg ↦ ?_⟩
    rw [Std.HashMap.getElem?_insert]
    by_cases hk : (k == seg) = true
    · simp [hk, hCid, hP]
    · have hkf : (k == seg) = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      have hs := hR seg
      cases hlm : (ofPatternsAux.buildLitMap f rest acc).1[seg]? with
      | none => simpa [hlm] using hs
      | some cid =>
        simp only [hlm] at hs ⊢
        exact ⟨Nat.lt_of_lt_of_le hs.1 hE2.1, fun rest' ↦ by
          rw [lookupAt_mono hE2 hCl1 rest' cid hs.1]; exact hs.2 rest'⟩
termination_by gs => (f, gs.length + 1)
decreasing_by all_goals simp_wf; omega
end

private theorem filterMatches_indexFrom (start : Nat) (pats : List (List PathSeg))
    (segs : List String) :
    filterMatches (indexFrom start pats) segs =
      (((List.range pats.length).filter fun j ↦
        (pats[j]?.map (PathPattern.matchesPath · segs)).getD false).map (start + ·)) := by
  induction pats generalizing start with
  | nil => rfl
  | cons pat rest ih =>
    rw [indexFrom, filterMatches, List.filterMap_cons, List.length_cons,
      List.range_succ_eq_map, List.filter_cons]
    simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.filter_map]
    have hrest : (((List.range rest.length).filter
        ((fun j ↦ (Option.map (PathPattern.matchesPath · segs) (pat :: rest)[j]?).getD false) ∘
          Nat.succ)).map Nat.succ).map (start + ·) =
        (((List.range rest.length).filter fun j ↦
          (rest[j]?.map (PathPattern.matchesPath · segs)).getD false).map (start + 1 + ·)) := by
      simp only [List.map_map, Function.comp_def, List.getElem?_cons_succ]
      congr 1; funext j; omega
    have hih := ih (start + 1)
    rw [filterMatches] at hih
    cases PathPattern.matchesPath pat segs <;> simp [hrest, hih]

/-- `FlatTrie.ofPatterns` returns a permutation of matching declaration-ordered indices. -/
theorem lookup_ofPatterns_perm (pats : List (List PathSeg)) (segs : List String) :
    ((ofPatterns pats).lookup segs).Perm
      ((List.range pats.length).filter fun j ↦
        (pats[j]?.map (PathPattern.matchesPath · segs)).getD false) := by
  have hle : ∀ (qs : List (List PathSeg)) (a : Nat),
      a ≤ qs.foldl (fun acc q ↦ max acc q.length) a := fun qs ↦ by
    induction qs with
    | nil => intro a; exact Nat.le_refl a
    | cons q qs ihq => intro a; exact Nat.le_trans (Nat.le_max_left _ _) (ihq _)
  have hgo : ∀ (s : Nat) (ps : List (List PathSeg)) (init : Nat),
      ∀ e ∈ indexFrom s ps, e.2.length ≤ ps.foldl (fun acc p ↦ max acc p.length) init := by
    intro s ps init
    induction ps generalizing s init with
    | nil => intro e he; cases he
    | cons p rest ih =>
      intro e he; simp only [List.foldl_cons]
      rcases List.mem_cons.mp he with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right init p.length) (hle rest _)
      · exact ih (s + 1) (max init p.length) e hrest
  have hmax : ∀ e ∈ indexFrom 0 pats,
      e.2.length < pats.foldl (fun acc p ↦ max acc p.length) 0 + 1 := fun e he ↦
    Nat.lt_succ_of_le (hgo 0 pats 0 e he)
  have hperm := (ofPatternsAux_spec _ (indexFrom 0 pats) #[] (fun _ _ h ↦ by simp at h) hmax).2.2.2
    segs
  simpa [ofPatterns, lookup, filterMatches_indexFrom] using hperm

/-- Membership characterization for `FlatTrie.ofPatterns`. -/
theorem mem_lookup_ofPatterns (pats : List (List PathSeg)) (segs : List String) (x : Nat) :
    x ∈ (ofPatterns pats).lookup segs ↔
      ∃ (hx : x < pats.length), PathPattern.matchesPath pats[x] segs = true := by
  rw [(lookup_ofPatterns_perm pats segs).mem_iff]
  simp only [List.mem_filter, List.mem_range]
  exact ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, by simpa [List.getElem?_eq_getElem hx] using hm⟩,
    fun ⟨hx, hm⟩ ↦ ⟨hx, by simp [List.getElem?_eq_getElem hx, hm]⟩⟩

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
    trie := FlatTrie.ofPatterns (rs.map CompiledRoute.pathPattern) }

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
  let rs := api.compiledRoutes
  let idxs := (List.range rs.length).filter fun i ↦
    (rs[i]?.map fun r ↦ PathPattern.matchesPath r.pathPattern path).getD false
  have hperm :
      ((FlatTrie.ofPatterns (rs.map CompiledRoute.pathPattern)).lookup path).Perm idxs := by
    have h := FlatTrie.lookup_ofPatterns_perm (rs.map CompiledRoute.pathPattern) path
    simpa [idxs, List.getElem?_map, Option.map_map, Function.comp_def] using h
  have hle : idxs.Pairwise (· ≤ ·) := (List.pairwise_lt_range.filter _).imp Nat.le_of_lt
  have hsort :
      (match (FlatTrie.ofPatterns (rs.map CompiledRoute.pathPattern)).lookup path with
       | [] => [] | [x] => [x] | xs => xs.mergeSort (· ≤ ·)) = idxs := by
    cases hq : (FlatTrie.ofPatterns (rs.map CompiledRoute.pathPattern)).lookup path with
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
