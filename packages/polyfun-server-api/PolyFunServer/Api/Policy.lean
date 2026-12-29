module

public import PolyFunServer.Api.TrieRouter
public import PolyFunServer.Api.Group

/-!
# Typed per-endpoint policy tables and trie-backed `PolicyMatcher`

Associates a typed policy value `P` (e.g. rate-limit cost, auth scope, cache TTL) with every
endpoint of an `ApiSpec` or `ApiGroup` without stringly-typed path matching, then compiles them
into a single `FlatTrie` matcher usable over any `HttpRequest B` body type.
-/

@[expose] public section

namespace PolyFunServer.Api

/-- Positionally indexed policy table mirroring every leaf endpoint in `api`. -/
abbrev ApiSpec.PolicyTable {S_in S_out : Type} (api : ApiSpec S_in S_out) (P : Type) : Type :=
  api.MapAlt fun _ _ ↦ P

/-- Flatten a policy table into declaration order matching `api.endpoints`. -/
def ApiSpec.flattenPolicies {S_in S_out P : Type} :
    (api : ApiSpec S_in S_out) → api.PolicyTable P → List P
  | .empty, _ => []
  | .ep _, p => [p]
  | .alt l r, ps => l.flattenPolicies ps.left ++ r.flattenPolicies ps.right
  | .prefixPath _ inner, ps => inner.flattenPolicies ps
  | .focusOptic _ _ _ inner, ps => inner.flattenPolicies ps
  | .focus _ _ inner, ps => inner.flattenPolicies ps

/-- Flattening a policy table produces one entry per mounted endpoint. -/
theorem ApiSpec.flattenPolicies_length {S_in S_out P : Type} :
    ∀ (api : ApiSpec S_in S_out) (ps : api.PolicyTable P),
      (api.flattenPolicies ps).length = api.endpoints.length
  | .empty, _ => rfl
  | .ep _, _ => rfl
  | .alt l r, ps => by
    simp [ApiSpec.flattenPolicies, ApiSpec.endpoints,
      flattenPolicies_length l ps.left, flattenPolicies_length r ps.right]
  | .prefixPath _ inner, ps | .focusOptic _ _ _ inner, ps | .focus _ _ inner, ps => by
    simp [ApiSpec.flattenPolicies, ApiSpec.endpoints, flattenPolicies_length inner ps]

/-- Build a constant `api.PolicyTable P` assigning `val` to every endpoint in `api`. -/
def ApiSpec.constPolicies {S_in S_out P : Type} :
    (api : ApiSpec S_in S_out) → P → api.PolicyTable P
  | .empty, _ => PUnit.unit
  | .ep _, val => val
  | .alt l r, val => ⟨l.constPolicies val, r.constPolicies val⟩
  | .prefixPath _ inner, val | .focusOptic _ _ _ inner, val | .focus _ _ inner, val =>
    inner.constPolicies val

/-- Named per-endpoint policy record mirroring an `ApiGroup` structure. -/
abbrev ApiGroup.Policies {G : Type 1} {S_in S_out : Type}
    [inst : ApiGroup.{0} G S_in S_out] (P : Type) (g : G) : Type :=
  inst.Record g fun _ _ ↦ P

/-- Build a constant `ApiGroup.Policies P g` assigning `val` to every endpoint in `g`. -/
def ApiGroup.Policies.const {G : Type 1} {S_in S_out P : Type}
    [inst : ApiGroup.{0} G S_in S_out] {g : G} (val : P) : ApiGroup.Policies P g :=
  inst.ofAlt ((HasApiSpec.toApiSpec g).constPolicies val)

/-- Default policy table assigning `default` to every endpoint in `g`. -/
instance instInhabitedApiGroupPolicies {G : Type 1} {S_in S_out P : Type}
    [ApiGroup.{0} G S_in S_out] [Inhabited P] {g : G} : Inhabited (ApiGroup.Policies P g) :=
  ⟨ApiGroup.Policies.const default⟩

/-- Trie-backed matcher mapping `(method, path)` pairs to typed endpoint policies `P`. -/
structure PolicyMatcher (P : Type) : Type where
  /-- Flat array of `(routePattern, policy)` entries in declaration order. -/
  entries : Array (RoutePattern × P)
  /-- Prefix trie indexing `entries` by static path pattern. -/
  trie : FlatTrie

namespace PolicyMatcher

/-- Compile a flat list of `(RoutePattern, P)` entries into a `PolicyMatcher`. -/
def ofEntries {P : Type} (entries : List (RoutePattern × P)) : PolicyMatcher P where
  entries := entries.toArray
  trie := FlatTrie.ofPatterns (entries.map (·.1.2))

/-- Pair each mounted endpoint's `RoutePattern` with its corresponding policy value. -/
def apiEntries {S_in S_out P : Type} (api : ApiSpec S_in S_out)
    (policies : api.PolicyTable P) : List (RoutePattern × P) :=
  List.zipWith (fun m p ↦ (RoutePattern.ofMounted m, p))
    api.endpoints (api.flattenPolicies policies)

/-- Compile an `ApiSpec` and its `PolicyTable P` into a `PolicyMatcher P`. -/
def compile {S_in S_out P : Type} (api : ApiSpec S_in S_out)
    (policies : api.PolicyTable P) : PolicyMatcher P :=
  ofEntries (apiEntries api policies)

/-- Compile two APIs and their policy tables into a single unified `PolicyMatcher P`.
On overlapping patterns, `lookup` follows trie specificity order (literal before capture before
catch-all) rather than API order; use `orElse` when strict primary-first fallback is required. -/
def compilePair {S₁ S₁' S₂ S₂' P : Type}
    (api₁ : ApiSpec S₁ S₁') (p₁ : api₁.PolicyTable P)
    (api₂ : ApiSpec S₂ S₂') (p₂ : api₂.PolicyTable P) : PolicyMatcher P :=
  ofEntries (apiEntries api₁ p₁ ++ apiEntries api₂ p₂)

/-- Look up the first matching policy for an `HttpRequest B` of any body type `B`, searching
candidates in trie specificity order (literal before capture before catch-all). -/
def lookup {P B : Type} (pm : PolicyMatcher P) (req : HttpRequest B) : Option P :=
  let cands := (pm.trie.lookup req.path).filterMap (pm.entries[·]?)
  (cands.find? fun e ↦
    decide (e.1.1 = req.method) && PathPattern.matchesPath e.1.2 req.path).map Prod.snd

/-- Chain two `PolicyMatcher`s, falling back to `fallback` when `primary` returns `none`. -/
def orElse {P B : Type} (primary fallback : PolicyMatcher P) (req : HttpRequest B) : Option P :=
  primary.lookup req <|> fallback.lookup req

/-- Any policy returned by `lookup` belongs to `pm.entries` and matches `req`'s method and path. -/
theorem lookup_some_implies {P B : Type} (pm : PolicyMatcher P) (req : HttpRequest B) (p : P)
    (h : pm.lookup req = some p) :
    ∃ e ∈ pm.entries.toList,
      e.2 = p ∧ req.method = e.1.1 ∧ PathPattern.matchesPath e.1.2 req.path = true := by
  unfold lookup at h
  let pred : RoutePattern × P → Bool :=
    fun e ↦ decide (e.1.1 = req.method) && PathPattern.matchesPath e.1.2 req.path
  cases hf : ((pm.trie.lookup req.path).filterMap (pm.entries[·]?)).find? pred with
  | none => simp [pred, hf] at h
  | some e =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred : pred e = true := List.find?_some hf
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hpred
    simp only [pred, hf, Option.map_some, Option.some.injEq] at h
    rcases List.mem_filterMap.mp hmem with ⟨_, _, hget⟩
    exact ⟨e, by simpa using Array.mem_of_getElem? hget, h, hpred.1.symm, hpred.2⟩

/-- When entry `i` matches `req` and is pairwise `RoutePattern.disjoint` from every other entry,
`ofEntries` deterministically returns `entries[i].2`. -/
theorem lookup_ofEntries_unique {P B : Type} (entries : List (RoutePattern × P))
    (req : HttpRequest B) (i : Nat) (hi : i < entries.length)
    (hm : req.method = entries[i].1.1 ∧
      PathPattern.matchesPath entries[i].1.2 req.path = true)
    (hdisj : ∀ (j : Nat) (hj : j < entries.length), j ≠ i →
      RoutePattern.disjoint entries[i].1 entries[j].1 = true) :
    (ofEntries entries).lookup req = some entries[i].2 := by
  let pred : RoutePattern × P → Bool :=
    fun e ↦ decide (e.1.1 = req.method) && PathPattern.matchesPath e.1.2 req.path
  let cands :=
    ((ofEntries entries).trie.lookup req.path).filterMap ((ofEntries entries).entries[·]?)
  have hmem : ∀ e ∈ cands, pred e = true → e = entries[i] := by
    intro e he hpred
    simp only [cands, ofEntries, List.mem_filterMap, FlatTrie.mem_lookup_ofPatterns,
      List.length_map, List.getElem_map, List.getElem?_toArray] at he
    rcases he with ⟨idx, ⟨hj, _⟩, hget⟩
    rw [List.getElem?_eq_getElem hj] at hget
    cases Option.some.inj hget
    by_cases hji : idx = i
    · subst hji; rfl
    · have hd := hdisj idx hj hji
      simp only [RoutePattern.disjoint, Bool.or_eq_true, decide_eq_true_eq] at hd
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hpred
      rcases hd with hne | hpd
      · exact absurd (hm.1.symm.trans hpred.1.symm) hne
      · have := PathPattern.not_matches_of_disjoint hpd hm.2
        rw [this] at hpred; cases hpred.2
  have hcand : entries[i] ∈ cands := by
    simp only [cands, ofEntries, List.mem_filterMap, FlatTrie.mem_lookup_ofPatterns,
      List.length_map, List.getElem_map, List.getElem?_toArray]
    exact ⟨i, ⟨hi, hm.2⟩, by simp [List.getElem?_eq_getElem hi]⟩
  unfold lookup
  dsimp only [cands, pred]
  cases hf : cands.find? pred with
  | none =>
    have := List.find?_eq_none.mp hf entries[i] hcand
    simp [pred, hm.1.symm, hm.2] at this
  | some e =>
    simp [hmem e (List.mem_of_find?_eq_some hf) (List.find?_some hf)]

end PolicyMatcher

/-- Collect inline `EndpointMeta` rate-limit weights for every mounted endpoint in `api`. -/
def ApiSpec.metaRateEntries {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (tagCosts : List (String × Option Nat) := [])
    (defaultCost : Option Nat := some 1) : List (RoutePattern × Option Nat) :=
  api.endpoints.map fun m ↦
    (RoutePattern.ofMounted m, m.ep.info.effectiveRateCost tagCosts defaultCost)

/-- Compile an `ApiSpec`'s inline `EndpointMeta` rate-limit weights (with optional tag defaults)
into a trie-backed `PolicyMatcher (Option Nat)`. -/
def ApiSpec.metaRateMatcher {S_in S_out : Type} (api : ApiSpec S_in S_out)
    (tagCosts : List (String × Option Nat) := [])
    (defaultCost : Option Nat := some 1) : PolicyMatcher (Option Nat) :=
  PolicyMatcher.ofEntries (api.metaRateEntries tagCosts defaultCost)

/-- Compile a named `ApiGroup.Policies P g` record into a `PolicyMatcher P`. -/
def ApiGroup.toPolicyMatcher {G : Type 1} {S_in S_out P : Type}
    [inst : ApiGroup.{0} G S_in S_out] {g : G} (policies : ApiGroup.Policies P g) :
    PolicyMatcher P :=
  PolicyMatcher.compile (HasApiSpec.toApiSpec g) (inst.toAlt policies)

/-- Compile two named `ApiGroup.Policies` records (e.g. public and session) into a single unified
`PolicyMatcher P`. -/
def ApiGroup.toPolicyMatcherPair {G₁ G₂ : Type 1} {S₁ S₁' S₂ S₂' P : Type}
    [inst₁ : ApiGroup.{0} G₁ S₁ S₁'] [inst₂ : ApiGroup.{0} G₂ S₂ S₂']
    {g₁ : G₁} {g₂ : G₂} (p₁ : ApiGroup.Policies P g₁) (p₂ : ApiGroup.Policies P g₂) :
    PolicyMatcher P :=
  PolicyMatcher.compilePair
    (HasApiSpec.toApiSpec g₁) (inst₁.toAlt p₁)
    (HasApiSpec.toApiSpec g₂) (inst₂.toAlt p₂)

end PolyFunServer.Api
