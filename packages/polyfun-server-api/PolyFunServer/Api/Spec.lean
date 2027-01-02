module

public import PolyFunServer.Api.Endpoint
public meta import Lean.Elab.Term
public meta import Lean.Meta.Tactic.Simp.Attr

/-!
# First-class HTTP API specifications (`ApiSpec`)

Composes `Endpoint S_in S_out` values into first-class trees with built-in path prefixing and
affine state focusing so `(api.prefixPath segs).Server m = api.Server m` and
`(api.focusTransition p u inner).Server m = inner.Server m` hold definitionally:

* `ApiSpec.{empty, ep, alt, prefixPath, focus, focusTransition}`.
* Smart combinators: `prefixSeg`, `prefixPart`, `focusBorrow`, `guard`, `guardStay`, `when`,
  `whenStay`.
* Inline multi-constructor guard macros: `when%`, `prism%`.
* Decidable token-usage checks: `hasBorrow`, `allBorrow`, `borrowSafe`.
* `MountedEndpoint` flattening preserving each leaf's composed `StateOptic` and path prefix.
* Scoped `:>` and `:<|>` combinator notation (`PolyFunServer.Api.Notation`).
-/

@[expose] public section

namespace PolyFunServer.Api

universe u v w

open PolyFunServer.Core

/-- Simp extension collecting `RouteGroup` / `HasApiSpec` unfolding rules so `api_lawful`
decomposes named route groups automatically. -/
public meta initialize apiSpecSimpExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `api_spec_simp
    "unfolding rules for RouteGroup and HasApiSpec definitions"

/-- Inline predicate guard matching one or more patterns, automatically appending `| _ => false`
when the arms are not already exhaustive: `when% | .unauth | .closed`. -/
syntax (name := whenGuard) "when%" withPosition((colGe "| " term)+) : term

/-- Inline prism guard matching patterns and extracting context, wrapping each right-hand side
in `some (...)` and automatically appending `| _ => none` when the arms are not already exhaustive:
`prism% | .active u | .locked u | .stepUp u => u`. -/
syntax (name := prismGuard) "prism%" withPosition((colGe "| " sepBy1(term, " | ") " => " term)+) :
  term

/-- First-class inductive specification of an HTTP API transitioning from `S_in` to `S_out`.
Defaults to stateless (`S_in := PUnit`, `S_out := S_in`). -/
inductive ApiSpec : (S_in : Type := PUnit) → (S_out : Type := S_in) → Type 1 where
  /-- Empty API exposing no endpoints. -/
  | empty {S_in S_out : Type} : ApiSpec S_in S_out
  /-- A single HTTP endpoint. -/
  | ep {S_in S_out : Type} (e : Endpoint S_in S_out) : ApiSpec S_in S_out
  /-- Coproduct (route alternation) of two sub-APIs. -/
  | alt {S_in S_out : Type} (l r : ApiSpec S_in S_out) : ApiSpec S_in S_out
  /-- Literal path prefix prepended to every endpoint in `inner`. -/
  | prefixPath {S_in S_out : Type} (segs : List String) (inner : ApiSpec S_in S_out) :
      ApiSpec S_in S_out
  /-- Endomorphic affine optic with `getPut` law preserving `.borrow` state invariance. -/
  | focus {S S' : Type}
      (preview : S → Option S') (update : S → S' → S)
      (getPut : ∀ s s', preview s = some s' → update s s' = s)
      (inner : ApiSpec S' S') : ApiSpec S S
  /-- General state-focusing optic (for transition-only sub-APIs with no `.borrow` endpoints). -/
  | focusTransition {S_in S_out S_in' S_out' : Type}
      (preview : S_in → Option S_in') (update : S_in → S_out' → S_out)
      (inner : ApiSpec S_in' S_out') : ApiSpec S_in S_out

instance {S_in S_out : Type} : Coe (Endpoint S_in S_out) (ApiSpec S_in S_out) :=
  ⟨ApiSpec.ep⟩

/-- Pairing wrapper for combining endpoint handlers or client functions with `:<|>`. -/
structure AltPair (α : Type u) (β : Type v) where
  /-- Left alternative. -/
  left : α
  /-- Right alternative. -/
  right : β

/-- Leaf endpoint paired with its composed `StateOptic` and literal path prefix inside a larger
`ApiSpec`. -/
structure MountedEndpoint (S_in S_out : Type) : Type 1 where
  /-- Inner input state expected by `ep`. -/
  InnerIn : Type
  /-- Inner output state produced by `ep`. -/
  InnerOut : Type
  /-- Composed affine optic from the outer API state pair to `(InnerIn, InnerOut)`. -/
  optic : StateOptic S_in S_out InnerIn InnerOut
  /-- Literal path segments accumulated from enclosing `ApiSpec.prefixPath` nodes. -/
  prefixSegs : List String
  /-- Underlying endpoint specification. -/
  ep : Endpoint InnerIn InnerOut

namespace MountedEndpoint

/-- Effective `RequestParts` list including accumulated literal prefix segments. -/
def parts {S_in S_out : Type} (m : MountedEndpoint S_in S_out) : RequestParts :=
  m.prefixSegs.map RequestPart.lit ++ m.ep.parts

/-- HTTP method matched by this mounted endpoint. -/
def method {S_in S_out : Type} (m : MountedEndpoint S_in S_out) : Std.Http.Method :=
  m.ep.method

/-- Static route pattern `(method, pathPattern)` including accumulated literal prefixes. -/
def routePattern {S_in S_out : Type} (m : MountedEndpoint S_in S_out) :
    Std.Http.Method × PathPattern :=
  (m.ep.method, RequestParts.pathPattern m.parts)

/-- Whether this endpoint is active in outer state `s`. -/
def isActive {S_in S_out : Type} (m : MountedEndpoint S_in S_out) (s : S_in) : Bool :=
  (m.optic.focus s).isSome

/-- Token lifecycle policy tag of this mounted endpoint. -/
def usage {S_in S_out : Type} (m : MountedEndpoint S_in S_out) : Usage :=
  m.ep.transition.usage

/-- Prepend outer literal segments onto a mounted endpoint. -/
def mountPrefix {S_in S_out : Type} (segs : List String)
    (m : MountedEndpoint S_in S_out) : MountedEndpoint S_in S_out :=
  { m with prefixSegs := segs ++ m.prefixSegs }

/-- Post-compose an outer `(preview, update)` optic onto a mounted endpoint. -/
def mountFocus {S_in S_out P Q : Type} (preview : P → Option S_in) (update : P → S_out → Q)
    (m : MountedEndpoint S_in S_out) : MountedEndpoint P Q where
  InnerIn := m.InnerIn
  InnerOut := m.InnerOut
  optic := StateOptic.comp (StateOptic.ofPair preview update) m.optic
  prefixSegs := m.prefixSegs
  ep := m.ep

end MountedEndpoint

namespace ApiSpec

/-- Map an optic-indexed endpoint family over an `ApiSpec`, passing straight through
`prefixPath`, `focus`, and `focusTransition` so handler types remain definitionally unchanged. -/
@[reducible] def MapAlt {S_in S_out : Type}
    (F : ∀ {A B : Type}, StateOptic S_in S_out A B → Endpoint A B → Type v) :
    ApiSpec S_in S_out → Type v
  | .empty => PUnit
  | .ep e => F StateOptic.id e
  | .alt l r => AltPair (l.MapAlt F) (r.MapAlt F)
  | .prefixPath _ inner => inner.MapAlt F
  | .focus p u _ inner | .focusTransition p u inner =>
    inner.MapAlt fun o e ↦ F (StateOptic.comp (StateOptic.ofPair p u) o) e

/-- Prepend a single literal path segment to an API. -/
abbrev prefixSeg {S_in S_out : Type} (seg : String) (api : ApiSpec S_in S_out) :
    ApiSpec S_in S_out :=
  .prefixPath [seg] api

/-- Prepend a list of `RequestPart`s to every endpoint in an API, flattening any enclosing
`prefixPath` segments in left-to-right wire order. -/
@[reducible] def prefixParts {S_in S_out : Type} (parts : RequestParts) :
    ApiSpec S_in S_out → ApiSpec S_in S_out
  | .empty => .empty
  | .ep e => .ep (Endpoint.prependParts parts e)
  | .alt l r => .alt (l.prefixParts parts) (r.prefixParts parts)
  | .prefixPath segs inner => inner.prefixParts (parts ++ segs.map RequestPart.lit)
  | .focus p u gp inner => .focus p u gp (inner.prefixParts parts)
  | .focusTransition p u inner => .focusTransition p u (inner.prefixParts parts)

/-- Prepend a `RequestPart` to every endpoint in an API (preserving any outer `prefixPath`
order). -/
abbrev prefixPart {S_in S_out : Type} (part : RequestPart) (api : ApiSpec S_in S_out) :
    ApiSpec S_in S_out :=
  api.prefixParts [part]

/-- Scope a read-only (`.borrow`) sub-API written over context type `S'` under partial
projection `preview : S → Option S'`, leaving outer state `S` unchanged. -/
abbrev focusBorrow {S S' : Type} (preview : S → Option S') (inner : ApiSpec S' S') :
    ApiSpec S S :=
  .focus preview (fun s _ ↦ s) (fun _ _ _ ↦ rfl) inner

/-- Scope a transition sub-API under partial projection `preview`, overwriting state directly
with the returned `S`. -/
abbrev guard {S S' : Type} (preview : S → Option S') (inner : ApiSpec S' S) : ApiSpec S S :=
  .focusTransition preview (fun _ s' ↦ s') inner

/-- Scope a fallible transition sub-API (`Option S` output) under `preview`, keeping outer state
`s` unchanged when the endpoint returns `none`. -/
abbrev guardStay {S S' : Type} (preview : S → Option S') (inner : ApiSpec S' (Option S)) :
    ApiSpec S S :=
  .focusTransition preview (fun s o ↦ o.getD s) inner

/-- Gate a transition sub-API by a boolean predicate, ignoring input state inside `inner`. -/
abbrev when {S : Type} (pred : S → Bool) (inner : ApiSpec PUnit S) : ApiSpec S S :=
  guard (fun s ↦ if pred s then some PUnit.unit else none) inner

/-- Gate a fallible transition sub-API by a boolean predicate, staying in `s` on `none`. -/
abbrev whenStay {S : Type} (pred : S → Bool) (inner : ApiSpec PUnit (Option S)) : ApiSpec S S :=
  guardStay (fun s ↦ if pred s then some PUnit.unit else none) inner

/-- Whether any endpoint in `api` uses `.borrow`. -/
def hasBorrow {S_in S_out : Type} : ApiSpec S_in S_out → Bool
  | .empty => false
  | .ep e => e.transition.isBorrow
  | .alt l r => l.hasBorrow || r.hasBorrow
  | .prefixPath _ inner => inner.hasBorrow
  | .focus _ _ _ inner | .focusTransition _ _ inner => inner.hasBorrow

/-- Whether every endpoint in `api` uses `.borrow` (e.g. a public-key-only verifier API). -/
def allBorrow {S_in S_out : Type} : ApiSpec S_in S_out → Bool
  | .empty => true
  | .ep e => e.transition.isBorrow
  | .alt l r => l.allBorrow && r.allBorrow
  | .prefixPath _ inner => inner.allBorrow
  | .focus _ _ _ inner | .focusTransition _ _ inner => inner.allBorrow

/-- Decidable condition guaranteeing every `.borrow` endpoint in `api` preserves outer state:
transition-only `ApiSpec.focusTransition` nodes may contain only non-`.borrow` transitions. -/
def borrowSafe {S_in S_out : Type} : ApiSpec S_in S_out → Bool
  | .empty | .ep _ => true
  | .alt l r => l.borrowSafe && r.borrowSafe
  | .prefixPath _ inner => inner.borrowSafe
  | .focus _ _ _ inner => inner.borrowSafe
  | .focusTransition _ _ inner => !inner.hasBorrow

/-- Flatten all mounted endpoints in declaration order. -/
def endpoints {S_in S_out : Type} : ApiSpec S_in S_out → List (MountedEndpoint S_in S_out)
  | .empty => []
  | .ep e => [⟨S_in, S_out, StateOptic.id, [], e⟩]
  | .alt l r => l.endpoints ++ r.endpoints
  | .prefixPath segs inner => inner.endpoints.map (MountedEndpoint.mountPrefix segs)
  | .focus p u _ inner | .focusTransition p u inner =>
    inner.endpoints.map (MountedEndpoint.mountFocus p u)

/-- Flatten only mounted endpoints active in state `s`. -/
def activeEndpoints {S_in S_out : Type} (api : ApiSpec S_in S_out) (s : S_in) :
    List (MountedEndpoint S_in S_out) :=
  api.endpoints.filter fun m ↦ m.isActive s

/-- Active endpoints distribute over route alternation. -/
@[simp] theorem activeEndpoints_alt {S_in S_out : Type} (l r : ApiSpec S_in S_out) (s : S_in) :
    (ApiSpec.alt l r).activeEndpoints s = l.activeEndpoints s ++ r.activeEndpoints s := by
  simp [activeEndpoints, endpoints, List.filter_append]

end ApiSpec

/-! ## Scoped DSL combinators -/

/-- Typeclass backing the overloaded `:>` prefix combinator for both endpoints and sub-APIs. -/
class ApiPrefix (Pre : Type u) (Target : Type v) where
  /-- Prepend `pre` onto `target`. -/
  prepend : Pre → Target → Target

attribute [reducible] ApiPrefix.prepend

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix RequestPart (Endpoint S_in S_out) where
  prepend := Endpoint.prependPart

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix String (Endpoint S_in S_out) where
  prepend := Endpoint.prependLit

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix String (ApiSpec S_in S_out) where
  prepend := ApiSpec.prefixSeg

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix RequestPart (ApiSpec S_in S_out) where
  prepend := ApiSpec.prefixPart

/-- Typeclass backing the `:<|>` route-alternation combinator across `Endpoint` and `ApiSpec`. -/
class ApiAlt (L : Type u) (R : Type v) (Out : outParam (Type w)) where
  /-- Combine two routes or API specifications as alternatives. -/
  combine : L → R → Out

attribute [reducible] ApiAlt.combine

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (ApiSpec S_in S_out) (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  combine := ApiSpec.alt

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (Endpoint S_in S_out) (ApiSpec S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt (.ep l) r

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (ApiSpec S_in S_out) (Endpoint S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt l (.ep r)

@[reducible] instance {S_in S_out : Type} :
    ApiAlt (Endpoint S_in S_out) (Endpoint S_in S_out) (ApiSpec S_in S_out) where
  combine l r := ApiSpec.alt (.ep l) (.ep r)

/-- Low-priority `ApiAlt` instance allowing `:<|>` to combine handlers and clients via
`AltPair` without competing with `Endpoint` / `ApiSpec` route alternation. -/
instance (priority := low) {α : Type u} {β : Type v} : ApiAlt α β (AltPair α β) where
  combine := AltPair.mk

namespace Notation

/-- Prepend a path segment or request extractor onto an endpoint or sub-API. -/
scoped infixr:65 " :> " => ApiPrefix.prepend

/-- Combine two endpoints or APIs as route alternatives, or handlers/clients via `AltPair`. -/
scoped syntax (name := apiAlt) term:61 " :<|> " term:60 : term

end Notation

end PolyFunServer.Api

end

public meta section

namespace PolyFunServer.Api.SpecInternal

open Lean Meta Elab Term

/-- Elaborate `primary` in an isolated message log; if it succeeds without errors or synthetic
error terms, keep it. Otherwise restore state and run `fallback`. -/
def elabWithFallbackM (primary : Term) (fallback : TermElabM Expr)
    (expectedType? : Option Expr) : TermElabM Expr := do
  let saved ← saveState
  let savedLog ← Core.getMessageLog
  Core.resetMessageLog
  try
    let e ← withoutErrToSorry <| withSynthesize <| elabTermEnsuringType primary expectedType?
    let e ← instantiateMVars e
    let specLog ← Core.getMessageLog
    if !specLog.hasErrors && !e.hasSorry && !e.hasExprMVar then
      Core.setMessageLog (savedLog.append specLog)
      return e
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then
      restoreState saved
      throw ex
  restoreState saved
  fallback

/-- Elaborate `primary`, falling back cleanly to `fallback` term on failure. -/
def elabWithFallback (primary fallback : Term) (expectedType? : Option Expr) :
    TermElabM Expr :=
  elabWithFallbackM primary (elabTerm fallback expectedType?) expectedType?

/-- Build exhaustive and non-exhaustive `match` expressions for `when%`. -/
def mkWhenGuardTerms (pats : Array Term) : TermElabM (Term × Term) := do
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for pat in pats do
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => true))
  let altsWith := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => false))
  return (← `(fun s ↦ match s with $alts:matchAlt*),
          ← `(fun s ↦ match s with $altsWith:matchAlt*))

/-- Term elaborator for `when% | pat₁ | pat₂ ...` predicate state guards. -/
@[term_elab PolyFunServer.Api.whenGuard]
def elabWhenGuard : TermElab := fun stx expectedType? => do
  match stx with
  | `(when% $[| $pats:term]*) =>
    let (withoutCA, withCA) ← mkWhenGuardTerms pats
    elabWithFallback withoutCA withCA expectedType?
  | _ => throwUnsupportedSyntax

/-- Term elaborator for `prism% | pat => rhs ...` prism state functions (`S → Option C`). -/
@[term_elab PolyFunServer.Api.prismGuard]
def elabPrismGuard : TermElab := fun stx expectedType? => do
  match stx with
  | `(prism% $[| $[$pats:term]|* => $rhss:term]*) =>
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for i in [:pats.size] do
      let rhs := rhss[i]!
      for pat in pats[i]! do
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => some ($rhs)))
    let altsWith := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
    elabWithFallback
      (← `(fun s ↦ match s with $alts:matchAlt*))
      (← `(fun s ↦ match s with $altsWith:matchAlt*))
      expectedType?
  | _ => throwUnsupportedSyntax

end PolyFunServer.Api.SpecInternal

namespace PolyFunServer.Api.Notation

open Lean Meta Elab Term

private def elabAsApiSpec (stx : Syntax) (sIn sOut : Expr) : TermElabM Expr := do
  let epTy := mkApp2 (mkConst ``Endpoint) sIn sOut
  let apiTy := mkApp2 (mkConst ``ApiSpec) sIn sOut
  if stx.getKind == ``apiAlt then
    return ← elabTermEnsuringType stx apiTy
  let saved ← saveState
  let savedLog ← Core.getMessageLog
  Core.resetMessageLog
  try
    let e ← withoutErrToSorry <| withSynthesize <| elabTermEnsuringType stx epTy
    let e ← instantiateMVars e
    let specLog ← Core.getMessageLog
    if !specLog.hasErrors && !e.hasSorry then
      Core.setMessageLog (savedLog.append specLog)
      return mkApp3 (mkConst ``ApiSpec.ep) sIn sOut e
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then
      restoreState saved
      throw ex
  restoreState saved
  elabTermEnsuringType stx apiTy

/-- Expected-type-propagating elaborator for `:<|>` across `AltPair` and `ApiSpec`. -/
@[term_elab apiAlt]
def elabApiAlt : TermElab := fun stx expectedType? => do
  match stx with
  | `($l :<|> $r) =>
    if let some exp := expectedType? then
      let exp ← whnf exp
      if exp.isAppOfArity ``AltPair 2 then
        let lv ← elabTermEnsuringType l exp.appFn!.appArg!
        let rv ← elabTermEnsuringType r exp.appArg!
        return ← mkAppM ``AltPair.mk #[lv, rv]
      if exp.isAppOfArity ``ApiSpec 2 then
        let sIn := exp.appFn!.appArg!
        let sOut := exp.appArg!
        let lv ← elabAsApiSpec l sIn sOut
        let rv ← elabAsApiSpec r sIn sOut
        return mkApp4 (mkConst ``ApiSpec.alt) sIn sOut lv rv
      if exp.isAppOfArity ``Endpoint 2 then
        throwError "expected `Endpoint`, got route alternation `(:<|>)`"
    elabTerm (← `(ApiAlt.combine $l $r)) expectedType?
  | _ => throwUnsupportedSyntax

end PolyFunServer.Api.Notation

end
