module

public import PolyFunServer.Api.Endpoint
public meta import Lean.Elab.Term
public meta import Lean.Meta.Tactic.Simp.Attr

/-!
# First-class HTTP API specifications (`ApiSpec`)

Composes `Endpoint S_in S_out` values into first-class trees with built-in path prefixing and
affine state focusing so `(api.prefixPath segs).ServerT m = api.ServerT m` and
`(api.focus p u inner).ServerT m = inner.ServerT m` hold definitionally:

* `ApiSpec.{empty, ep, alt, prefixPath, focusOptic, focus}`.
* Smart combinators: `prefixSeg`, `prefixPart`, `focusBorrow`, `guard`, `guardStay`, `when`,
  `whenStay`.
* Decidable token-usage checks: `hasBorrow`, `allBorrow`, `borrowSafe`.
* `MountedEndpoint` flattening preserving each leaf's composed `StateOptic` and path prefix.
* Scoped `:>` and `:<|>` combinator notation (`PolyFunServer.Api.Notation`).
-/

@[expose] public section

namespace PolyFunServer.Api

universe u v w

open PolyFunServer.Core

/-- Simp extension collecting `ApiGroup` / `HasApiSpec` unfolding rules so `api_lawful`
decomposes named route groups automatically. -/
public meta initialize apiSpecSimpExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `api_spec_simp
    "unfolding rules for ApiGroup and HasApiSpec definitions"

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
  | focusOptic {S S' : Type}
      (preview : S → Option S') (update : S → S' → S)
      (getPut : ∀ s s', preview s = some s' → update s s' = s)
      (inner : ApiSpec S' S') : ApiSpec S S
  /-- General state-focusing optic (for transition-only sub-APIs with no `.borrow` endpoints). -/
  | focus {S_in S_out S_in' S_out' : Type}
      (preview : S_in → Option S_in') (update : S_in → S_out' → S_out)
      (inner : ApiSpec S_in' S_out') : ApiSpec S_in S_out

instance {S_in S_out : Type} : Coe (Endpoint S_in S_out) (ApiSpec S_in S_out) :=
  ⟨ApiSpec.ep⟩

/-- Pairing wrapper for combining endpoint handlers or client functions with `:<|>`. -/
structure HandlerAlt (α : Type u) (β : Type v) where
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

/-- Effective `RoutePart` list including accumulated literal prefix segments. -/
def parts {S_in S_out : Type} (m : MountedEndpoint S_in S_out) : List RoutePart :=
  m.prefixSegs.map RoutePart.lit ++ m.ep.parts

/-- HTTP method matched by this mounted endpoint. -/
def method {S_in S_out : Type} (m : MountedEndpoint S_in S_out) : Std.Http.Method :=
  m.ep.method

/-- Static route pattern `(method, pathPattern)` including accumulated literal prefixes. -/
def routePattern {S_in S_out : Type} (m : MountedEndpoint S_in S_out) :
    Std.Http.Method × List PathSeg :=
  (m.ep.method, RequestSpec.pathPattern m.parts)

/-- Whether this endpoint is active in outer state `s`. -/
def isActive {S_in S_out : Type} (m : MountedEndpoint S_in S_out) (s : S_in) : Bool :=
  (m.optic.focus s).isSome

/-- Token lifecycle policy tag of this mounted endpoint. -/
def usage {S_in S_out : Type} (m : MountedEndpoint S_in S_out) : TokenUsage :=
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
`prefixPath`, `focusOptic`, and `focus` so handler types remain definitionally unchanged. -/
@[reducible] def MapAlt {S_in S_out : Type}
    (F : ∀ {A B : Type}, StateOptic S_in S_out A B → Endpoint A B → Type v) :
    ApiSpec S_in S_out → Type v
  | .empty => PUnit
  | .ep e => F StateOptic.id e
  | .alt l r => HandlerAlt (l.MapAlt F) (r.MapAlt F)
  | .prefixPath _ inner => inner.MapAlt F
  | .focusOptic p u _ inner =>
    inner.MapAlt fun o e ↦ F (StateOptic.comp (StateOptic.ofPair p u) o) e
  | .focus p u inner =>
    inner.MapAlt fun o e ↦ F (StateOptic.comp (StateOptic.ofPair p u) o) e

/-- Prepend a single literal path segment to an API. -/
abbrev prefixSeg {S_in S_out : Type} (seg : String) (api : ApiSpec S_in S_out) :
    ApiSpec S_in S_out :=
  .prefixPath [seg] api

/-- Prepend a list of `RoutePart`s to every endpoint in an API, flattening any enclosing
`prefixPath` segments in left-to-right wire order. -/
@[reducible] def prefixParts {S_in S_out : Type} (parts : List RoutePart) :
    ApiSpec S_in S_out → ApiSpec S_in S_out
  | .empty => .empty
  | .ep e => .ep (Endpoint.prependParts parts e)
  | .alt l r => .alt (l.prefixParts parts) (r.prefixParts parts)
  | .prefixPath segs inner => inner.prefixParts (parts ++ segs.map RoutePart.lit)
  | .focusOptic p u gp inner => .focusOptic p u gp (inner.prefixParts parts)
  | .focus p u inner => .focus p u (inner.prefixParts parts)

/-- Prepend a `RoutePart` to every endpoint in an API (preserving any outer `prefixPath` order). -/
abbrev prefixPart {S_in S_out : Type} (part : RoutePart) (api : ApiSpec S_in S_out) :
    ApiSpec S_in S_out :=
  api.prefixParts [part]

/-- Scope a read-only (`.borrow`) sub-API written over context type `S'` under partial
projection `preview : S → Option S'`, leaving outer state `S` unchanged. -/
abbrev focusBorrow {S S' : Type} (preview : S → Option S') (inner : ApiSpec S' S') :
    ApiSpec S S :=
  .focusOptic preview (fun s _ ↦ s) (fun _ _ _ ↦ rfl) inner

/-- Scope a transition sub-API under partial projection `preview`, overwriting state directly
with the returned `S`. -/
abbrev guard {S S' : Type} (preview : S → Option S') (inner : ApiSpec S' S) : ApiSpec S S :=
  .focus preview (fun _ s' ↦ s') inner

/-- Scope a fallible transition sub-API (`Option S` output) under `preview`, keeping outer state
`s` unchanged when the endpoint returns `none`. -/
abbrev guardStay {S S' : Type} (preview : S → Option S') (inner : ApiSpec S' (Option S)) :
    ApiSpec S S :=
  .focus preview (fun s o ↦ o.getD s) inner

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
  | .focusOptic _ _ _ inner => inner.hasBorrow
  | .focus _ _ inner => inner.hasBorrow

/-- Whether every endpoint in `api` uses `.borrow` (e.g. a public-key-only verifier API). -/
def allBorrow {S_in S_out : Type} : ApiSpec S_in S_out → Bool
  | .empty => true
  | .ep e => e.transition.isBorrow
  | .alt l r => l.allBorrow && r.allBorrow
  | .prefixPath _ inner => inner.allBorrow
  | .focusOptic _ _ _ inner => inner.allBorrow
  | .focus _ _ inner => inner.allBorrow

/-- Decidable condition guaranteeing every `.borrow` endpoint in `api` preserves outer state:
unlawful `ApiSpec.focus` nodes may contain only non-`.borrow` transitions. -/
def borrowSafe {S_in S_out : Type} : ApiSpec S_in S_out → Bool
  | .empty | .ep _ => true
  | .alt l r => l.borrowSafe && r.borrowSafe
  | .prefixPath _ inner => inner.borrowSafe
  | .focusOptic _ _ _ inner => inner.borrowSafe
  | .focus _ _ inner => !inner.hasBorrow

/-- Flatten all mounted endpoints in declaration order. -/
def endpoints {S_in S_out : Type} : ApiSpec S_in S_out → List (MountedEndpoint S_in S_out)
  | .empty => []
  | .ep e => [⟨S_in, S_out, StateOptic.id, [], e⟩]
  | .alt l r => l.endpoints ++ r.endpoints
  | .prefixPath segs inner => inner.endpoints.map (MountedEndpoint.mountPrefix segs)
  | .focusOptic p u _ inner => inner.endpoints.map (MountedEndpoint.mountFocus p u)
  | .focus p u inner => inner.endpoints.map (MountedEndpoint.mountFocus p u)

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
    ApiPrefix RoutePart (Endpoint S_in S_out) where
  prepend := Endpoint.prependPart

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix String (Endpoint S_in S_out) where
  prepend := Endpoint.prependLit

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix String (ApiSpec S_in S_out) where
  prepend := ApiSpec.prefixSeg

@[reducible] instance {S_in S_out : Type} :
    ApiPrefix RoutePart (ApiSpec S_in S_out) where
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
`HandlerAlt` without competing with `Endpoint` / `ApiSpec` route alternation. -/
instance (priority := low) {α : Type u} {β : Type v} : ApiAlt α β (HandlerAlt α β) where
  combine := HandlerAlt.mk

namespace Notation

/-- Prepend a path segment or request extractor onto an endpoint or sub-API. -/
scoped infixr:65 " :> " => ApiPrefix.prepend

/-- Combine two endpoints or APIs as route alternatives, or handlers/clients via `HandlerAlt`. -/
scoped syntax (name := apiAlt) term:61 " :<|> " term:60 : term

end Notation

end PolyFunServer.Api

end

public meta section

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

/-- Expected-type-propagating elaborator for `:<|>` across `HandlerAlt` and `ApiSpec`. -/
@[term_elab apiAlt]
def elabApiAlt : TermElab := fun stx expectedType? => do
  match stx with
  | `($l :<|> $r) =>
    if let some exp := expectedType? then
      let exp ← whnf exp
      if exp.isAppOfArity ``HandlerAlt 2 then
        let lv ← elabTermEnsuringType l exp.appFn!.appArg!
        let rv ← elabTermEnsuringType r exp.appArg!
        return ← mkAppM ``HandlerAlt.mk #[lv, rv]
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
