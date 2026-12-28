module

public meta import Lean
public meta import PolyFunServer.Api.Soundness.Route
public import PolyFunServer.Api.Soundness.Middleware
public import PolyFunServer.Api.Group
public import PolyFunServer.Api.TrieRouter

/-!
# Verified API bundles, `ServiceSpec`, and diagnostic verification tactics

Bundles API specifications with their kernel-checked lawfulness, well-formedness, disjointness,
and borrow-safety proofs so applications never need separate proof boilerplate files:

* `api_wf`, `api_disjoint`, `api_borrow_safe`: tactics trying the kernel fast path (`decide` /
  `wellFormedAt_of_globallyWellFormed`) and printing precise bulleted diagnostics on failure.
* `VerifiedApi`: bundles an `ApiSpec S_in S_out` with `lawful`, `wf`, and `borrowSafe`.
* `ServiceSpec` / `VerifiedService`: bundles `init`, `publicApi`, and `sessionApi` with all
  six soundness proofs discharged automatically.
-/

@[expose] public section

namespace PolyFunServer.Api

universe v

open PFunctor PolyFunServer.Core

/-- Discharge `api.WellFormedAt s = true` or `∀ s, api.WellFormedAt s = true` via kernel
decidability, reporting concrete colliding/invalid routes on failure. -/
syntax (name := tacticApiWf) "api_wf" : tactic

/-- Discharge `api₁.DisjointWith api₂ = true` via kernel decidability, reporting concrete
colliding `(method, path)` pairs on failure. -/
syntax (name := tacticApiDisjoint) "api_disjoint" : tactic

/-- Discharge `api.borrowSafe = true` via kernel decidability, reporting concrete `.borrow`
routes nested inside unlawful `ApiSpec.focus` scopes on failure. -/
syntax (name := tacticApiBorrowSafe) "api_borrow_safe" : tactic

/-- An `ApiSpec` bundled with kernel-checked lawfulness, state-local well-formedness, and
borrow-safety proofs. -/
structure VerifiedApi (S_in : Type := PUnit) (S_out : Type := S_in) : Type 1 where
  /-- Underlying typed API specification. -/
  api : ApiSpec S_in S_out
  /-- All request-part and response codecs are lawful. -/
  lawful : api.Lawful := by api_lawful
  /-- Routes are well-formed and pairwise disjoint in every input state. -/
  wf : ∀ s : S_in, api.WellFormedAt s = true := by api_wf
  /-- Every `.borrow` endpoint leaves outer state unchanged. -/
  borrowSafe : api.borrowSafe = true := by api_borrow_safe

/-- Lawfulness instance recovered directly from a `VerifiedApi`. -/
instance instLawfulVerifiedApi {S_in S_out : Type} (v : VerifiedApi S_in S_out) :
    v.api.Lawful :=
  v.lawful

namespace VerifiedApi

/-- Construct a `VerifiedApi` from a named `ApiGroup`. -/
def ofGroup {G : Type 1} {S_in S_out : Type} [HasApiSpec G S_in S_out] (g : G)
    (hl : (HasApiSpec.toApiSpec g).Lawful := by api_lawful)
    (hwf : ∀ s : S_in, (HasApiSpec.toApiSpec g).WellFormedAt s = true := by api_wf)
    (hb : (HasApiSpec.toApiSpec g).borrowSafe = true := by api_borrow_safe) :
    VerifiedApi S_in S_out :=
  { api := HasApiSpec.toApiSpec g, lawful := hl, wf := hwf, borrowSafe := hb }

/-- Compile an endomorphic `VerifiedApi` into a `PolyFunServer.Core.Protocol`. -/
def toProtocol {S : Type} (v : VerifiedApi S S) (init : S) : Protocol.{0, 0, 0} S :=
  v.api.toProtocol init v.borrowSafe

/-- Compile a stateless `VerifiedApi` into its trie-backed `httpServer` middleware. -/
def toHttpServer (v : VerifiedApi PUnit PUnit) :
    Middleware (HttpWire HttpBody) v.api.toPFunctor :=
  httpServer v.api

/-- Compile the static prefix-trie router for a `VerifiedApi`. -/
def compileTrie {S_in S_out : Type} (v : VerifiedApi S_in S_out) : RouteTrie v.api :=
  RouteTrie.compile v.api

/-- Emit static route metadata for every endpoint in a `VerifiedApi`. -/
def describe {S_in S_out : Type} (v : VerifiedApi S_in S_out) : List EndpointDoc :=
  v.api.describe

/-- End-to-end client-server round-trip theorem instantiated directly from `v`. -/
theorem roundtrip {m : Type → Type v} [Monad m] [LawfulMonad m]
    (v : VerifiedApi PUnit PUnit) (srv : Handler m v.api.toPFunctor) (req : v.api.toPFunctor.A) :
    ((httpClient v.api).andThen (httpServer v.api)).apply srv req = Except.ok <$> srv req :=
  httpClient_apply_httpServer v.api v.lawful (v.wf PUnit.unit) srv req

end VerifiedApi

/-- Unverified specification pairing a stateless public API with a stateful session API. -/
structure ServiceSpec (S : Type := PUnit) : Type 1 where
  /-- Initial session state for unauthenticated callers. -/
  init : S
  /-- Stateless public endpoints mounted without authentication. -/
  publicApi : ApiSpec PUnit PUnit := .empty
  /-- Stateful session endpoints mounted behind session verification. -/
  sessionApi : ApiSpec S S := .empty

/-- A `ServiceSpec` bundled with all lawfulness, well-formedness, borrow-safety, and
cross-API disjointness proofs discharged automatically. -/
structure VerifiedService (S : Type := PUnit) : Type 1 extends ServiceSpec S where
  /-- Lawfulness of all public codecs. -/
  publicLawful : publicApi.Lawful := by api_lawful
  /-- Well-formedness of all public routes. -/
  publicWF : publicApi.WellFormedAt PUnit.unit = true := by api_wf
  /-- Borrow safety for every `.borrow` endpoint in `publicApi`. -/
  publicBorrowSafe : publicApi.borrowSafe = true := by api_borrow_safe
  /-- Lawfulness of all session codecs. -/
  sessionLawful : sessionApi.Lawful := by api_lawful
  /-- Well-formedness of session routes in every state `s`. -/
  sessionWF : ∀ s : S, sessionApi.WellFormedAt s = true := by api_wf
  /-- Borrow safety for every `.borrow` endpoint in `sessionApi`. -/
  sessionBorrowSafe : sessionApi.borrowSafe = true := by api_borrow_safe
  /-- Public and session routes never collide on `(method, pathPattern)`. -/
  disjoint : publicApi.DisjointWith sessionApi = true := by api_disjoint

/-- Public API lawfulness instance projected from a `VerifiedService`. -/
instance instLawfulVerifiedServicePublic {S : Type} (svc : VerifiedService S) :
    svc.publicApi.Lawful :=
  svc.publicLawful

/-- Session API lawfulness instance projected from a `VerifiedService`. -/
instance instLawfulVerifiedServiceSession {S : Type} (svc : VerifiedService S) :
    svc.sessionApi.Lawful :=
  svc.sessionLawful

namespace VerifiedService

/-- Construct a `VerifiedService` from named `ApiGroup` values. -/
def ofGroups {S : Type} {G₁ G₂ : Type 1} [HasApiSpec G₁ PUnit PUnit] [HasApiSpec G₂ S S]
    (init : S) (pub : G₁) (sess : G₂)
    (hpl : (HasApiSpec.toApiSpec pub).Lawful := by api_lawful)
    (hpw : (HasApiSpec.toApiSpec pub).WellFormedAt PUnit.unit = true := by api_wf)
    (hpb : (HasApiSpec.toApiSpec pub).borrowSafe = true := by api_borrow_safe)
    (hsl : (HasApiSpec.toApiSpec sess).Lawful := by api_lawful)
    (hsw : ∀ s : S, (HasApiSpec.toApiSpec sess).WellFormedAt s = true := by api_wf)
    (hsb : (HasApiSpec.toApiSpec sess).borrowSafe = true := by api_borrow_safe)
    (hd : (HasApiSpec.toApiSpec pub).DisjointWith (HasApiSpec.toApiSpec sess) = true :=
      by api_disjoint) : VerifiedService S where
  init := init
  publicApi := HasApiSpec.toApiSpec pub
  sessionApi := HasApiSpec.toApiSpec sess
  publicLawful := hpl
  publicWF := hpw
  publicBorrowSafe := hpb
  sessionLawful := hsl
  sessionWF := hsw
  sessionBorrowSafe := hsb
  disjoint := hd

/-- Compiled `Protocol S` for the service's session API. -/
def protocol {S : Type} (svc : VerifiedService S) : Protocol.{0, 0, 0} S :=
  svc.sessionApi.toProtocol svc.init svc.sessionBorrowSafe

/-- Extract the public half as a `VerifiedApi PUnit PUnit`. -/
def publicVerified {S : Type} (svc : VerifiedService S) : VerifiedApi PUnit PUnit where
  api := svc.publicApi
  lawful := svc.publicLawful
  wf _ := svc.publicWF
  borrowSafe := svc.publicBorrowSafe

/-- Extract the session half as a `VerifiedApi S S`. -/
def sessionVerified {S : Type} (svc : VerifiedService S) : VerifiedApi S S where
  api := svc.sessionApi
  lawful := svc.sessionLawful
  wf := svc.sessionWF
  borrowSafe := svc.sessionBorrowSafe

/-- Emit static metadata for both public and session routes. -/
def describe {S : Type} (svc : VerifiedService S) : List EndpointDoc :=
  svc.publicApi.describe ++ svc.sessionApi.describe

end VerifiedService

end PolyFunServer.Api

end

public meta section

namespace PolyFunServer.Api.Verify

open Lean Meta Elab Tactic

/-- Pure `MetaM` snapshot of a leaf route used solely for diagnostic formatting on failure. -/
private structure ExtractedRoute where
  methodName? : Option Name
  methodStr : String
  pathPattern : List PathSeg
  slots : List ReqSlot
  invalidParts : List String
  isBorrow : Bool
  inUnlawfulFocus : Bool

/-- Format a route's `(method, path)` label for human-readable tactic diagnostics. -/
private def routeLabel (r : ExtractedRoute) : String :=
  s!"{r.methodStr} {formatPathTemplate r.pathPattern}"

/-- Check whether two extracted routes collide on `(method, pathPattern)`. Unknown/symbolic
methods are treated conservatively as potentially colliding. -/
private def routesCollide (a b : ExtractedRoute) : Bool :=
  let methDisjoint := match a.methodName?, b.methodName? with
    | some m₁, some m₂ => decide (m₁ ≠ m₂)
    | _, _ => false
  !(methDisjoint || PathPattern.disjoint a.pathPattern b.pathPattern)

/-- ASCII-only lowercasing matching `PolyFunServer.Api.asciiToLower`. -/
private def asciiLowerLocal (s : String) : String :=
  s.map fun c ↦ if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Fuel-bounded step-by-step decoder for string literals, ASCII-lowercase wrappers, and string
concatenation without collapsing `String` definitions to `String.ofByteArray`. -/
private def decodeStr? : Nat → Expr → MetaM (Option String)
  | 0, _ => return none
  | fuel + 1, e => do
    if let .lit (.strVal s) := e then
      return some s
    match e.getAppFnArgs with
    | (``normalizeHeaderName, #[inner]) | (``asciiToLower, #[inner]) =>
      return (← decodeStr? fuel inner).map asciiLowerLocal
    | (``HAppend.hAppend, #[_, _, _, _, a, b]) | (``String.append, #[a, b]) =>
      match ← decodeStr? fuel a, ← decodeStr? fuel b with
      | some sa, some sb => return some (sa ++ sb)
      | _, _ => return none
    | _ =>
      let eCore ← whnfCore e
      if eCore != e then
        return ← decodeStr? fuel eCore
      match ← unfoldDefinition? e with
      | some e' => decodeStr? fuel e'
      | none => return none

/-- Best-effort string decoder falling back to un-lowercased pretty-printed syntax. -/
private def decodeStr (e : Expr) : MetaM String := do
  match ← decodeStr? 32 e with
  | some s => return s
  | none => return (← ppExpr e).pretty

/-- Best-effort decoder for boolean expressions. -/
private def decodeBool (e : Expr) : MetaM (Option Bool) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Bool.true, #[]) => return some true
  | (``Bool.false, #[]) => return some false
  | _ => return none

/-- Decode any `Std.Http.Method` constructor into its kernel name and uppercase label. -/
private def decodeMethod (e : Expr) : MetaM (Option Name × String) := do
  let e ← whnf e
  let env ← getEnv
  match e.getAppFnArgs with
  | (c, #[]) =>
    if let some (.ctorInfo ci) := env.find? c then
      if ci.induct == ``Std.Http.Method then
        let lbl := match c with
          | .str _ "baselineControl" => "BASELINE-CONTROL"
          | .str _ "versionControl" => "VERSION-CONTROL"
          | .str _ s => s.toUpper
          | _ => toString c
        return (some c, lbl)
    return (none, (← ppExpr e).pretty)
  | _ => return (none, (← ppExpr e).pretty)

/-- Best-effort decoder for `Option PathSeg`. -/
private def decodePathSeg? (e : Expr) : MetaM (Option PathSeg) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Option.some, #[_, segE]) =>
    let segE ← whnf segE
    match segE.getAppFnArgs with
    | (``PathSeg.lit, #[s]) => return some (.lit (← decodeStr s))
    | (``PathSeg.capture, #[s]) => return some (.capture (← decodeStr s))
    | (``PathSeg.captureAll, #[s]) => return some (.captureAll (← decodeStr s))
    | _ => return none
  | _ => return none

/-- Best-effort decoder for `Option ReqSlot`. -/
private def decodeReqSlot? (e : Expr) : MetaM (Option ReqSlot) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Option.some, #[_, slE]) =>
    let slE ← whnf slE
    match slE.getAppFnArgs with
    | (``ReqSlot.query, #[s]) => return some (.query (← decodeStr s))
    | (``ReqSlot.header, #[s]) => return some (.header (← decodeStr s))
    | (``ReqSlot.cookie, #[s]) => return some (.cookie (← decodeStr s))
    | (``ReqSlot.body, #[]) => return some .body
    | _ => return none
  | _ => return none

/-- Decode a `List Expr` spine into an array of elements in linear time (fuel-bounded). -/
private def decodeList (e : Expr) (acc : Array Expr := #[]) (fuel : Nat := 1024) :
    MetaM (Array Expr) := do
  match fuel with
  | 0 => throwError "api diagnostic: list decoding exceeded depth limit"
  | f + 1 =>
    let e ← whnf e
    match e.getAppFnArgs with
    | (``List.cons, #[_, hd, tl]) => decodeList tl (acc.push hd) f
    | _ => return acc

/-- Decode a `List String` spine into display labels plus diagnostics for decoded literals
containing `'/'` (ignoring symbolic expressions whose pretty-printed text may contain `'/'`). -/
private def decodePrefixList (e : Expr) : MetaM (List String × List String) := do
  let elems ← decodeList e
  let mut segs : Array String := #[]
  let mut bad : Array String := #[]
  for el in elems do
    match ← decodeStr? 32 el with
    | some s =>
      segs := segs.push s
      if s.toList.contains '/' then
        bad := bad.push s!"invalid literal segment \"{s}\" (contains '/')"
    | none =>
      segs := segs.push (← ppExpr el).pretty
  return (segs.toList, bad.toList)

/-- Inspect a `List RoutePart` expression for path pattern, slots, and invalid part flags. -/
private def extractParts (partsE : Expr) (pfx : List String) (pfxBad : List String) :
    MetaM (List PathSeg × List ReqSlot × List String) := do
  let elems ← decodeList partsE
  let mut pat : Array PathSeg := (pfx.map PathSeg.lit).toArray
  let mut slots : Array ReqSlot := #[]
  let mut bad : Array String := pfxBad.toArray
  for partE in elems do
    let partE ← whnf partE
    let seg? ← decodePathSeg? (← mkAppM ``RoutePart.pathSeg? #[partE])
    let slot? ← decodeReqSlot? (← mkAppM ``RoutePart.slot? #[partE])
    if let some seg := seg? then pat := pat.push seg
    if let some sl := slot? then slots := slots.push sl
    if (← decodeBool (← mkAppM ``RoutePart.wf #[partE])) == some false then
      let desc := match seg?, slot? with
        | some (.lit s), _ => s!"invalid literal segment \"{s}\" (contains '/')"
        | some (.capture n), _ => s!"invalid capture name \"{n}\""
        | some (.captureAll n), _ => s!"invalid catch-all name \"{n}\""
        | _, some (.header n) => s!"invalid header name \"{n}\""
        | _, some (.cookie n) => s!"invalid cookie name \"{n}\""
        | _, _ => "invalid route part"
      bad := bad.push desc
  return (pat.toList, slots.toList, bad.toList)

/-- Extract a flat list of `ExtractedRoute` values from an `ApiSpec` expression (fuel-bounded). -/
private def extractRoutes (apiE : Expr) (pfx : List String) (inUnlawful : Bool)
    (pfxBad : List String := []) (fuel : Nat := 512) : MetaM (List ExtractedRoute) := do
  match fuel with
  | 0 => throwError "api diagnostic: ApiSpec extraction exceeded depth limit"
  | f + 1 =>
    let apiE ← whnf apiE
    match apiE.getAppFnArgs with
    | (``ApiSpec.empty, _) => return []
    | (``ApiSpec.ep, #[_, _, epE]) =>
      let epE ← whnf epE
      let (methodName?, methodStr) ← decodeMethod (← mkAppM ``Endpoint.method #[epE])
      let partsE ← mkAppM ``Endpoint.parts #[epE]
      let (pathPattern, slots, invalidParts) ← extractParts partsE pfx pfxBad
      let trE ← whnf (← mkAppM ``Endpoint.transition #[epE])
      let isBorrow := trE.isAppOf ``Transition.borrow
      return [{ methodName?, methodStr, pathPattern, slots, invalidParts, isBorrow,
                inUnlawfulFocus := inUnlawful }]
    | (``ApiSpec.alt, #[_, _, l, r]) =>
      return (← extractRoutes l pfx inUnlawful pfxBad f) ++
        (← extractRoutes r pfx inUnlawful pfxBad f)
    | (``ApiSpec.prefixPath, #[_, _, segsE, inner]) =>
      let (segs, bad) ← decodePrefixList segsE
      extractRoutes inner (pfx ++ segs) inUnlawful (pfxBad ++ bad) f
    | (``ApiSpec.focusOptic, #[_, _, _, _, _, inner]) =>
      extractRoutes inner pfx inUnlawful pfxBad f
    | (``ApiSpec.focus, #[_, _, _, _, _, _, inner]) =>
      extractRoutes inner pfx true pfxBad f
    | _ => return []

/-- Find duplicate strings in order, preserving first-collision readability. -/
private def findDuplicates (xs : List String) : List String := Id.run do
  let mut seen : List String := []
  let mut dups : Array String := #[]
  for x in xs do
    if seen.contains x && !dups.contains x then dups := dups.push x
    seen := x :: seen
  return dups.toList

/-- Diagnose conflicting `ReqSlot` entries within one route without partial indexing. -/
private def diagnoseSlots (label : String) : List ReqSlot → List String
  | [] => []
  | a :: rest =>
    let here := rest.filterMap fun b ↦
      if !a.disjoint b then some s!"{label}: conflicting request slots {repr a} and {repr b}"
      else none
    here ++ diagnoseSlots label rest

/-- Diagnose pairwise route collisions within a single route list without partial indexing. -/
private def diagnoseCollisions : List ExtractedRoute → List String
  | [] => []
  | a :: rest =>
    let here := rest.filterMap fun b ↦
      if routesCollide a b then
        some s!"route collision: {routeLabel a} overlaps with {routeLabel b}"
      else none
    here ++ diagnoseCollisions rest

/-- Diagnose all well-formedness violations across a list of extracted routes. -/
private def diagnoseWF (routes : List ExtractedRoute) : List String := Id.run do
  let mut msgs : Array String := #[]
  for r in routes do
    let lbl := routeLabel r
    if !RequestSpec.pathPatternWF r.pathPattern then
      msgs := msgs.push s!"{lbl}: catch-all segment must appear only in final position"
    for dup in findDuplicates (RequestSpec.captureNames r.pathPattern) do
      msgs := msgs.push s!"{lbl}: duplicate path capture name \"{dup}\""
    for bad in r.invalidParts do
      msgs := msgs.push s!"{lbl}: {bad}"
    for slotMsg in diagnoseSlots lbl r.slots do
      msgs := msgs.push slotMsg
  return msgs.toList ++ diagnoseCollisions routes

/-- Diagnose all colliding route pairs between two APIs. -/
private def diagnoseDisjoint (rs1 rs2 : List ExtractedRoute) : List String := Id.run do
  let mut msgs : Array String := #[]
  for a in rs1 do
    for b in rs2 do
      if routesCollide a b then
        msgs := msgs.push s!"cross-API collision: {routeLabel a} overlaps with {routeLabel b}"
  return msgs.toList

/-- Diagnose all `.borrow` routes nested inside unlawful `ApiSpec.focus` scopes. -/
private def diagnoseBorrowSafe (routes : List ExtractedRoute) : List String :=
  routes.filterMap fun r ↦
    if r.isBorrow && r.inUnlawfulFocus then
      some s!"{routeLabel r}: `.borrow` endpoint inside unlawful `ApiSpec.focus` \
        (use `focusBorrow` / `focusOptic` or make it `.consume` / `.spawn`)"
    else none

/-- Render bulleted diagnostics into a single tactic error message. -/
private def throwDiagnostics (header : String) (msgs : List String) : TacticM Unit := do
  let body := if msgs.isEmpty then "  - (goal could not be decided by the kernel)"
              else String.intercalate "\n" (msgs.map (s!"  - {·}"))
  throwError "{header}\n{body}"

/-- Run a kernel fast-path tactic on the main goal only in an isolated state/message log; return
`true` iff it closes the goal completely with no errors, unsolved metavariables, or placeholders. -/
private def tryKernelFast (tac : TSyntax `tactic) : TacticM Bool := do
  let goal :: tail ← getGoals | return false
  let saved ← saveState
  let savedLog ← Core.getMessageLog
  Core.resetMessageLog
  try
    setGoals [goal]
    evalTactic tac
    let specLog ← Core.getMessageLog
    let remaining ← getGoals
    let pf ← instantiateMVars (mkMVar goal)
    if !specLog.hasErrors && remaining.isEmpty && !pf.hasExprMVar && !pf.hasSorry then
      setGoals tail
      Core.setMessageLog (savedLog.append specLog)
      return true
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then
      restoreState saved
      throw ex
  restoreState saved
  return false

/-- Simplify `api_spec_simp` (rethrowing interrupts/runtime errors) and run the kernel fast path;
if it fails, execute `onFail` with the WHNF-reduced main goal target. -/
private def withFastPathOrDiagnose (tac : TSyntax `tactic) (onFail : Expr → TacticM Unit) :
    TacticM Unit := do
  let saved ← saveState
  try
    evalTactic (← `(tactic| dsimp only [api_spec_simp]))
  catch ex =>
    restoreState saved
    if ex.isInterrupt || ex.isRuntime then throw ex
  if ← tryKernelFast tac then
    return
  onFail (← whnf (← getMainTarget))

/-- Elaborator for `api_wf`: runs kernel fast path, emits diagnostics on failure. -/
@[tactic PolyFunServer.Api.tacticApiWf]
def evalApiWf : Tactic := fun _ => do
  let fast ← `(tactic| first
    | decide
    | (intro s; exact ApiSpec.wellFormedAt_of_globallyWellFormed _ (by decide) s)
    | (exact ApiSpec.wellFormedAt_of_globallyWellFormed _ (by decide) _))
  withFastPathOrDiagnose fast fun tgt ↦
    forallBoundedTelescope tgt (some 1) fun _ body ↦ do
      let body ← whnf body
      let errMsg := "api_wf: expected `api.WellFormedAt s = true` or `GloballyWellFormed`"
      let apiE ← match body.getAppFnArgs with
        | (``Eq, #[_, lhs, _]) =>
          match lhs.getAppFnArgs with
          | (``ApiSpec.WellFormedAt, #[_, _, a, _]) => pure a
          | (``ApiSpec.GloballyWellFormed, #[_, _, a]) => pure a
          | _ => throwError errMsg
        | _ => throwError errMsg
      throwDiagnostics "api_wf failed:" (diagnoseWF (← extractRoutes apiE [] false))

/-- Elaborator for `api_disjoint`: runs kernel `decide`, emits collisions on failure. -/
@[tactic PolyFunServer.Api.tacticApiDisjoint]
def evalApiDisjoint : Tactic := fun _ => do
  withFastPathOrDiagnose (← `(tactic| decide)) fun tgt ↦ do
    match tgt.getAppFnArgs with
    | (``Eq, #[_, lhs, _]) =>
      match lhs.getAppFnArgs with
      | (``ApiSpec.DisjointWith, #[_, _, _, _, a1, a2]) =>
        let msgs := diagnoseDisjoint (← extractRoutes a1 [] false) (← extractRoutes a2 [] false)
        throwDiagnostics "api_disjoint failed:" msgs
      | _ => throwError "api_disjoint: expected `api₁.DisjointWith api₂ = true`"
    | _ => throwError "api_disjoint: expected `api₁.DisjointWith api₂ = true`"

/-- Elaborator for `api_borrow_safe`: runs kernel `decide`, reports offending `.borrow` routes. -/
@[tactic PolyFunServer.Api.tacticApiBorrowSafe]
def evalApiBorrowSafe : Tactic := fun _ => do
  withFastPathOrDiagnose (← `(tactic| decide)) fun tgt ↦ do
    match tgt.getAppFnArgs with
    | (``Eq, #[_, lhs, _]) =>
      match lhs.getAppFnArgs with
      | (``ApiSpec.borrowSafe, #[_, _, a]) =>
        throwDiagnostics "api_borrow_safe failed:" (diagnoseBorrowSafe (← extractRoutes a [] false))
      | _ => throwError "api_borrow_safe: expected `api.borrowSafe = true`"
    | _ => throwError "api_borrow_safe: expected `api.borrowSafe = true`"

end PolyFunServer.Api.Verify
