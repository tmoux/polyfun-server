module

public meta import Lean
public import PolyFunServer.Api.Derive
public import PolyFunServer.Api.Verify

/-!
# Declarative `routes` and `service` command DSL

Provides a thin, opt-in declarative syntax (`open scoped PolyFunServer.Api.DSL`) that desugars
transparently into `RouteGroup` structures, `ApiSpec` combinators, `VerifiedApi`, and
`VerifiedService` values, and re-exports `:>` and `:<|>` from `PolyFunServer.Api.Notation`.

```lean
routes EntriesRoutes (String) where
  list   : GET => OwnedEntries
  create : POST [Body CreateEntryReq] => fun uid ↦ Created (Except VaultError (OwnedEntry uid))
  get    : GET :id : Nat => fun uid ↦ Except VaultError (OwnedEntry uid)
    | summary "Fetch an owned entry"
    | tag "vault"
    | rateCost 2

routes VaultRoutes (SessionState) where
  group entries (String) at "vault" / "entries" | when .active u => u where
    list : GET => OwnedEntries
  logout : POST "auth/logout" => NoContent
    | when .active u | .locked u => u
    | consume fun _ _ ↦ .closed

service VaultService (SessionState, .unauth) where
  public where
    health : GET "health" => PlainText
  session where
    mount vault => VaultRoutes
```

All inner modifiers (`when`, `guard`, `consume*`, `spawn*`, `refine`, `summary`, `tag`,
`rateCost`, `noRateLimit`, `borrow`, `focus`, `focusTransition`, `at`, `group`, `session`) are
non-reserved symbols so user identifiers remain free; `public` and `mount` are keywords.
-/

@[expose] public section

namespace PolyFunServer.Api.DSL

/-- Prepend a path segment or request extractor onto an endpoint or sub-API (re-export of
`PolyFunServer.Api.Notation` at lower priority to avoid ambiguity when both are open). -/
scoped infixr:65 (priority := low) " :> " => PolyFunServer.Api.ApiPrefix.prepend

/-- Combine two endpoints or APIs as route alternatives, or handlers/clients via `AltPair`
(re-export of `PolyFunServer.Api.Notation` at lower priority). -/
scoped syntax (name := dslApiAlt) (priority := low) term:61 " :<|> " term:60 : term

/-- Try elaborating `t` as a predicate `S → Bool`; on failure, elaborate `when% | t`. -/
syntax (name := whenAutoGuard) "whenAuto%" term : term

/-- Apply a transition builder `fn` (`consume`, `consumeOnOkOpt`, `spawn`, `spawnOnOkOpt`)
under a 0-capture `| when` guard, synthesizing `ep`'s response typeclass first so `cb` gets
a concrete expected type whether written 1-arg (`fun r ↦ ...`), 0-arg (`.closed`), or 2-arg. -/
syntax (name := unitTransTerm) "unitTrans%" ident term:max term:max term : term

/-- HTTP verb keyword accepted by `routes` declarations. -/
declare_syntax_cat apiMethod
/-- HTTP `GET` verb. -/
scoped syntax "GET" : apiMethod
/-- HTTP `POST` verb. -/
scoped syntax "POST" : apiMethod
/-- HTTP `PUT` verb. -/
scoped syntax "PUT" : apiMethod
/-- HTTP `PATCH` verb. -/
scoped syntax "PATCH" : apiMethod
/-- HTTP `DELETE` verb. -/
scoped syntax "DELETE" : apiMethod

/-- Path segment syntax inside a `routes` declaration (`"lit"`, `:id : T`, `*rest : T`). -/
declare_syntax_cat apiPathSeg
/-- Static literal path segment. -/
scoped syntax str : apiPathSeg
/-- Typed single-segment capture `:name : T`. -/
scoped syntax ":" ident ":" term:max : apiPathSeg
/-- Typed trailing catch-all capture `*name : T`. -/
scoped syntax "*" ident ":" term:max : apiPathSeg

/-- Optional modifier clause on an endpoint inside `routes`. -/
declare_syntax_cat apiRouteMod
/-- Predicate, single/multi-pattern, or prism state guard (`| when pat₁ [| pat₂]* [=> rhs]`). -/
scoped syntax (name := apiWhenMod) "| " &"when" term
  (atomic("| " notFollowedBy(
    &"when" <|> &"guard" <|> &"consume" <|> &"consumeWithParams" <|>
    &"consumeOnOk" <|> &"spawn" <|> &"spawnWithParams" <|>
    &"spawnOnOk" <|> &"refine" <|> &"summary" <|>
    &"tag" <|> &"rateCost" <|> &"noRateLimit")) term)*
  (" => " term)? : apiRouteMod
/-- Prism state guard (`ApiSpec.guard` / `ApiSpec.guardStay` / `ApiSpec.focusBorrow`). -/
scoped syntax "| " &"guard" term : apiRouteMod
/-- Token-consuming state transition (`Endpoint.consume`). -/
scoped syntax "| " &"consume" term : apiRouteMod
/-- Parameter-aware token-consuming transition (`Endpoint.consumeWithParams`). -/
scoped syntax "| " &"consumeWithParams" term : apiRouteMod
/-- Fallible token-consuming transition staying in place on `.error` (`Endpoint.consumeOnOk`, or
`Endpoint.consumeOnOkOpt` under a guard). -/
scoped syntax "| " &"consumeOnOk" term : apiRouteMod
/-- Token-spawning child transition (`Endpoint.spawn`). -/
scoped syntax "| " &"spawn" term : apiRouteMod
/-- Parameter-aware token-spawning transition (`Endpoint.spawnWithParams`). -/
scoped syntax "| " &"spawnWithParams" term : apiRouteMod
/-- Fallible token-spawning transition staying in place on `.error` (`Endpoint.spawnOnOk`, or
`Endpoint.spawnOnOkOpt` under a guard). -/
scoped syntax "| " &"spawnOnOk" term : apiRouteMod
/-- Dependent response predicate refinement (`Endpoint.refine`). -/
scoped syntax "| " &"refine" term : apiRouteMod
/-- Human-readable endpoint summary (`Endpoint.withSummary`). -/
scoped syntax "| " &"summary" str : apiRouteMod
/-- Repeatable endpoint tag (`Endpoint.withTag`). -/
scoped syntax "| " &"tag" str : apiRouteMod
/-- Explicit per-endpoint rate-limit cost (`Endpoint.withRateCost`). -/
scoped syntax "| " &"rateCost" term : apiRouteMod
/-- Exempt endpoint from rate limiting (`Endpoint.withoutRateLimit`). -/
scoped syntax "| " &"noRateLimit" : apiRouteMod

/-- Optional state-optic wrapper on a `mount` or `group` item inside `routes`. -/
declare_syntax_cat apiMountOpt
/-- Read-only state borrow scoping (`FocusedBorrow`). -/
scoped syntax "| " &"borrow" term:max : apiMountOpt
/-- Unlawful transition scoping (`FocusedTransition`). -/
scoped syntax "| " &"focusTransition" term:max term:max : apiMountOpt
/-- Lawful affine optic scoping (`Focused`). -/
scoped syntax "| " &"focus" term:max term:max term:max : apiMountOpt
/-- Inline prism borrow scoping: `| when .active u => u`. -/
scoped syntax (name := apiMountWhenOpt) "| " &"when" term
  (atomic("| " notFollowedBy(&"borrow" <|> &"focusTransition" <|> &"focus" <|> &"when")) term)*
  " => " term : apiMountOpt

/-- Optional state-optic wrapper on an inline `group` item (reuses `apiMountOpt`). -/
declare_syntax_cat apiGroupOpt
/-- Reuse any `apiMountOpt` on `group`. -/
scoped syntax apiMountOpt : apiGroupOpt

end PolyFunServer.Api.DSL

end

public meta section

namespace PolyFunServer.Api.DSL

/-- Non-reserved `group` keyword accepted even where `ident` is also valid. -/
def groupKw : Lean.Parser.Parser := Lean.Parser.nonReservedSymbol "group" true

/-- Non-reserved `session` keyword accepted even where `ident` is also valid. -/
def sessionKw : Lean.Parser.Parser := Lean.Parser.nonReservedSymbol "session" true

end PolyFunServer.Api.DSL

end

@[expose] public section

namespace PolyFunServer.Api.DSL

/-- Single endpoint, mounted sub-group, or inline nested `group` item inside a `routes` block. -/
declare_syntax_cat apiRouteItem
/-- Endpoint entry: `name : METHOD seg₁ / seg₂ [ext₁, ext₂] => Resp (| mod)*`. -/
scoped syntax (name := apiEndpointItem) (docComment)? ident " : " apiMethod
  sepBy(apiPathSeg, "/")
  ("[" sepBy(term, ",") "]")?
  " => " term
  (apiRouteMod)* : apiRouteItem
/-- Mounted sub-group entry: `mount name (at "a" / "b")? (| opt)? => Group`. -/
scoped syntax (name := apiMountItem) (docComment)? "mount " ident
  (&"at" sepBy1(str, "/"))?
  (apiMountOpt)?
  " => " term : apiRouteItem
/-- Inline nested route group: `group name ((S))? (at "a" / "b")? (| opt)? where items`. -/
scoped syntax (name := apiGroupItem) (docComment)? groupKw ident
  ("(" term:26 (" -> " term)? ")")?
  (&"at" sepBy1(str, "/"))?
  (apiGroupOpt)?
  " where"
  colGt withPosition((colGe apiRouteItem)+) : apiRouteItem

/-- Declarative route-group command generating a `RouteGroup` structure plus `.routes`, `.api`,
and `.verified` declarations tagged `@[api_spec_simp]` where appropriate. -/
scoped syntax (name := routesCmd) (docComment)? (Lean.Parser.Command.visibility)?
  "routes " ident ("(" term:26 (" -> " term)? ")")? " where"
  (colGt withPosition((colGe apiRouteItem)+))? : command

/-- Entry inside a `service` block (`| public :=`, `| session :=`, inline blocks, or routes). -/
declare_syntax_cat apiServiceItem
/-- Stateless public API binding. -/
scoped syntax (name := apiSvcPubBind) "| " "public" " := " term : apiServiceItem
/-- Stateful session API binding. -/
scoped syntax (name := apiSvcSessBind) "| " &"session" " := " term : apiServiceItem
/-- Inline stateless public route block. -/
scoped syntax (name := apiSvcPubBlock) "public" " where"
  colGt withPosition((colGe apiRouteItem)+) : apiServiceItem
/-- Single inline stateless public route item (`public health : GET "health" => PlainText`). -/
scoped syntax (name := apiSvcPubItem) (docComment)? "public " notFollowedBy("where") apiRouteItem :
  apiServiceItem
/-- Inline stateful session route block. -/
scoped syntax (name := apiSvcSessBlock) sessionKw " where"
  colGt withPosition((colGe apiRouteItem)+) : apiServiceItem
/-- Direct route item inside `service` (session if `(S, init)` given, else public). -/
scoped syntax (name := apiSvcDirectItem) apiRouteItem : apiServiceItem

/-- Declarative verified-service command generating a `VerifiedService` with all lawfulness,
well-formedness, borrow-safety, and disjointness proofs discharged automatically. -/
scoped syntax (name := serviceCmd) (docComment)? (Lean.Parser.Command.visibility)?
  "service " ident ("(" term ", " term ")")? " where"
  withPosition((colGe apiServiceItem)*) : command

end PolyFunServer.Api.DSL

end

public meta section

namespace PolyFunServer.Api.DSL

open Lean Elab Command Term

/-- Elaborator for the `DSL` re-export of `:<|>`, forwarding to `Notation.elabApiAlt`. -/
@[term_elab PolyFunServer.Api.DSL.dslApiAlt]
def elabDslApiAlt : TermElab := fun stx expectedType? =>
  match stx with
  | `($l :<|> $r) =>
    PolyFunServer.Api.Notation.elabApiAlt
      (Syntax.node stx.getHeadInfo ``PolyFunServer.Api.Notation.apiAlt
        #[l.raw, stx.getArg 1, r.raw])
      expectedType?
  | _ => throwUnsupportedSyntax

/-- Term elaborator for `whenAuto% t`, trying predicate elaboration before `when% | t`. -/
@[term_elab PolyFunServer.Api.DSL.whenAutoGuard]
def elabWhenAutoGuard : TermElab := fun stx expectedType? => do
  match stx with
  | `(whenAuto% $t:term) =>
    let (withoutCA, withCA) ← PolyFunServer.Api.SpecInternal.mkWhenGuardTerms #[t]
    PolyFunServer.Api.SpecInternal.elabWithFallbackM t
      (PolyFunServer.Api.SpecInternal.elabWithFallback withoutCA withCA expectedType?)
      expectedType?
  | _ => throwUnsupportedSyntax

/-- Term elaborator for `unitTrans% fn ep sOut cb`: synthesizes `ep`'s response typeclass first
so `cb` receives a concrete expected type for 1-arg (`fun r ↦ ...`), 0-arg (`.closed`), or
2-arg callbacks. -/
@[term_elab PolyFunServer.Api.DSL.unitTransTerm]
def elabUnitTrans : TermElab := fun stx expectedType? => do
  match stx with
  | `(unitTrans% $fn:ident $ep:term $sOut:term $cb:term) =>
    let lamStx ← `(fun cb ↦
      $fn (S_in := PUnit) (S_out := PUnit) (S_out' := $sOut)
        ($ep : PolyFunServer.Api.Endpoint PUnit PUnit) cb)
    let fExpr ← instantiateMVars (← withoutErrToSorry <| withSynthesize <| elabTerm lamStx none)
    let cbTy ← match fExpr with
      | .lam _ d _ _ => pure d
      | _ =>
        match ← Meta.whnf (← Meta.inferType fExpr) with
        | .forallE _ d _ _ => pure d
        | t => throwErrorAt stx "unitTrans%: expected function type, got {t}"
    let oneArg ← `(fun (_ : PUnit) ↦ $cb)
    let zeroArg ← `(fun (_ : PUnit) _ ↦ $cb)
    let zeroArg3 ← `(fun (_ : PUnit) _ _ ↦ $cb)
    let cbExpr ←
      if cb.raw.isOfKind ``Lean.Parser.Term.fun then
        PolyFunServer.Api.SpecInternal.elabWithFallback cb oneArg (some cbTy)
      else
        PolyFunServer.Api.SpecInternal.elabWithFallbackM oneArg
          (PolyFunServer.Api.SpecInternal.elabWithFallbackM zeroArg
            (PolyFunServer.Api.SpecInternal.elabWithFallback zeroArg3 cb (some cbTy))
            (some cbTy))
          (some cbTy)
    let res := match fExpr with
      | .lam _ _ body _ => body.instantiate1 cbExpr
      | _ => mkApp fExpr cbExpr
    ensureHasType expectedType? res
  | _ => throwUnsupportedSyntax

/-- Guard mode attached to an endpoint via `| when` or `| guard`. -/
private inductive GuardKind where
  | pred (isAuto : Bool) (pats : Array Term)
  | prism (term : Term)

/-- Parsed endpoint modifier clauses ensuring uniqueness and clean error reporting. -/
private structure RouteMods where
  guard? : Option (Syntax × GuardKind) := none
  trans? : Option (Syntax × Name × Term) := none
  refine? : Option Term := none
  summary? : Option (TSyntax `str) := none
  tags : Array (TSyntax `str) := #[]
  rate? : Option (Syntax × Option Term) := none

/-- Map an `apiMethod` syntax node to the corresponding unified verb constructor. -/
private def methodToVerb : TSyntax `apiMethod → CommandElabM Term
  | `(apiMethod| GET) => `(PolyFunServer.Api.Get)
  | `(apiMethod| POST) => `(PolyFunServer.Api.Post)
  | `(apiMethod| PUT) => `(PolyFunServer.Api.Put)
  | `(apiMethod| PATCH) => `(PolyFunServer.Api.Patch)
  | `(apiMethod| DELETE) => `(PolyFunServer.Api.Delete)
  | stx => throwErrorAt stx "unknown HTTP method"

/-- Split a slash-delimited path literal (e.g. `"/auth/public-keys"`, `"/"`) into static segments,
rejecting interior or trailing empty segments (`"a//b"`, `"/auth/"`, `"//"`). -/
private def splitPathLiteral (stx : TSyntax `str) : CommandElabM (Array (TSyntax `str)) := do
  let raw := stx.getString
  if raw.isEmpty || raw == "/" then return #[]
  let body := if raw.startsWith "/" then (raw.drop 1).toString else raw
  let parts := body.splitOn "/"
  if parts.any String.isEmpty then
    throwErrorAt stx s!"invalid path literal \"{raw}\": empty path segment"
  return parts.toArray.map Syntax.mkStrLit

/-- Convert an `apiPathSeg` syntax node into zero or more `RequestPart` / literal prefix terms. -/
private def pathSegToTerms : TSyntax `apiPathSeg → CommandElabM (Array Term)
  | `(apiPathSeg| $s:str) => return (← splitPathLiteral s).map (⟨·.raw⟩)
  | `(apiPathSeg| : $name:ident : $ty:term) =>
    return #[← `(PolyFunServer.Api.Capture $(Syntax.mkStrLit name.getId.toString) $ty)]
  | `(apiPathSeg| * $name:ident : $ty:term) =>
    return #[← `(PolyFunServer.Api.CaptureAll $(Syntax.mkStrLit name.getId.toString) $ty)]
  | stx => throwErrorAt stx "invalid path segment"

/-- Record a transition modifier, rejecting duplicates. -/
private def setTrans (m : RouteMods) (stx : Syntax) (fn : Name) (t : Term) :
    CommandElabM RouteMods := do
  if m.trans?.isSome then throwErrorAt stx "duplicate transition modifier on route"
  return { m with trans? := some (stx, fn, t) }

/-- Build a `prism%` term matching `pats` and returning `rhs`. -/
private def mkPrismTerm (pats : Array Term) (rhs : Term) : CommandElabM Term :=
  `(prism% | $[$pats:term]|* => $rhs)

/-- Parse one `| when ...` modifier syntax node into a `GuardKind`. -/
private def parseWhenMod (stx : Syntax) : CommandElabM GuardKind := do
  let args := stx.getArgs
  let first : Term := ⟨args[2]!⟩
  let extras : Array Term := args[3]!.getArgs.map fun n ↦ ⟨n.getArg 1⟩
  let pats := #[first] ++ extras
  let rhsNode := args[4]!
  if !rhsNode.isNone then
    return .prism (← mkPrismTerm pats ⟨rhsNode.getArg 1⟩)
  return .pred (pats.size == 1) pats

/-- Parse a single `apiRouteMod` into `RouteMods`. -/
private def applyRouteMod (out : RouteMods) (mod : TSyntax `apiRouteMod) :
    CommandElabM RouteMods := do
  if mod.raw.getKind == ``apiWhenMod then
    if out.guard?.isSome then throwErrorAt mod "duplicate guard modifier on route"
    return { out with guard? := some (mod.raw, ← parseWhenMod mod.raw) }
  match mod with
  | `(apiRouteMod| | guard $t:term) =>
    if out.guard?.isSome then throwErrorAt mod "duplicate guard modifier on route"
    return { out with guard? := some (mod.raw, .prism t) }
  | `(apiRouteMod| | consume $t:term) => setTrans out mod.raw ``Endpoint.consume t
  | `(apiRouteMod| | consumeWithParams $t:term) =>
    setTrans out mod.raw ``Endpoint.consumeWithParams t
  | `(apiRouteMod| | consumeOnOk $t:term) => setTrans out mod.raw ``Endpoint.consumeOnOk t
  | `(apiRouteMod| | spawn $t:term) => setTrans out mod.raw ``Endpoint.spawn t
  | `(apiRouteMod| | spawnWithParams $t:term) =>
    setTrans out mod.raw ``Endpoint.spawnWithParams t
  | `(apiRouteMod| | spawnOnOk $t:term) => setTrans out mod.raw ``Endpoint.spawnOnOk t
  | `(apiRouteMod| | refine $t:term) =>
    if out.refine?.isSome then throwErrorAt mod "duplicate `refine` modifier on route"
    return { out with refine? := some t }
  | `(apiRouteMod| | summary $s:str) =>
    if out.summary?.isSome then throwErrorAt mod "duplicate `summary` modifier on route"
    return { out with summary? := some s }
  | `(apiRouteMod| | tag $s:str) => return { out with tags := out.tags.push s }
  | `(apiRouteMod| | rateCost $c:term) =>
    if out.rate?.isSome then throwErrorAt mod "duplicate rate-limit modifier on route"
    return { out with rate? := some (mod.raw, some c) }
  | `(apiRouteMod| | noRateLimit) =>
    if out.rate?.isSome then throwErrorAt mod "duplicate rate-limit modifier on route"
    return { out with rate? := some (mod.raw, none) }
  | stx => throwErrorAt stx "invalid route modifier"

/-- Parse all modifier clauses attached to a route endpoint item. -/
private def parseRouteMods (mods : Array (TSyntax `apiRouteMod)) : CommandElabM RouteMods :=
  mods.foldlM applyRouteMod {}

/-- Attach a docstring to `declName` (respecting `private` visibility) if not yet documented. -/
private def attachDoc (isPriv : Bool) (targetName : Name) (doc : String) : CommandElabM Unit := do
  let env ← getEnv
  let fullName := if isPriv then mkPrivateName env targetName else targetName
  if env.contains fullName && (← findDocString? env fullName).isNone then
    addDocStringCore fullName doc

/-- Resolve an optional user `docComment` node into a plain string with a default fallback. -/
private def docText (doc? : Option (TSyntax `Lean.Parser.Command.docComment)) (fallback : String) :
    String :=
  match doc? with | some d => TSyntax.getDocString d | none => fallback

/-- Apply metadata modifiers (`refine`, `summary`, `tag`, `rateCost`, `noRateLimit`,
transition). -/
private def applyEndpointModifiers (sOut : Term) (base : Term) (mods : RouteMods) :
    CommandElabM (Term × Bool) := do
  let mut expr := base
  if let some p := mods.refine? then
    expr ← `(PolyFunServer.Api.Endpoint.refine $expr $p)
  if let some s := mods.summary? then
    expr ← `(PolyFunServer.Api.Endpoint.withSummary $s $expr)
  for t in mods.tags do
    expr ← `(PolyFunServer.Api.Endpoint.withTag $t $expr)
  if let some (_, cost?) := mods.rate? then
    expr ← match cost? with
      | some c => `(PolyFunServer.Api.Endpoint.withRateCost $c $expr)
      | none => `(PolyFunServer.Api.Endpoint.withoutRateLimit $expr)
  let mut isStay := false
  if let some (_, fn, t) := mods.trans? then
    let useOpt := mods.guard?.isSome &&
      (fn == ``Endpoint.consumeOnOk || fn == ``Endpoint.spawnOnOk)
    let effFn := if !useOpt then fn
      else if fn == ``Endpoint.consumeOnOk then ``Endpoint.consumeOnOkOpt
      else ``Endpoint.spawnOnOkOpt
    let isPredGuard := match mods.guard? with | some (_, .pred _ _) => true | _ => false
    let needsUnit := isPredGuard &&
      (effFn == ``Endpoint.consume || effFn == ``Endpoint.consumeWithParams ||
       effFn == ``Endpoint.consumeOnOk || effFn == ``Endpoint.consumeOnOkOpt ||
       effFn == ``Endpoint.spawn || effFn == ``Endpoint.spawnWithParams ||
       effFn == ``Endpoint.spawnOnOk || effFn == ``Endpoint.spawnOnOkOpt)
    isStay := useOpt
    if needsUnit then
      expr ← `(unitTrans% $(mkCIdent effFn) ($expr) ($sOut) $t)
    else
      expr ← `($(mkCIdent effFn) $expr $t)
  return (expr, isStay)

/-- Wrap an endpoint expression in `ApiSpec.when*` / `guard*` / `focusBorrow` per `mods.guard?`. -/
private def wrapEndpointGuard (sIn sOut : Term) (isEndo : Bool)
    (expr : Term) (isStay : Bool) (mods : RouteMods) : CommandElabM (Term × Term) := do
  match mods.guard? with
  | none =>
    return (← `(PolyFunServer.Api.Endpoint $sIn $sOut), expr)
  | some (gStx, gk) =>
    if !isEndo then
      throwErrorAt gStx "`| when` / `| guard` requires an endomorphic `routes Name (S)`"
    let mkPred (isAuto : Bool) (pats : Array Term) :=
      match isAuto, pats with | true, #[p0] => `(whenAuto% $p0) | _, _ => `(when% $[| $pats:term]*)
    let wrap ← match gk, isStay, mods.trans? with
      | .pred isAuto pats, true, _ =>
        `(PolyFunServer.Api.ApiSpec.whenStay $(← mkPred isAuto pats)
            (.ep ($expr : PolyFunServer.Api.Endpoint PUnit (Option $sOut))))
      | .pred isAuto pats, false, some _ =>
        `(PolyFunServer.Api.ApiSpec.when $(← mkPred isAuto pats)
            (.ep ($expr : PolyFunServer.Api.Endpoint PUnit $sOut)))
      | .pred isAuto pats, false, none =>
        `(PolyFunServer.Api.ApiSpec.focusBorrow
            (fun s ↦ if $(← mkPred isAuto pats) s then some PUnit.unit else none)
            (.ep ($expr : PolyFunServer.Api.Endpoint PUnit PUnit)))
      | .prism gTerm, true, _ => `(PolyFunServer.Api.ApiSpec.guardStay $gTerm (.ep <| $expr))
      | .prism gTerm, false, some _ => `(PolyFunServer.Api.ApiSpec.guard $gTerm (.ep <| $expr))
      | .prism gTerm, false, none =>
        `(PolyFunServer.Api.ApiSpec.focusBorrow $gTerm (.ep <| $expr))
    return (← `(PolyFunServer.Api.ApiSpec $sIn $sOut), wrap)

/-- Build the endpoint term and field type (`Endpoint` or `ApiSpec`) from parsed parts. -/
private def buildEndpointField (sIn sOut : Term) (isEndo : Bool) (name : Ident)
    (doc? : Option (TSyntax `Lean.Parser.Command.docComment))
    (meth : TSyntax `apiMethod) (segs : Array (TSyntax `apiPathSeg))
    (exts : Array Term) (resp : Term) (mods : RouteMods) :
    CommandElabM (TSyntax ``Lean.Parser.Command.structSimpleBinder × Name × String) := do
  let mut expr ← `($(← methodToVerb meth) $resp)
  for ext in exts.reverse do
    expr ← `(PolyFunServer.Api.ApiPrefix.prepend $ext $expr)
  for seg in segs.reverse do
    for part in (← pathSegToTerms seg).reverse do
      expr ← `(PolyFunServer.Api.ApiPrefix.prepend $part $expr)
  let (expr', isStay) ← applyEndpointModifiers sOut expr mods
  let (fldTy, fldVal) ← wrapEndpointGuard sIn sOut isEndo expr' isStay mods
  let binder ← `(Lean.Parser.Command.structSimpleBinder| $name:ident : $fldTy := $fldVal)
  return (binder, name.getId, docText doc? s!"Route `{name.getId}`.")

/-- Wrap a mount/group type and value in `PrefixedPath` for `atSegs?`. -/
private def wrapPrefixedPath (atSegs? : Option (Array (TSyntax `str)))
    (innerTy innerVal : Term) : CommandElabM (Term × Term) := do
  match atSegs? with
  | none => return (innerTy, innerVal)
  | some segs =>
    let mut flat : Array (TSyntax `str) := #[]
    for seg in segs do flat := flat ++ (← splitPathLiteral seg)
    if flat.isEmpty then return (innerTy, innerVal)
    return (← `(PolyFunServer.Api.PrefixedPath $innerTy), ← `(⟨[$flat,*], $innerVal⟩))

/-- Parse an `apiMountWhenOpt` syntax node into a `prism%` term. -/
private def parseMountWhenPrism (opt : Syntax) : CommandElabM Term :=
  let first : Term := ⟨opt.getArg 2⟩
  let extras : Array Term := opt.getArg 3 |>.getArgs.map fun n ↦ ⟨n.getArg 1⟩
  mkPrismTerm (#[first] ++ extras) ⟨opt.getArg 5⟩

/-- Apply an `apiMountOpt` wrapper around route group `grp`. -/
private def wrapMountOpt (sIn sOut : Term) (isEndo : Bool) (opt? : Option (TSyntax `apiMountOpt))
    (grp : Term) : CommandElabM (Term × Term) := do
  match opt? with
  | none => return (grp, ← `({}))
  | some opt =>
    if opt.raw.getKind == ``apiMountWhenOpt then
      if !isEndo then throwErrorAt opt "`| when` requires an endomorphic `routes Name (S)`"
      let prev ← parseMountWhenPrism opt.raw
      return (← `(PolyFunServer.Api.FocusedBorrow $sIn $grp), ← `(⟨$prev, {}⟩))
    match opt with
    | `(apiMountOpt| | borrow $prev:term) =>
      if !isEndo then throwErrorAt opt "`| borrow` requires an endomorphic `routes Name (S)`"
      return (← `(PolyFunServer.Api.FocusedBorrow $sIn $grp), ← `(⟨$prev, {}⟩))
    | `(apiMountOpt| | focusTransition $prev:term $upd:term) =>
      return (← `(PolyFunServer.Api.FocusedTransition $sIn $sOut $grp), ← `(⟨$prev, $upd, {}⟩))
    | `(apiMountOpt| | focus $prev:term $upd:term $gp:term) =>
      if !isEndo then throwErrorAt opt "`| focus` requires an endomorphic `routes Name (S)`"
      return (← `(PolyFunServer.Api.Focused $sIn $grp), ← `(⟨$prev, $upd, $gp, {}⟩))
    | stx => throwErrorAt stx "invalid mount option"

/-- Extract optional child syntax node from an `optional(...)` wrapper node. -/
private def getOptSyntax? (stx : Syntax) : Option Syntax :=
  if stx.isNone then none else some stx[0]

/-- Return `true` when `vis?` specifies `private`, or when omitted in a non-public `module`. -/
private def isPrivateVis (vis? : Option (TSyntax ``Lean.Parser.Command.visibility)) :
    CommandElabM Bool := do
  match vis? with
  | some v =>
    match v with
    | `(Lean.Parser.Command.visibility| private) => return true
    | _ => return false
  | none => return (← getEnv).header.isModule && !(← getScope).isPublic

/-- Resolve the full declaration name for `id`, stripping a leading `_root_` prefix if present. -/
private def resolveDeclName (id : Ident) : CommandElabM Name := do
  let nm := id.getId
  if nm.getRoot == `_root_ then return nm.replacePrefix `_root_ .anonymous
  return (← getCurrNamespace) ++ nm

/-- Parse optional `(S_in [-> S_out])` state header node. -/
private def parseStateHeader (optNode : Syntax) : CommandElabM (Term × Term × Bool) := do
  if optNode.isNone then return (← `(PUnit), ← `(PUnit), true)
  let a : Term := ⟨optNode.getArg 1⟩
  let tail := optNode.getArg 2
  if tail.isNone then return (a, a, true)
  return (a, ⟨tail.getArg 1⟩, false)

/-- Emit `toApiSpec`, `HasApiSpec`, `Record`, and `RouteGroup` for an empty `routes` block. -/
private def elabEmptyRouteGroup (vis? : Option (TSyntax ``Lean.Parser.Command.visibility))
    (isPriv : Bool) (name : Ident) (fullStruct : Name) (sIn sOut : Term) :
    CommandElabM Unit := do
  let rToApi := mkIdent (`_root_ ++ fullStruct ++ `toApiSpec)
  let rRec := mkIdent (`_root_ ++ fullStruct ++ `Record)
  let usedLevels := ((← getLevelNames).map (·.toString)).toArray
  let vId := mkIdent (Name.mkSimple (PolyFunServer.Schema.Deriving.freshName usedLevels "v"))
  elabCommand (← `(@[api_spec_simp] $[$vis?:visibility]? def $rToApi (_ : $name) :
    PolyFunServer.Api.ApiSpec $sIn $sOut := PolyFunServer.Api.ApiSpec.empty))
  attachDoc isPriv (fullStruct ++ `toApiSpec) s!"Compiled `ApiSpec` for `{name.getId}`."
  elabCommand (← `($[$vis?:visibility]? instance :
    PolyFunServer.Api.HasApiSpec $name $sIn $sOut where toApiSpec := $rToApi))
  elabCommand (← `(universe $vId in $[$vis?:visibility]? abbrev $rRec (_ : $name)
    (_ : ∀ {A B : Type}, PolyFunServer.Api.StateOptic $sIn $sOut A B →
      PolyFunServer.Api.Endpoint A B → Type $vId) : Type $vId := PUnit))
  attachDoc isPriv (fullStruct ++ `Record) s!"Named record view for `{name.getId}`."
  elabCommand (← `(universe $vId in @[reducible] $[$vis?:visibility]? instance :
    PolyFunServer.Api.RouteGroup.{$vId} $name $sIn $sOut where
      Record := $rRec.{$vId}
      toAlt := fun _ ↦ PUnit.unit
      ofAlt := fun _ ↦ PUnit.unit
      toAlt_ofAlt := fun x ↦ by cases x; rfl
      ofAlt_toAlt := fun r ↦ by cases r; rfl))

/-- Reject route field names that would collide with generated `routes` declarations. -/
private def checkReservedRouteNames (structName : Ident) (extra : List Name)
    (elaborated : Array (TSyntax ``Lean.Parser.Command.structSimpleBinder × Name × String)) :
    CommandElabM Unit := do
  let reserved : List Name := [`routes, `api, `verified, `toApiSpec, `Record] ++ extra
  for (_, fn, _) in elaborated do
    if reserved.contains fn then
      throwErrorAt structName
        s!"route name `{fn}` collides with generated declaration `{structName.getId}.{fn}`"

/-- Infer the child state type `C` from a prism `prev : sIn → Option C`. -/
private def inferPrismChildType (sIn prev : Term) : CommandElabM Term := do
  liftTermElabM do
    let savedLog ← Core.getMessageLog
    Core.resetMessageLog
    let (sub, hasErrors) ← try
      let sInE ← Term.elabTerm sIn (some (mkSort Level.one))
      let subM ← Meta.mkFreshExprMVar (some (mkSort Level.one))
      let optSub ← Meta.mkAppM ``Option #[subM]
      let expTy := Expr.forallE `s sInE optSub .default
      let _ ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm prev (some expTy)
      pure (← instantiateMVars subM, (← Core.getMessageLog).hasErrors)
    finally
      Core.setMessageLog (savedLog.append (← Core.getMessageLog))
    if sub.hasMVar && !hasErrors then
      throwErrorAt prev "could not infer focused state type for `group`; write `group name (S)`"
    if sub.hasMVar then throwAbortTerm
    PolyFunServer.Schema.Deriving.exprToTerm sub

/-- Parse a `group` option node into `(isWhen, rawOpt, optPrismPrev?)`. -/
private def parseGroupOpt (opt? : Option Syntax) :
    CommandElabM (Option (Bool × Syntax × Option Term)) := do
  match opt? with
  | none => return none
  | some opt =>
    let inner := opt.getArg 0
    if inner.getKind == ``apiMountWhenOpt then
      return some (true, inner, some (← parseMountWhenPrism inner))
    match (⟨inner⟩ : TSyntax `apiMountOpt) with
    | `(apiMountOpt| | borrow $prev:term)
    | `(apiMountOpt| | focus $prev:term $_ $_) => return some (false, inner, some prev)
    | _ => return some (false, inner, none)

/-- Emit `Name.Server`, `Name.Policies`, `HasVerifiedRoutes`, and (when stateless & `Http`
imported) `Name.{client,loopbackClient,testClient}`. -/
private def emitVerifiedExtras (vis? : Option (TSyntax ``Lean.Parser.Command.visibility))
    (isPriv : Bool) (name rName vName : Ident) (fullStruct : Name)
    (sIn sOut : Term) (isStateless : Bool) : CommandElabM Unit := do
  let srvId := mkIdent (`_root_ ++ fullStruct ++ `Server)
  let polId := mkIdent (`_root_ ++ fullStruct ++ `Policies)
  elabCommand (← `($[$vis?:visibility]? abbrev $srvId (m : Type → Type) : Type :=
    PolyFunServer.Api.RouteGroup.Server m $rName))
  attachDoc isPriv (fullStruct ++ `Server) s!"Server handler bundle for `{name.getId}`."
  elabCommand (← `($[$vis?:visibility]? abbrev $polId (P : Type) : Type :=
    PolyFunServer.Api.RouteGroup.Policies P $rName))
  attachDoc isPriv (fullStruct ++ `Policies) s!"Policy table bundle for `{name.getId}`."
  elabCommand (← `($[$vis?:visibility]? instance :
    PolyFunServer.Api.HasVerifiedRoutes $name $sIn $sOut := ⟨$vName⟩))
  if isStateless && (← getEnv).contains `PolyFunServer.Http.HttpClient.forRoutes then
    let cliId := mkIdent (`_root_ ++ fullStruct ++ `client)
    let lbId := mkIdent (`_root_ ++ fullStruct ++ `loopbackClient)
    let tcId := mkIdent (`_root_ ++ fullStruct ++ `testClient)
    let httpCli := mkCIdent `PolyFunServer.Http.HttpClient
    let httpCliFn := mkCIdent `PolyFunServer.Http.HttpClient.forRoutes
    let lbFn := mkCIdent `PolyFunServer.Http.HttpClient.loopback
    let ofAppFn := mkCIdent `PolyFunServer.Http.HttpClient.ofApp
    let httpApp := mkCIdent `PolyFunServer.Http.HttpApp
    let pubCli := mkCIdent `PolyFunServer.Http.PublicClient
    elabCommand (← `($[$vis?:visibility]? def $cliId (http : $httpCli) : $pubCli $rName :=
      $httpCliFn http $rName))
    attachDoc isPriv (fullStruct ++ `client) s!"Flat public HTTP client for `{name.getId}`."
    elabCommand (← `($[$vis?:visibility]? def $lbId (port : UInt16) : $pubCli $rName :=
      $cliId ($lbFn port)))
    attachDoc isPriv (fullStruct ++ `loopbackClient)
      s!"Loopback public HTTP client for `{name.getId}`."
    elabCommand (← `($[$vis?:visibility]? def $tcId (app : $httpApp) : IO ($pubCli $rName) :=
      $cliId <$> $ofAppFn app))
    attachDoc isPriv (fullStruct ++ `testClient)
      s!"In-memory public test client for `{name.getId}`."

mutual
/-- Elaborate a single `apiRouteItem` into a structure field binder and docstring entry. -/
private partial def elabRouteItem (vis? : Option (TSyntax ``Lean.Parser.Command.visibility))
    (isPriv : Bool) (parentFull : Name) (sIn sOut : Term) (isEndo : Bool)
    (stx : TSyntax `apiRouteItem) :
    CommandElabM (TSyntax ``Lean.Parser.Command.structSimpleBinder × Name × String) := do
  let args := stx.raw.getArgs
  if stx.raw.getKind == ``apiEndpointItem then
    let doc? := (getOptSyntax? args[0]!).map (⟨·⟩)
    let extArr : Array Term :=
      if args[5]!.isNone then #[] else args[5]!.getArg 1 |>.getSepArgs.map (⟨·⟩)
    let mods ← parseRouteMods (args[8]!.getArgs.map (⟨·⟩))
    buildEndpointField sIn sOut isEndo ⟨args[1]!⟩ doc? ⟨args[3]!⟩
      (args[4]!.getSepArgs.map (⟨·⟩)) extArr ⟨args[7]!⟩ mods
  else if stx.raw.getKind == ``apiMountItem then
    let doc? := (getOptSyntax? args[0]!).map (⟨·⟩)
    let name : Ident := ⟨args[2]!⟩
    let atSegs? :=
      if args[3]!.isNone then none else some (args[3]!.getArg 1 |>.getSepArgs.map (⟨·⟩))
    let (innerTy, innerVal) ← wrapMountOpt sIn sOut isEndo ((getOptSyntax? args[4]!).map (⟨·⟩))
      ⟨args[6]!⟩
    let (fldTy, fldVal) ← wrapPrefixedPath atSegs? innerTy innerVal
    return (← `(Lean.Parser.Command.structSimpleBinder| $name:ident : $fldTy := $fldVal),
      name.getId, docText doc? s!"Mounted route group `{name.getId}`.")
  else if stx.raw.getKind == ``apiGroupItem then
    elabGroupItem vis? isPriv parentFull sIn sOut isEndo args
  else
    throwErrorAt stx "invalid route item"

/-- Elaborate an inline nested `group` item by emitting a scoped child `RouteGroup` structure. -/
private partial def elabGroupItem (vis? : Option (TSyntax ``Lean.Parser.Command.visibility))
    (isPriv : Bool) (parentFull : Name) (sIn sOut : Term) (isEndo : Bool) (args : Array Syntax) :
    CommandElabM (TSyntax ``Lean.Parser.Command.structSimpleBinder × Name × String) := do
  let doc? := (getOptSyntax? args[0]!).map (⟨·⟩)
  let name : Ident := ⟨args[2]!⟩
  let parsedOpt ← parseGroupOpt (getOptSyntax? args[5]!)
  if let some (true, inner, _) := parsedOpt then
    if !isEndo then throwErrorAt inner "`| when` requires an endomorphic `routes Name (S)`"
  let (subIn, subOut, subEndo) ← if !args[3]!.isNone then parseStateHeader args[3]!
    else match parsedOpt with
      | some (_, _, some prev) =>
        let cTy ← inferPrismChildType sIn prev
        pure (cTy, cTy, true)
      | _ => pure (sIn, sOut, isEndo)
  let atSegs? :=
    if args[4]!.isNone then none else some (args[4]!.getArg 1 |>.getSepArgs.map (⟨·⟩))
  let subFull := parentFull ++ Name.mkSimple (name.getId.toString ++ "Group")
  let subIdent := mkIdent (`_root_ ++ subFull)
  let _ ← emitRoutesStruct vis? isPriv subIdent subFull subIn subOut subEndo doc?
    (args[7]!.getArgs.map (⟨·⟩)) false false
  let (innerTy, innerVal) : Term × Term ← match parsedOpt with
    | none => pure ((subIdent : Term), ← `({}))
    | some (_, inner, _) => wrapMountOpt sIn sOut isEndo (some ⟨inner⟩) (subIdent : Term)
  let (fldTy, fldVal) ← wrapPrefixedPath atSegs? innerTy innerVal
  return (← `(Lean.Parser.Command.structSimpleBinder| $name:ident : $fldTy := $fldVal),
    name.getId, docText doc? s!"Nested route group `{name.getId}`.")

/-- Emit a route-group structure, `.routes`, `.api`, and optionally `.verified` + extras. -/
private partial def emitRoutesStruct (vis? : Option (TSyntax ``Lean.Parser.Command.visibility))
    (isPriv : Bool) (name : Ident) (fullStruct : Name) (sIn sOut : Term) (isEndo : Bool)
    (doc? : Option (TSyntax `Lean.Parser.Command.docComment))
    (items : Array (TSyntax `apiRouteItem)) (emitVerified isStateless : Bool) :
    CommandElabM (Array Name) := do
  let elaborated ← items.mapM (elabRouteItem vis? isPriv fullStruct sIn sOut isEndo)
  let extraRes := if !emitVerified then []
    else [`Server, `Policies] ++
      (if isStateless then [`client, `loopbackClient, `testClient] else [])
  checkReservedRouteNames name extraRes elaborated
  let fields := elaborated.map (·.1)
  let structCmd ←
    if items.isEmpty then `($[$vis?:visibility]? structure $name : Type 1 where)
    else `($[$vis?:visibility]? structure $name : Type 1 where
             $[$fields]*
             deriving PolyFunServer.Api.RouteGroup)
  elabCommand structCmd
  attachDoc isPriv fullStruct (docText doc? s!"Route group `{name.getId}`.")
  for (_, fn, fdoc) in elaborated do attachDoc isPriv (fullStruct ++ fn) fdoc
  if items.isEmpty then elabEmptyRouteGroup vis? isPriv name fullStruct sIn sOut
  let rName := mkIdent (`_root_ ++ fullStruct ++ `routes)
  let aName := mkIdent (`_root_ ++ fullStruct ++ `api)
  elabCommand (← `(@[api_spec_simp] $[$vis?:visibility]? abbrev $rName : $name := {}))
  attachDoc isPriv (fullStruct ++ `routes) s!"Default `{name.getId}` route-group instance."
  elabCommand (← `(@[api_spec_simp] $[$vis?:visibility]? abbrev $aName :
    PolyFunServer.Api.ApiSpec $sIn $sOut := PolyFunServer.Api.HasApiSpec.toApiSpec $rName))
  attachDoc isPriv (fullStruct ++ `api) s!"Compiled `ApiSpec` for `{name.getId}`."
  if emitVerified then
    let vName := mkIdent (`_root_ ++ fullStruct ++ `verified)
    elabCommand (← `($[$vis?:visibility]? def $vName :
      PolyFunServer.Api.VerifiedRouteGroup $name $sIn $sOut :=
        PolyFunServer.Api.VerifiedRouteGroup.ofGroup $rName))
    attachDoc isPriv (fullStruct ++ `verified) s!"Verified API bundle for `{name.getId}`."
    emitVerifiedExtras vis? isPriv name rName vName fullStruct sIn sOut isStateless
  return elaborated.map (·.2.1)
end

/-- Command elaborator for `routes`. -/
@[command_elab PolyFunServer.Api.DSL.routesCmd]
def elabRoutesCmd : CommandElab := fun stx => do
  let args := stx.getArgs
  if stx.getKind != ``routesCmd then throwUnsupportedSyntax
  let doc? := (getOptSyntax? args[0]!).map (⟨·⟩)
  let vis? := (getOptSyntax? args[1]!).map (⟨·⟩)
  let name : Ident := ⟨args[3]!⟩
  let (sIn, sOut, isEndo) ← parseStateHeader args[4]!
  let items : Array (TSyntax `apiRouteItem) :=
    if args[6]!.isNone then #[] else args[6]!.getArg 0 |>.getArgs.map (⟨·⟩)
  let _ ← emitRoutesStruct vis? (← isPrivateVis vis?) name (← resolveDeclName name)
    sIn sOut isEndo doc? items true args[4]!.isNone

/-- Collected clauses from a `service` declaration body. -/
private structure ServiceBody where
  pubTerm? : Option Term := none
  sessTerm? : Option Term := none
  pubItems : Array (TSyntax `apiRouteItem) := #[]
  sessItems : Array (TSyntax `apiRouteItem) := #[]
  sawPubClause : Bool := false
  sawPubItem : Bool := false
  sawSessClause : Bool := false
  sawDirect : Bool := false

/-- Parse all items inside a `service` declaration body. -/
private def parseServiceBody (hasState : Bool) (items : Array (TSyntax `apiServiceItem)) :
    CommandElabM ServiceBody := do
  let mut out : ServiceBody := {}
  for item in items do
    let (k, args) := (item.raw.getKind, item.raw.getArgs)
    if k == ``apiSvcPubBind || k == ``apiSvcPubBlock then
      if !hasState && out.sawDirect then
        throwErrorAt item "cannot mix direct routes with `public`/`session` clauses in `service`"
      if out.sawPubClause || out.sawPubItem then
        throwErrorAt item "duplicate `public` clause in `service`"
      out := if k == ``apiSvcPubBind then
               { out with pubTerm? := some ⟨args[3]!⟩, sawPubClause := true }
             else { out with pubItems := args[2]!.getArgs.map (⟨·⟩), sawPubClause := true }
    else if k == ``apiSvcPubItem then
      if !hasState then
        throwErrorAt item "`public` prefix requires a stateful `service Name (S, init)` header"
      if out.sawPubClause then throwErrorAt item "duplicate `public` clause in `service`"
      match item with
      | `(apiSvcPubItem| $[$doc?:docComment]? public $ri:apiRouteItem) =>
        let ri' : TSyntax `apiRouteItem :=
          match doc? with
          | some d =>
            if (ri.raw.getArg 0).isNone then
              ⟨ri.raw.setArg 0 (Syntax.node .none nullKind #[d.raw])⟩
            else ri
          | none => ri
        out := { out with pubItems := out.pubItems.push ri', sawPubItem := true }
      | _ => throwErrorAt item "invalid `public` route item"
    else if k == ``apiSvcSessBind || k == ``apiSvcSessBlock then
      if !hasState then
        throwErrorAt item "`session` clause requires a stateful `service Name (S, init)` header"
      if out.sawDirect then
        throwErrorAt item "cannot mix direct routes with `public`/`session` clauses in `service`"
      if out.sawSessClause then throwErrorAt item "duplicate `session` clause in `service`"
      out := if k == ``apiSvcSessBind then
               { out with sessTerm? := some ⟨args[3]!⟩, sawSessClause := true }
             else { out with sessItems := args[2]!.getArgs.map (⟨·⟩), sawSessClause := true }
    else if k == ``apiSvcDirectItem then
      if (!hasState && (out.sawPubClause || out.sawPubItem)) || out.sawSessClause then
        throwErrorAt item "cannot mix direct routes with `public`/`session` clauses in `service`"
      let ri : TSyntax `apiRouteItem := ⟨args[0]!⟩
      out := if hasState then { out with sessItems := out.sessItems.push ri, sawDirect := true }
             else { out with pubItems := out.pubItems.push ri, sawDirect := true }
    else throwErrorAt item "invalid `service` item"
  return out

/-- Build `Record` binders and projections for `emitFlatServiceJoin`. -/
private def mkJoinFieldTerms (fields : Array Name) (g r recV : Ident) (fId vId : Ident) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Command.structSimpleBinder) ×
      Array Term × Array Term) := do
  let binders ← fields.mapM fun fn ↦
    let fi := mkIdent fn
    `(Lean.Parser.Command.structSimpleBinder|
      $fi:ident : PolyFunServer.Api.RouteGroup.Record.{$vId} ($g.$fi) $fId)
  let fromSrc ← fields.mapM fun fn ↦ `($r.$(mkIdent fn))
  let fromRec ← fields.mapM fun fn ↦ `($recV.$(mkIdent fn))
  return (binders, fromSrc, fromRec)

/-- Emit a structure-headed `Inhabited` instance for an inline dual service's `JoinedRecord`. -/
private def emitFlatJoinInhabited (vis? : Option (TSyntax ``Lean.Parser.Command.visibility))
    (vId g1 g2 pId sId jId : Ident) (jFull : Name) (used : Array String) :
    CommandElabM Unit := do
  let pPol := mkIdent (Name.mkSimple (PolyFunServer.Schema.Deriving.freshName used "P"))
  let instId := mkIdent (`_root_ ++ jFull ++ `instInhabited)
  elabCommand (← `(universe $vId in $[$vis?:visibility]? instance $instId:ident
    {$pPol : Type $vId} [Inhabited $pPol] {$g1 : $pId} {$g2 : $sId} :
    Inhabited ($jId.{$vId} $g1 $g2 (fun _ _ ↦ $pPol) (fun _ _ ↦ $pPol)) :=
    ⟨PolyFunServer.Api.ServiceJoin.mkJoined
      (default : PolyFunServer.Api.RouteGroup.Record.{$vId} $g1 (fun _ _ ↦ $pPol))
      (default : PolyFunServer.Api.RouteGroup.Record.{$vId} $g2 (fun _ _ ↦ $pPol))⟩))

/-- Emit a flat `JoinedRecord` structure and high-priority `ServiceJoin` instance for a dual
inline `service` whose public and session top-level names are disjoint. -/
private def emitFlatServiceJoin (vis? : Option (TSyntax ``Lean.Parser.Command.visibility))
    (isPriv : Bool) (svcIdent : Ident) (svcFull pFull sFull : Name) (sTy : Term)
    (pubFields sessFields : Array Name) : CommandElabM Unit := do
  for fn in pubFields do
    if sessFields.contains fn then
      throwErrorAt svcIdent s!"inline `service` field `{fn}` appears in both `public` and `session`"
  let jFull := svcFull ++ `JoinedRecord
  let (jId, jMk) := (mkIdent (`_root_ ++ jFull), mkIdent (`_root_ ++ jFull ++ `mk))
  let (pId, sId) := (mkIdent (`_root_ ++ pFull), mkIdent (`_root_ ++ sFull))
  let pRecMk := mkIdent (`_root_ ++ pFull ++ `Record ++ `mk)
  let sRecMk := mkIdent (`_root_ ++ sFull ++ `Record ++ `mk)
  let used0 := (pubFields ++ sessFields).map (·.toString) ++
    ((← getLevelNames).map (·.toString)).toArray
  let mkF (b : String) (u : Array String) :=
    let s := PolyFunServer.Schema.Deriving.freshName u b
    (mkIdent (Name.mkSimple s), u.push s)
  let (vId, u1) := mkF "v" used0
  let (g1, u2) := mkF "g1" u1; let (g2, u3) := mkF "g2" u2
  let (f1, u4) := mkF "F1" u3; let (f2, u5) := mkF "F2" u4
  let (r1, u6) := mkF "r1" u5; let (r2, u7) := mkF "r2" u6
  let (rj, _) := mkF "r" u7
  let (pB, pR1, pRj) ← mkJoinFieldTerms pubFields g1 r1 rj f1 vId
  let (sB, sR2, sRj) ← mkJoinFieldTerms sessFields g2 r2 rj f2 vId
  let allB := pB ++ sB
  elabCommand (← `(universe $vId in $[$vis?:visibility]? structure $jId
    ($g1 : $pId) ($g2 : $sId)
    ($f1 : ∀ {A B : Type}, PolyFunServer.Api.StateOptic PUnit PUnit A B →
      PolyFunServer.Api.Endpoint A B → Type $vId)
    ($f2 : ∀ {A B : Type}, PolyFunServer.Api.StateOptic $sTy $sTy A B →
      PolyFunServer.Api.Endpoint A B → Type $vId) : Type $vId where $[$allB]*))
  attachDoc isPriv jFull s!"Flat joined record view for `{svcIdent.getId}`."
  for fn in pubFields ++ sessFields do
    attachDoc isPriv (jFull ++ fn) s!"Projected entry for `{fn}` in `{svcIdent.getId}`."
  let (mkBody, fstBody, sndBody) : Term × Term × Term :=
    (Syntax.mkApp jMk (pR1 ++ sR2), Syntax.mkApp pRecMk pRj, Syntax.mkApp sRecMk sRj)
  elabCommand (← `(universe $vId in @[reducible] $[$vis?:visibility]? instance (priority := high) :
    PolyFunServer.Api.ServiceJoin.{$vId} $pId $sId $sTy where
      Joined := $jId.{$vId}
      mkJoined := fun {$g1:ident} {$g2:ident} {$f1:ident} {$f2:ident} $r1:ident $r2:ident ↦
        $mkBody
      fstJoined := fun {$g1:ident} {$g2:ident} {$f1:ident} {$f2:ident} $rj:ident ↦ $fstBody
      sndJoined := fun {$g1:ident} {$g2:ident} {$f1:ident} {$f2:ident} $rj:ident ↦ $sndBody))
  emitFlatJoinInhabited vis? vId g1 g2 pId sId jId jFull u7

/-- Command elaborator for `service`. -/
@[command_elab PolyFunServer.Api.DSL.serviceCmd]
def elabServiceCmd : CommandElab := fun stx => do
  match stx with
  | `(serviceCmd| $[$doc?:docComment]? $[$vis?:visibility]? service $name:ident
        $[($sTy?:term, $init?:term)]? where $items:apiServiceItem*) =>
    let (sTy, initTerm) ← match sTy?, init? with
      | some s, some i => pure (s, i) | _, _ => pure (← `(PUnit), ← `(PUnit.unit))
    let body ← parseServiceBody sTy?.isSome items
    let (isPriv, fullName) := (← isPrivateVis vis?, ← resolveDeclName name)
    let pFull := fullName ++ `PublicRoutes
    let sFull := fullName ++ `SessionRoutes
    let (pubTerm, pubFlds?) ← match body.pubTerm?, body.pubItems.isEmpty with
      | some t, _ => pure (t, none)
      | none, false =>
        let fs ← emitRoutesStruct vis? isPriv (mkIdent (`_root_ ++ pFull)) pFull
          (← `(PUnit)) (← `(PUnit)) true none body.pubItems false false
        pure (mkIdent (`_root_ ++ pFull ++ `routes), some fs)
      | none, true =>
        pure (← `((PolyFunServer.Api.EmptyRouteGroup.mk :
          PolyFunServer.Api.EmptyRouteGroup PUnit)), none)
    let (sessTerm, sessFlds?) ← match body.sessTerm?, body.sessItems.isEmpty with
      | some t, _ => pure (t, none)
      | none, false =>
        let fs ← emitRoutesStruct vis? isPriv (mkIdent (`_root_ ++ sFull)) sFull
          sTy sTy true none body.sessItems false false
        pure (mkIdent (`_root_ ++ sFull ++ `routes), some fs)
      | none, true =>
        pure (← `((PolyFunServer.Api.EmptyRouteGroup.mk :
          PolyFunServer.Api.EmptyRouteGroup $sTy)), none)
    if let (some pf, some sf) := (pubFlds?, sessFlds?) then
      emitFlatServiceJoin vis? isPriv name fullName pFull sFull sTy pf sf
    elabCommand (← `($[$vis?:visibility]? def $name :
      PolyFunServer.Api.VerifiedService $sTy $pubTerm $sessTerm where init := $initTerm))
    attachDoc isPriv fullName (docText doc? s!"Verified service `{name.getId}`.")
  | _ => throwUnsupportedSyntax

end PolyFunServer.Api.DSL
