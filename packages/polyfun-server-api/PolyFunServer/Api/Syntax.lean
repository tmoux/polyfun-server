module

public meta import Lean
public import PolyFunServer.Api.Derive
public import PolyFunServer.Api.Verify

/-!
# Declarative `routes` and `service` command DSL

Provides a thin, opt-in declarative syntax (`open scoped PolyFunServer.Api.DSL`) that desugars
transparently into `ApiGroup` structures, `ApiSpec` combinators, and `VerifiedService` values:

```lean
routes EntriesRoutes (String) where
  list   : GET => OwnedEntries
  create : POST [CreateEntryReq] => fun uid ↦ Created (Except VaultError (OwnedEntry uid))
  get    : GET :id : Nat => fun uid ↦ Except VaultError (OwnedEntry uid)
    | summary "Fetch an owned entry"

routes VaultRoutes (SessionState) where
  mount entries at "vault" / "entries" | borrow SessionState.activePreview => EntriesRoutes

service VaultService (SessionState, .unauth) where
  | public  := PublicRoutes.routes
  | session := VaultRoutes.routes
```

All inner modifiers (`when`, `guard`, `consume*`, `spawn*`, `refine`, `summary`, `borrow`,
`focus`, `focusOptic`, `at`, `session`) are non-reserved symbols so user identifiers remain free.
-/

@[expose] public section

namespace PolyFunServer.Api.DSL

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
/-- Predicate state guard (`ApiSpec.when` / `ApiSpec.whenStay`). -/
scoped syntax "| " &"when" term : apiRouteMod
/-- Prism state guard (`ApiSpec.guard` / `ApiSpec.guardStay` / `ApiSpec.focusBorrow`). -/
scoped syntax "| " &"guard" term : apiRouteMod
/-- Token-consuming state transition (`Endpoint.consume`). -/
scoped syntax "| " &"consume" term : apiRouteMod
/-- Parameter-aware token-consuming transition (`Endpoint.consumeWithParams`). -/
scoped syntax "| " &"consumeWithParams" term : apiRouteMod
/-- Fallible token-consuming transition staying in place on `.error` (`Endpoint.consumeOnOk`). -/
scoped syntax "| " &"consumeOnOk" term : apiRouteMod
/-- Guard-stay token-consuming transition returning `Option S` (`Endpoint.consumeOnOk?`). -/
scoped syntax "| " &"consumeOnOk?" term : apiRouteMod
/-- Token-spawning child transition (`Endpoint.spawn`). -/
scoped syntax "| " &"spawn" term : apiRouteMod
/-- Parameter-aware token-spawning transition (`Endpoint.spawnWithParams`). -/
scoped syntax "| " &"spawnWithParams" term : apiRouteMod
/-- Fallible token-spawning transition staying in place on `.error` (`Endpoint.spawnOnOk`). -/
scoped syntax "| " &"spawnOnOk" term : apiRouteMod
/-- Guard-stay token-spawning transition returning `Option S` (`Endpoint.spawnOnOk?`). -/
scoped syntax "| " &"spawnOnOk?" term : apiRouteMod
/-- Dependent response predicate refinement (`Endpoint.refine`). -/
scoped syntax "| " &"refine" term : apiRouteMod
/-- Human-readable endpoint summary (`Endpoint.withSummary`). -/
scoped syntax "| " &"summary" str : apiRouteMod

/-- Optional state-optic wrapper on a `mount` item inside `routes`. -/
declare_syntax_cat apiMountOpt
/-- Read-only state borrow scoping (`Borrowed`). -/
scoped syntax "| " &"borrow" term:max : apiMountOpt
/-- Unlawful transition scoping (`Scoped`). -/
scoped syntax "| " &"focus" term:max term:max : apiMountOpt
/-- Lawful affine optic scoping (`ScopedOptic`). -/
scoped syntax "| " &"focusOptic" term:max term:max term:max : apiMountOpt

/-- Single endpoint or mounted sub-group item inside a `routes` block. -/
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

/-- Declarative route-group command generating an `ApiGroup` structure plus `.routes` and `.api`
abbreviations tagged `@[api_spec_simp]`. -/
scoped syntax (name := routesCmd) (docComment)? (Lean.Parser.Command.visibility)?
  "routes " ident ("(" term:26 (" -> " term)? ")")? " where"
  (colGt withPosition((colGe apiRouteItem)+))? : command

/-- Entry inside a `service` block binding either `public` or `session`. -/
declare_syntax_cat apiServiceItem
/-- Stateless public API binding. -/
scoped syntax "| " "public" " := " term : apiServiceItem
/-- Stateful session API binding. -/
scoped syntax "| " &"session" " := " term : apiServiceItem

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

/-- Parsed endpoint modifier clauses ensuring uniqueness and clean error reporting. -/
private structure RouteMods where
  guard? : Option (Syntax × Bool × Term) := none
  trans? : Option (Syntax × Name × Bool × Term) := none
  refine? : Option Term := none
  summary? : Option (TSyntax `str) := none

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
  if raw.isEmpty || raw == "/" then
    return #[]
  let body := if raw.startsWith "/" then (raw.drop 1).toString else raw
  let parts := body.splitOn "/"
  if parts.any String.isEmpty then
    throwErrorAt stx s!"invalid path literal \"{raw}\": empty path segment"
  return parts.toArray.map Syntax.mkStrLit

/-- Convert an `apiPathSeg` syntax node into zero or more `RoutePart` / literal prefix terms. -/
private def pathSegToTerms : TSyntax `apiPathSeg → CommandElabM (Array Term)
  | `(apiPathSeg| $s:str) => return (← splitPathLiteral s).map (⟨·.raw⟩)
  | `(apiPathSeg| : $name:ident : $ty:term) =>
    let nm := Syntax.mkStrLit name.getId.toString
    return #[← `(PolyFunServer.Api.Capture $nm $ty)]
  | `(apiPathSeg| * $name:ident : $ty:term) =>
    let nm := Syntax.mkStrLit name.getId.toString
    return #[← `(PolyFunServer.Api.CaptureAll $nm $ty)]
  | stx => throwErrorAt stx "invalid path segment"

/-- Record a transition modifier, rejecting duplicates. -/
private def setTrans (m : RouteMods) (stx : Syntax) (fn : Name) (isStay : Bool) (t : Term) :
    CommandElabM RouteMods := do
  if m.trans?.isSome then
    throwErrorAt stx "duplicate transition modifier on route"
  return { m with trans? := some (stx, fn, isStay, t) }

/-- Parse all modifier clauses attached to a route endpoint item. -/
private def parseRouteMods (mods : Array (TSyntax `apiRouteMod)) : CommandElabM RouteMods := do
  let mut out : RouteMods := {}
  for mod in mods do
    match mod with
    | `(apiRouteMod| | when $t:term) =>
      if out.guard?.isSome then throwErrorAt mod "duplicate guard modifier on route"
      out := { out with guard? := some (mod.raw, true, t) }
    | `(apiRouteMod| | guard $t:term) =>
      if out.guard?.isSome then throwErrorAt mod "duplicate guard modifier on route"
      out := { out with guard? := some (mod.raw, false, t) }
    | `(apiRouteMod| | consume $t:term) =>
      out ← setTrans out mod.raw ``Endpoint.consume false t
    | `(apiRouteMod| | consumeWithParams $t:term) =>
      out ← setTrans out mod.raw ``Endpoint.consumeWithParams false t
    | `(apiRouteMod| | consumeOnOk $t:term) =>
      out ← setTrans out mod.raw ``Endpoint.consumeOnOk false t
    | `(apiRouteMod| | consumeOnOk? $t:term) =>
      out ← setTrans out mod.raw ``Endpoint.consumeOnOk? true t
    | `(apiRouteMod| | spawn $t:term) =>
      out ← setTrans out mod.raw ``Endpoint.spawn false t
    | `(apiRouteMod| | spawnWithParams $t:term) =>
      out ← setTrans out mod.raw ``Endpoint.spawnWithParams false t
    | `(apiRouteMod| | spawnOnOk $t:term) =>
      out ← setTrans out mod.raw ``Endpoint.spawnOnOk false t
    | `(apiRouteMod| | spawnOnOk? $t:term) =>
      out ← setTrans out mod.raw ``Endpoint.spawnOnOk? true t
    | `(apiRouteMod| | refine $t:term) =>
      if out.refine?.isSome then throwErrorAt mod "duplicate `refine` modifier on route"
      out := { out with refine? := some t }
    | `(apiRouteMod| | summary $s:str) =>
      if out.summary?.isSome then throwErrorAt mod "duplicate `summary` modifier on route"
      out := { out with summary? := some s }
    | stx => throwErrorAt stx "invalid route modifier"
  return out

/-- Attach a docstring to `declName` (respecting `private` visibility) if not yet documented. -/
private def attachDoc (isPriv : Bool) (targetName : Name) (doc : String) : CommandElabM Unit := do
  let env ← getEnv
  let fullName := if isPriv then mkPrivateName env targetName else targetName
  if env.contains fullName && (← findDocString? env fullName).isNone then
    addDocStringCore fullName doc

/-- Resolve an optional user `docComment` node into a plain string with a default fallback. -/
private def docText (doc? : Option (TSyntax `Lean.Parser.Command.docComment)) (fallback : String) :
    String :=
  match doc? with
  | some d => TSyntax.getDocString d
  | none => fallback

/-- Build the endpoint term and field type (`Endpoint` or `ApiSpec`) from parsed parts. -/
private def buildEndpointField (sIn sOut : Term) (isEndo : Bool) (name : Ident)
    (doc? : Option (TSyntax `Lean.Parser.Command.docComment))
    (meth : TSyntax `apiMethod) (segs : Array (TSyntax `apiPathSeg))
    (exts : Array Term) (resp : Term) (mods : RouteMods) :
    CommandElabM (TSyntax ``Lean.Parser.Command.structSimpleBinder × Name × String) := do
  let verb ← methodToVerb meth
  let mut expr ← `($verb $resp)
  for ext in exts.reverse do
    expr ← `(PolyFunServer.Api.ApiPrefix.prepend $ext $expr)
  for seg in segs.reverse do
    for part in (← pathSegToTerms seg).reverse do
      expr ← `(PolyFunServer.Api.ApiPrefix.prepend $part $expr)
  if let some p := mods.refine? then
    expr ← `(PolyFunServer.Api.Endpoint.refine $expr $p)
  if let some s := mods.summary? then
    expr ← `(PolyFunServer.Api.Endpoint.withSummary $s $expr)
  let mut isStay := false
  if let some (_, fn, stay, t) := mods.trans? then
    isStay := stay
    expr ← `($(mkCIdent fn) $expr $t)
  let (fldTy, fldVal) ← match mods.guard? with
    | none =>
      if isStay then
        throwErrorAt name "`consumeOnOk?` / `spawnOnOk?` requires a `| when` or `| guard` clause"
      pure (← `(PolyFunServer.Api.Endpoint $sIn $sOut), expr)
    | some (gStx, isWhen, gTerm) =>
      if !isEndo then
        throwErrorAt gStx "`| when` / `| guard` requires an endomorphic `routes Name (S)`"
      let wrap ← match isWhen, isStay, mods.trans? with
        | true, true, _ =>
          `(PolyFunServer.Api.ApiSpec.whenStay $gTerm
              (.ep ($expr : PolyFunServer.Api.Endpoint PUnit (Option $sOut))))
        | true, false, some (tStx, fn, _, _) =>
          if fn == ``Endpoint.consumeOnOk || fn == ``Endpoint.spawnOnOk then
            let nm := if fn == ``Endpoint.consumeOnOk then "consumeOnOk" else "spawnOnOk"
            throwErrorAt tStx s!"`{nm}` cannot be used with `| when`; use `{nm}?` instead"
          `(PolyFunServer.Api.ApiSpec.when $gTerm
              (.ep ($expr : PolyFunServer.Api.Endpoint PUnit $sOut)))
        | true, false, none =>
          throwErrorAt gStx "`| when` requires a transition modifier (use `| guard` for `.borrow`)"
        | false, true, _ => `(PolyFunServer.Api.ApiSpec.guardStay $gTerm (.ep <| $expr))
        | false, false, some _ => `(PolyFunServer.Api.ApiSpec.guard $gTerm (.ep <| $expr))
        | false, false, none => `(PolyFunServer.Api.ApiSpec.focusBorrow $gTerm (.ep <| $expr))
      pure (← `(PolyFunServer.Api.ApiSpec $sIn $sOut), wrap)
  let binder ← `(Lean.Parser.Command.structSimpleBinder| $name:ident : $fldTy := $fldVal)
  return (binder, name.getId, docText doc? s!"Route `{name.getId}`.")

/-- Build a mounted sub-group structure field from parsed `mount` syntax. -/
private def buildMountField (sIn sOut : Term) (isEndo : Bool) (name : Ident)
    (doc? : Option (TSyntax `Lean.Parser.Command.docComment))
    (atSegs? : Option (Array (TSyntax `str)))
    (opt? : Option (TSyntax `apiMountOpt)) (grp : Term) :
    CommandElabM (TSyntax ``Lean.Parser.Command.structSimpleBinder × Name × String) := do
  let (innerTy, innerVal) ← match opt? with
    | none => pure (grp, ← `({}))
    | some opt =>
      match opt with
      | `(apiMountOpt| | borrow $prev:term) =>
        if !isEndo then
          throwErrorAt opt "`| borrow` requires an endomorphic `routes Name (S)`"
        pure (← `(PolyFunServer.Api.Borrowed $sIn $grp), ← `(⟨$prev, {}⟩))
      | `(apiMountOpt| | focus $prev:term $upd:term) =>
        pure (← `(PolyFunServer.Api.Scoped $sIn $sOut $grp), ← `(⟨$prev, $upd, {}⟩))
      | `(apiMountOpt| | focusOptic $prev:term $upd:term $gp:term) =>
        if !isEndo then
          throwErrorAt opt "`| focusOptic` requires an endomorphic `routes Name (S)`"
        pure (← `(PolyFunServer.Api.ScopedOptic $sIn $grp), ← `(⟨$prev, $upd, $gp, {}⟩))
      | stx => throwErrorAt stx "invalid mount option"
  let (fldTy, fldVal) ← match atSegs? with
    | none => pure (innerTy, innerVal)
    | some segs =>
      let mut flat : Array (TSyntax `str) := #[]
      for seg in segs do
        flat := flat ++ (← splitPathLiteral seg)
      if flat.isEmpty then
        pure (innerTy, innerVal)
      else
        pure (← `(PolyFunServer.Api.PrefixedPath $innerTy), ← `(⟨[$flat,*], $innerVal⟩))
  let binder ← `(Lean.Parser.Command.structSimpleBinder| $name:ident : $fldTy := $fldVal)
  return (binder, name.getId, docText doc? s!"Mounted route group `{name.getId}`.")

/-- Extract optional child syntax node from an `optional(...)` wrapper node. -/
private def getOptSyntax? (stx : Syntax) : Option Syntax :=
  if stx.isNone then none else some stx[0]

/-- Elaborate a single `apiRouteItem` into a structure field binder and docstring entry. -/
private def elabRouteItem (sIn sOut : Term) (isEndo : Bool) (stx : TSyntax `apiRouteItem) :
    CommandElabM (TSyntax ``Lean.Parser.Command.structSimpleBinder × Name × String) := do
  let args := stx.raw.getArgs
  if stx.raw.getKind == ``apiEndpointItem then
    -- [doc?, ident, ":", method, sepBy(pathSeg,"/"), opt([sepBy(term,",")]), "=>", resp, mods]
    let doc? := (getOptSyntax? args[0]!).map (⟨·⟩)
    let name : Ident := ⟨args[1]!⟩
    let meth : TSyntax `apiMethod := ⟨args[3]!⟩
    let segs : Array (TSyntax `apiPathSeg) := args[4]!.getSepArgs.map (⟨·⟩)
    let extArr : Array Term :=
      if args[5]!.isNone then #[] else args[5]!.getArg 1 |>.getSepArgs.map (⟨·⟩)
    let resp : Term := ⟨args[7]!⟩
    let mods : Array (TSyntax `apiRouteMod) := args[8]!.getArgs.map (⟨·⟩)
    let parsed ← parseRouteMods mods
    buildEndpointField sIn sOut isEndo name doc? meth segs extArr resp parsed
  else if stx.raw.getKind == ``apiMountItem then
    -- [doc?, "mount", ident, opt("at" sepBy1(str,"/")), opt(mountOpt), "=>", grp]
    let doc? := (getOptSyntax? args[0]!).map (⟨·⟩)
    let name : Ident := ⟨args[2]!⟩
    let atSegs? : Option (Array (TSyntax `str)) :=
      if args[3]!.isNone then none else some (args[3]!.getArg 1 |>.getSepArgs.map (⟨·⟩))
    let opt? : Option (TSyntax `apiMountOpt) := (getOptSyntax? args[4]!).map (⟨·⟩)
    let grp : Term := ⟨args[6]!⟩
    buildMountField sIn sOut isEndo name doc? atSegs? opt? grp
  else
    throwErrorAt stx "invalid route item"

/-- Return `true` when `vis?` specifies `private`, or when omitted inside a `module` file's
non-exporting section. -/
private def isPrivateVis (vis? : Option (TSyntax ``Lean.Parser.Command.visibility)) :
    CommandElabM Bool := do
  match vis? with
  | some v =>
    match v with
    | `(Lean.Parser.Command.visibility| private) => return true
    | _ => return false
  | none =>
    let env ← getEnv
    return env.header.isModule && !(← getScope).isPublic

/-- Resolve the full declaration name for `id`, stripping a leading `_root_` prefix if present. -/
private def resolveDeclName (id : Ident) : CommandElabM Name := do
  let nm := id.getId
  if nm.getRoot == `_root_ then
    return nm.replacePrefix `_root_ .anonymous
  return (← getCurrNamespace) ++ nm

/-- Emit `toApiSpec`, `HasApiSpec`, `Record`, and `ApiGroup` for an empty `routes` block so
explicit `(S)` and `(S_in -> S_out)` empty groups retain their declared state indices. -/
private def elabEmptyApiGroup (vis? : Option (TSyntax ``Lean.Parser.Command.visibility))
    (isPriv : Bool) (name : Ident) (fullStruct : Name) (sIn sOut : Term) :
    CommandElabM Unit := do
  let rToApi := mkIdent (`_root_ ++ fullStruct ++ `toApiSpec)
  let rRec := mkIdent (`_root_ ++ fullStruct ++ `Record)
  let usedLevels := ((← getLevelNames).map (·.toString)).toArray
  let vId := mkIdent (Name.mkSimple (PolyFunServer.Schema.Deriving.freshFieldName usedLevels "v"))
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
    PolyFunServer.Api.ApiGroup.{$vId} $name $sIn $sOut where
      Record := $rRec.{$vId}
      toAlt := fun _ ↦ PUnit.unit
      ofAlt := fun _ ↦ PUnit.unit
      toAlt_ofAlt := fun x ↦ by cases x; rfl
      ofAlt_toAlt := fun r ↦ by cases r; rfl))

/-- Reject route field names that would collide with generated `routes` declarations. -/
private def checkReservedRouteNames (structName : Ident)
    (elaborated : Array (TSyntax ``Lean.Parser.Command.structSimpleBinder × Name × String)) :
    CommandElabM Unit := do
  let reserved : List Name := [`routes, `api, `toApiSpec, `Record]
  for (_, fn, _) in elaborated do
    if reserved.contains fn then
      throwErrorAt structName
        s!"route name `{fn}` collides with generated declaration `{structName.getId}.{fn}`"

/-- Command elaborator for `routes`. -/
@[command_elab PolyFunServer.Api.DSL.routesCmd]
def elabRoutesCmd : CommandElab := fun stx => do
  -- [doc?, vis?, "routes", ident, opt("(", term:26, opt("->", term), ")"), "where", items]
  let args := stx.getArgs
  if stx.getKind != ``routesCmd then throwUnsupportedSyntax
  let doc? : Option (TSyntax `Lean.Parser.Command.docComment) := (getOptSyntax? args[0]!).map (⟨·⟩)
  let vis? : Option (TSyntax `Lean.Parser.Command.visibility) := (getOptSyntax? args[1]!).map (⟨·⟩)
  let name : Ident := ⟨args[3]!⟩
  let (sIn, sOut, isEndo) ←
    if args[4]!.isNone then
      pure (← `(PUnit), ← `(PUnit), true)
    else
      let a : Term := ⟨args[4]!.getArg 1⟩
      let tail := args[4]!.getArg 2
      if tail.isNone then pure (a, a, true)
      else pure (a, ⟨tail.getArg 1⟩, false)
  let items : Array (TSyntax `apiRouteItem) :=
    if args[6]!.isNone then #[] else args[6]!.getArg 0 |>.getArgs.map (⟨·⟩)
  let elaborated ← items.mapM (elabRouteItem sIn sOut isEndo)
  checkReservedRouteNames name elaborated
  let fields := elaborated.map (·.1)
  let isPriv ← isPrivateVis vis?
  let fullStruct ← resolveDeclName name
  let structCmd ←
    if items.isEmpty then
      `($[$vis?:visibility]? structure $name : Type 1 where)
    else
      `($[$vis?:visibility]? structure $name : Type 1 where
        $[$fields]*
        deriving PolyFunServer.Api.ApiGroup)
  elabCommand structCmd
  attachDoc isPriv fullStruct (docText doc? s!"Route group `{name.getId}`.")
  for (_, fn, fdoc) in elaborated do
    attachDoc isPriv (fullStruct ++ fn) fdoc
  if items.isEmpty then
    elabEmptyApiGroup vis? isPriv name fullStruct sIn sOut
  let rName := mkIdent (name.getId ++ `routes)
  let aName := mkIdent (name.getId ++ `api)
  elabCommand (← `(@[api_spec_simp] $[$vis?:visibility]? abbrev $rName : $name := {}))
  attachDoc isPriv (fullStruct ++ `routes) s!"Default `{name.getId}` route-group instance."
  elabCommand (← `(@[api_spec_simp] $[$vis?:visibility]? abbrev $aName :
    PolyFunServer.Api.ApiSpec $sIn $sOut := PolyFunServer.Api.HasApiSpec.toApiSpec $rName))
  attachDoc isPriv (fullStruct ++ `api) s!"Compiled `ApiSpec` for `{name.getId}`."

/-- Command elaborator for `service`. -/
@[command_elab PolyFunServer.Api.DSL.serviceCmd]
def elabServiceCmd : CommandElab := fun stx => do
  match stx with
  | `(serviceCmd| $[$doc?:docComment]? $[$vis?:visibility]? service $name:ident
        $[($sTy?:term, $init?:term)]? where $items:apiServiceItem*) =>
    let (sTy, initTerm) ← match sTy?, init? with
      | some s, some i => pure (s, i)
      | _, _ => pure (← `(PUnit), ← `(PUnit.unit))
    let mut pub? : Option Term := none
    let mut sess? : Option Term := none
    for item in items do
      match item with
      | `(apiServiceItem| | public := $t:term) =>
        if pub?.isSome then throwErrorAt item "duplicate `| public` clause in `service`"
        pub? := some t
      | `(apiServiceItem| | session := $t:term) =>
        if sess?.isSome then throwErrorAt item "duplicate `| session` clause in `service`"
        sess? := some t
      | stx => throwErrorAt stx "invalid `service` item"
    let pubTerm ← match pub? with
      | some t => pure t
      | none => `((PolyFunServer.Api.EmptyRoutes.mk : PolyFunServer.Api.EmptyRoutes PUnit))
    let sessTerm ← match sess? with
      | some t => pure t
      | none => `((PolyFunServer.Api.EmptyRoutes.mk : PolyFunServer.Api.EmptyRoutes $sTy))
    let isPriv ← isPrivateVis vis?
    let fullName ← resolveDeclName name
    let defCmd ← `($[$vis?:visibility]? def $name :
      PolyFunServer.Api.VerifiedServiceGroup $sTy $pubTerm $sessTerm where
      init := $initTerm)
    elabCommand defCmd
    attachDoc isPriv fullName (docText doc? s!"Verified service `{name.getId}`.")
  | _ => throwUnsupportedSyntax

end PolyFunServer.Api.DSL
