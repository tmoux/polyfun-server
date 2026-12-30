module

public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Term
public meta import PolyFunServer.Schema.Derive
public import PolyFunServer.Api.Group

/-!
# Deriving handler for `ApiGroup` and inline `when%` / `prism%` macros

* `deriving ApiGroup`: generates `@[api_spec_simp]`-tagged `<Struct>.toApiSpec`,
  `<Struct>.Record.{v}`, and `instance : ApiGroup.{v} <Struct> S_in S_out` for any non-indexed,
  monomorphic `Type 1` structure (optionally parameterized) whose fields live in `Type 1` and
  implement `ApiGroup S_in S_out`.
* `when%` / `prism%`: inline multi-constructor state guard macros.
-/

@[expose] public section

namespace PolyFunServer.Api

/-- Inline predicate guard matching one or more patterns, automatically appending `| _ => false`
when the arms are not already exhaustive: `when% | .unauth | .closed`. -/
syntax (name := whenGuard) "when%" withPosition((colGe "| " term)+) : term

/-- Try elaborating `t` as a predicate `S → Bool`; on failure, elaborate `when% | t`. -/
syntax (name := whenAutoGuard) "whenAuto%" term : term

/-- Inline prism guard matching patterns and extracting context, wrapping each right-hand side
in `some (...)` and automatically appending `| _ => none` when the arms are not already exhaustive:
`prism% | .active u | .locked u | .stepUp u => u`. -/
syntax (name := prismGuard) "prism%" withPosition((colGe "| " sepBy1(term, " | ") " => " term)+) :
  term

/-- Apply a transition builder `fn` (`consume`, `consumeOnOkWith`, `spawn`, `spawnOnOkWith`)
under a 0-capture `| when` guard, synthesizing `ep`'s response typeclass first so `cb` gets
a concrete expected type whether written 1-arg (`fun r ↦ ...`), 0-arg (`.closed`), or 2-arg. -/
syntax (name := unitTransTerm) "unitTrans%" ident term:max term:max term : term

end PolyFunServer.Api

end

public meta section

namespace PolyFunServer.Api.Deriving

open Lean Elab Meta Command Term Lean.Parser.Term
open PolyFunServer.Schema.Deriving (nameLeafStr freshFieldName exprToTerm)

/-! ## Shared helpers -/

/-- Elaborate commands and attach docstrings to newly created declarations without overwriting
existing documentation. -/
private def elabCmdsWithDocs (isPriv : Bool)
    (cmds : Array (Command × Array (Name × String))) : CommandElabM Unit := do
  for (cmd, docs) in cmds do
    let envBefore ← getEnv
    elabCommand cmd
    let env ← getEnv
    for (targetName, doc) in docs do
      let declName := if isPriv then mkPrivateName env targetName else targetName
      if !envBefore.contains declName && env.contains declName &&
          (← findDocString? env declName).isNone then
        addDocStringCore declName doc

/-- Optional `private` visibility syntax node for spliced command templates. -/
private def mkOptVis (isPriv : Bool) :
    TermElabM (Option (TSyntax ``Lean.Parser.Command.visibility)) :=
  if isPriv then some <$> `(Lean.Parser.Command.visibility| private) else pure none

/-- Elaborate `primary` in an isolated message log; if it succeeds without errors or synthetic
error terms, keep it. Otherwise restore state and run `fallback`. -/
private def elabWithFallbackM (primary : Term) (fallback : TermElabM Expr)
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
private def elabWithFallback (primary fallback : Term) (expectedType? : Option Expr) :
    TermElabM Expr :=
  elabWithFallbackM primary (elabTerm fallback expectedType?) expectedType?

/-- Collected fresh parameter binders and arguments for a deriving target inductive. -/
private structure ParamInfo where
  paramFVars : Array Expr
  usedNames : Array String
  lctx : LocalContext
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  argTerms : Array Term

/-- Collect fresh collision-free parameter names and binders for `indVal`. -/
private def collectParams (indVal : InductiveVal) (params : Array Expr) :
    TermElabM ParamInfo := do
  let paramFVars := params.extract 0 indVal.numParams
  let mut lctx ← getLCtx
  let mut usedNames : Array String := #[]
  let mut paramNames : Array Name := #[]
  for i in [:paramFVars.size] do
    let decl ← paramFVars[i]!.fvarId!.getDecl
    let freshStr := freshFieldName usedNames (nameLeafStr decl.userName s!"p{i}")
    usedNames := usedNames.push freshStr
    let freshNm := Name.mkSimple freshStr
    paramNames := paramNames.push freshNm
    lctx := lctx.setUserName paramFVars[i]!.fvarId! freshNm
  withLCtx lctx (← getLocalInstances) do
    let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
    let mut argTerms : Array Term := #[]
    for i in [:paramFVars.size] do
      let decl ← paramFVars[i]!.fvarId!.getDecl
      let pId := mkIdent paramNames[i]!
      let pTy ← exprToTerm decl.type
      let b ← if decl.binderInfo.isInstImplicit then `(bracketedBinder| [$pId : $pTy])
              else `(bracketedBinder| {$pId : $pTy})
      binders := binders.push b
      argTerms := argTerms.push pId
    return { paramFVars, usedNames, lctx, binders, argTerms }

/-! ## Inline `when%`, `whenAuto%`, and `prism%` guard macros -/

/-- Build exhaustive and non-exhaustive `match` expressions for `when%`. -/
private def mkWhenGuardTerms (pats : Array Term) : TermElabM (Term × Term) := do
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

/-- Term elaborator for `whenAuto% t`, trying predicate elaboration before `when% | t`. -/
@[term_elab PolyFunServer.Api.whenAutoGuard]
def elabWhenAutoGuard : TermElab := fun stx expectedType? => do
  match stx with
  | `(whenAuto% $t:term) =>
    let (withoutCA, withCA) ← mkWhenGuardTerms #[t]
    elabWithFallbackM t (elabWithFallback withoutCA withCA expectedType?) expectedType?
  | _ => throwUnsupportedSyntax

/-- Term elaborator for `unitTrans% fn ep sOut cb`: synthesizes `ep`'s response typeclass first
so `cb` receives a concrete expected type for 1-arg (`fun r ↦ ...`), 0-arg (`.closed`), or 2-arg. -/
@[term_elab PolyFunServer.Api.unitTransTerm]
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
        match ← whnf (← inferType fExpr) with
        | .forallE _ d _ _ => pure d
        | t => throwErrorAt stx "unitTrans%: expected function type, got {t}"
    let oneArg ← `(fun (_ : PUnit) ↦ $cb)
    let zeroArg ← `(fun (_ : PUnit) _ ↦ $cb)
    let zeroArg3 ← `(fun (_ : PUnit) _ _ ↦ $cb)
    let cbExpr ←
      if cb.raw.isOfKind ``Lean.Parser.Term.fun then
        elabWithFallback cb oneArg (some cbTy)
      else
        elabWithFallbackM oneArg
          (elabWithFallbackM zeroArg (elabWithFallback zeroArg3 cb (some cbTy)) (some cbTy))
          (some cbTy)
    let res := match fExpr with
      | .lam _ _ body _ => body.instantiate1 cbExpr
      | _ => mkApp fExpr cbExpr
    ensureHasType expectedType? res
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

/-! ## `deriving ApiGroup` -/

/-- Collected parameter metadata and collision-free local identifiers for `deriving ApiGroup`. -/
private structure ApiGroupCtx where
  paramBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  argTerms : Array Term
  fieldNames : Array Name
  sInTerm : Term
  sOutTerm : Term
  isPriv : Bool
  userStructName : Name
  targetTy : Term
  gId : Ident
  fId : Ident
  rId : Ident
  xId : Ident
  vId : Ident
  pId : Ident

/-- Build nested `HandlerAlt.right*`/`HandlerAlt.left?` projection for field index `i`. -/
private def mkAltProj (xId : Ident) (count i : Nat) : TermElabM Term := do
  let mut cur : Term := xId
  if count > 1 then
    for _ in [:i] do
      cur ← `(PolyFunServer.Api.HandlerAlt.right $cur)
    if i + 1 < count then
      cur ← `(PolyFunServer.Api.HandlerAlt.left $cur)
  return cur

/-- Build the right-nested `ApiSpec.alt` chain for `<Struct>.toApiSpec`. -/
private def mkToApiSpecBody (gId : Ident) (fieldNames : Array Name) : TermElabM Term := do
  if fieldNames.isEmpty then
    return ← `(PolyFunServer.Api.ApiSpec.empty)
  let last := mkIdent fieldNames[fieldNames.size - 1]!
  let mut acc ← `(PolyFunServer.Api.HasApiSpec.toApiSpec $gId.$last)
  for i in [:fieldNames.size - 1] do
    let fn := mkIdent fieldNames[fieldNames.size - 2 - i]!
    acc ← `(PolyFunServer.Api.ApiSpec.alt (PolyFunServer.Api.HasApiSpec.toApiSpec $gId.$fn) $acc)
  return acc

/-- Build the right-nested `HandlerAlt.mk` chain for `ApiGroup.toAlt`. -/
private def mkToAltBody (rId : Ident) (fieldNames : Array Name) : TermElabM Term := do
  if fieldNames.isEmpty then
    return ← `(PUnit.unit)
  let last := mkIdent fieldNames[fieldNames.size - 1]!
  let mut acc ← `(PolyFunServer.Api.ApiGroup.toAlt $rId.$last)
  for i in [:fieldNames.size - 1] do
    let fn := mkIdent fieldNames[fieldNames.size - 2 - i]!
    acc ← `(PolyFunServer.Api.HandlerAlt.mk (PolyFunServer.Api.ApiGroup.toAlt $rId.$fn) $acc)
  return acc

/-- Build the `toAlt_ofAlt` and `ofAlt_toAlt` proof terms for `ApiGroup`. -/
private def mkAltLawBodies (gId xId : Ident) (fieldNames : Array Name) :
    TermElabM (Term × Term) := do
  if fieldNames.isEmpty then
    return (← `(fun x ↦ by cases x; rfl), ← `(fun r ↦ by cases r; rfl))
  if fieldNames.size == 1 then
    let f0 := mkIdent fieldNames[0]!
    let toOf ← `(fun {$gId _} $xId ↦ by
      dsimp only
      exact PolyFunServer.Api.ApiGroup.toAlt_ofAlt (g := ($gId.$f0)) $xId)
    let ofTo ← `(fun {$gId _} r ↦ by
      cases r; dsimp only
      exact congrArg _ (PolyFunServer.Api.ApiGroup.ofAlt_toAlt _))
    return (toOf, ofTo)
  let mut acc ← `(PolyFunServer.Api.ApiGroup.toAlt_ofAlt
    $(← mkAltProj xId fieldNames.size (fieldNames.size - 1)))
  for i in [:fieldNames.size - 1] do
    let lhs ← `(PolyFunServer.Api.ApiGroup.toAlt_ofAlt
      $(← mkAltProj xId fieldNames.size (fieldNames.size - 2 - i)))
    acc ← `(congrArg₂ PolyFunServer.Api.HandlerAlt.mk $lhs $acc)
  let ofTo ← `(fun {$gId _} r ↦ by
    cases r; dsimp only
    congr <;> exact PolyFunServer.Api.ApiGroup.ofAlt_toAlt _)
  return (← `(fun $xId ↦ $acc), ofTo)

/-- Emit a structure-headed `Inhabited` instance for a derived `ApiGroup.Record`. -/
private def mkRecordInhabitedCmd (ctx : ApiGroupCtx)
    (vis? : Option (TSyntax ``Lean.Parser.Command.visibility)) (recApp : Term) :
    TermElabM Command := do
  let (gId, vId, pId, pb, targetTy) := (ctx.gId, ctx.vId, ctx.pId, ctx.paramBinders, ctx.targetTy)
  let instId := mkIdent (`_root_ ++ ctx.userStructName ++ `instInhabitedRecord)
  `(universe $vId in $[$vis?:visibility]? instance $instId:ident $pb:bracketedBinder*
    {$pId : Type $vId} [Inhabited $pId] {$gId : $targetTy} :
    Inhabited ($recApp $gId (fun _ _ ↦ $pId)) :=
    ⟨PolyFunServer.Api.ApiGroup.ofAlt
      (PolyFunServer.Api.ApiSpec.constMapAlt default
        (PolyFunServer.Api.HasApiSpec.toApiSpec $gId))⟩)

/-- Emit `<G>.toApiSpec`, `HasApiSpec`, `<G>.Record`, `ApiGroup`, and `Inhabited` commands. -/
private def buildApiGroupCommands (ctx : ApiGroupCtx) :
    TermElabM (Array (Command × Array (Name × String))) := do
  let toApiSpecName := ctx.userStructName ++ `toApiSpec
  let recordName := ctx.userStructName ++ `Record
  let rToApi := mkIdent (`_root_ ++ toApiSpecName)
  let (rRec, rRecMk) := (mkIdent (`_root_ ++ recordName), mkIdent (`_root_ ++ recordName ++ `mk))
  let vis? ← mkOptVis ctx.isPriv
  let (gId, fId, rId, xId, vId) := (ctx.gId, ctx.fId, ctx.rId, ctx.xId, ctx.vId)
  let recFields ← ctx.fieldNames.mapM fun fn =>
    let fnId := mkIdent fn
    `(Lean.Parser.Command.structSimpleBinder|
      $fnId:ident : PolyFunServer.Api.ApiGroup.Record.{$vId} ($gId.$fnId) $fId)
  let ofAltArgs ← (Array.range ctx.fieldNames.size).mapM fun i => do
    `(PolyFunServer.Api.ApiGroup.ofAlt $(← mkAltProj xId ctx.fieldNames.size i))
  let ofAltBody ← if ctx.fieldNames.isEmpty then `({}) else `($rRecMk $ofAltArgs*)
  let (toApiSpecBody, toAltBody) := (← mkToApiSpecBody gId ctx.fieldNames,
    ← mkToAltBody rId ctx.fieldNames)
  let (toOfBody, ofToBody) ← mkAltLawBodies gId xId ctx.fieldNames
  let recApp ← if ctx.argTerms.isEmpty then `($rRec.{$vId}) else `(@$rRec.{$vId} $(ctx.argTerms)*)
  let specApp ← if ctx.argTerms.isEmpty then `($rToApi) else `(@$rToApi $(ctx.argTerms)*)
  let (pb, targetTy, sIn, sOut) := (ctx.paramBinders, ctx.targetTy, ctx.sInTerm, ctx.sOutTerm)
  let toApiCmd ← `(@[api_spec_simp] $[$vis?:visibility]? def $rToApi $pb:bracketedBinder*
    ($gId : $targetTy) : PolyFunServer.Api.ApiSpec $sIn $sOut := $toApiSpecBody)
  let hasApiCmd ← `($[$vis?:visibility]? instance $pb:bracketedBinder* :
    PolyFunServer.Api.HasApiSpec $targetTy $sIn $sOut where toApiSpec := $specApp)
  let recCmd ← `(universe $vId in $[$vis?:visibility]? structure $rRec $pb:bracketedBinder*
    ($gId : $targetTy)
    ($fId : ∀ {A B : Type}, PolyFunServer.Api.StateOptic $sIn $sOut A B →
      PolyFunServer.Api.Endpoint A B → Type $vId) : Type $vId where $[$recFields]*)
  let instCmd ← `(universe $vId in @[reducible] $[$vis?:visibility]? instance $pb:bracketedBinder* :
    PolyFunServer.Api.ApiGroup.{$vId} $targetTy $sIn $sOut where
      Record := $recApp
      toAlt := fun {$gId $fId} $rId ↦ $toAltBody
      ofAlt := fun {$gId $fId} $xId ↦ $ofAltBody
      toAlt_ofAlt := $toOfBody
      ofAlt_toAlt := $ofToBody)
  let inhabCmd ← mkRecordInhabitedCmd ctx vis? recApp
  let mut recDocs := #[(recordName,
    s!"Named record view for `{ctx.userStructName}` (derived by `ApiGroup`).")]
  for fn in ctx.fieldNames do
    recDocs := recDocs.push (recordName ++ fn,
      s!"Projected entry for route `{fn}` in `{ctx.userStructName}` (derived by `ApiGroup`).")
  let specDoc := s!"Compiled `ApiSpec` for `{ctx.userStructName}` (derived by `ApiGroup`)."
  return #[(toApiCmd, #[(toApiSpecName, specDoc)]), (hasApiCmd, #[]),
           (recCmd, recDocs), (instCmd, #[]), (inhabCmd, #[])]

/-- Validate field sorts (`Type 1`) and unify shared `(S_in, S_out)` across all `ApiGroup`
fields. -/
private def inferGroupStates (structName : Name) (fieldNames : Array Name) (ctorType : Expr) :
    TermElabM (Expr × Expr) :=
  forallTelescopeReducing ctorType fun fields _ => do
    if fields.isEmpty then
      return (Lean.mkConst ``PUnit [Level.one], Lean.mkConst ``PUnit [Level.one])
    let sIn ← mkFreshExprMVar (mkSort Level.one)
    let sOut ← mkFreshExprMVar (mkSort Level.one)
    for i in [:fields.size] do
      let fType ← inferType fields[i]!
      let fSort ← inferType fType
      if !(← isDefEq fSort (mkSort (Level.succ Level.one))) then
        throwError "deriving ApiGroup: field '{fieldNames[i]!}' of type '{fType}' does not live \
          in `Type 1`\n  (expected `Endpoint`, `ApiSpec`, or `ApiGroup`)"
      let cls := mkApp3 (Lean.mkConst ``PolyFunServer.Api.ApiGroup [Level.zero]) fType sIn sOut
      try
        let _ ← synthInstance cls
      catch ex =>
        if ex.isInterrupt || ex.isRuntime then throw ex
        throwError "deriving ApiGroup: field '{fieldNames[i]!}' of type '{fType}' is not a \
          compatible `ApiGroup`"
    let sIn ← instantiateMVars sIn
    let sOut ← instantiateMVars sOut
    if sIn.hasMVar || sOut.hasMVar then
      throwError "deriving ApiGroup: could not infer state types for '{structName}'"
    return (sIn, sOut)

/-- Generate `<G>.toApiSpec`, `<G>.Record.{v}`, and `instance : ApiGroup.{v} <G> S_in S_out`. -/
private def mkApiGroupCmds (indVal : InductiveVal) (levelNames : List Name) :
    TermElabM (Array (Command × Array (Name × String))) := do
  let env ← getEnv
  if !isStructure env indVal.name then
    throwError "deriving ApiGroup: '{indVal.name}' is not a structure"
  if indVal.numIndices != 0 || !indVal.levelParams.isEmpty then
    throwError "deriving ApiGroup: '{indVal.name}' must be a non-indexed, monomorphic structure"
  forallTelescopeReducing indVal.type fun params resSort => do
    if !(← isDefEq resSort (mkSort (Level.succ Level.one))) then
      throwError "deriving ApiGroup: '{indVal.name}' must live in `Type 1` \
        (e.g. `structure Foo : Type 1 where` for empty route groups)"
    let pInfo ← collectParams indVal params
    withLCtx pInfo.lctx (← getLocalInstances) do
      let fieldNames := getStructureFields env indVal.name
      let ctorInfo ← getConstInfoCtor indVal.ctors[0]!
      let ctorType ← instantiateForall ctorInfo.type pInfo.paramFVars
      let (sInExpr, sOutExpr) ← inferGroupStates indVal.name fieldNames ctorType
      let isPriv := isPrivateName indVal.name
      let structIdent := mkCIdent indVal.name
      let targetTy ← if pInfo.argTerms.isEmpty then `($structIdent)
                     else `(@$structIdent $(pInfo.argTerms)*)
      let used0 := fieldNames.foldl (fun acc fn ↦ acc.push (nameLeafStr fn "")) pInfo.usedNames
      let fresh (base : String) (u : Array String) :=
        let s := freshFieldName u base
        (mkIdent (Name.mkSimple s), u.push s)
      let (gId, used1) := fresh "g" used0
      let (fId, used2) := fresh "F" used1
      let (rId, used3) := fresh "r" used2
      let (xId, used4) := fresh "x" used3
      let usedV := levelNames.foldl (fun acc n ↦ acc.push n.toString) used4
      let (vId, used5) := fresh "v" usedV
      let (pId, _) := fresh "P" used5
      buildApiGroupCommands {
        paramBinders := pInfo.binders
        argTerms := pInfo.argTerms
        fieldNames
        sInTerm := ← exprToTerm sInExpr
        sOutTerm := ← exprToTerm sOutExpr
        isPriv
        userStructName := if isPriv then privateToUserName indVal.name else indVal.name
        targetTy, gId, fId, rId, xId, vId, pId
      }

/-- Map an error constructor leaf name to a conventional 4xx/5xx `Std.Http.Status` name. -/
private def inferErrorStatusCtor (raw : String) : Name :=
  let s := raw.toLower
  let has (sub : String) : Bool := (s.splitOn sub).length > 1
  if s == "notfound" || has "notfound" then `notFound
  else if has "unauthorized" || has "unauthenticated" || has "invalidcredentials" ||
      has "invalidmfa" || has "expired" || has "revoked" then `unauthorized
  else if has "forbidden" || has "denied" then `forbidden
  else if has "exists" || has "conflict" then `conflict
  else if has "toolarge" then `payloadTooLarge
  else if has "toomanyrequests" || has "ratelimited" then `tooManyRequests
  else if has "unprocessable" then `unprocessableContent
  else if has "unavailable" then `serviceUnavailable
  else if has "timeout" || has "timedout" then `gatewayTimeout
  else if has "internal" || has "servererror" then `internalServerError
  else `badRequest

/-- Build `instance : ErrorStatus T` mapping constructor names to 4xx/5xx statuses. -/
private def mkErrorStatusCmd (indVal : InductiveVal) : TermElabM Command := do
  if indVal.numIndices != 0 || !indVal.levelParams.isEmpty then
    throwError "deriving ErrorStatus: '{indVal.name}' must be non-indexed and monomorphic"
  if indVal.ctors.isEmpty then
    throwError "deriving ErrorStatus: '{indVal.name}' has no constructors"
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for ctorName in indVal.ctors do
    let ci ← getConstInfoCtor ctorName
    let ctorId := mkIdent (Name.mkSimple (nameLeafStr ctorName ""))
    let stId := mkIdent (inferErrorStatusCtor (nameLeafStr ctorName ""))
    let wilds : Array Term := Array.replicate ci.numFields (← `(_))
    let pat ← if wilds.isEmpty then `(.$ctorId) else `(.$ctorId $wilds*)
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => .$stId))
  let vis? ← mkOptVis (isPrivateName indVal.name)
  let tyId := mkCIdent indVal.name
  `($[$vis?:visibility]? instance : PolyFunServer.Api.ErrorStatus $tyId where
      toStatus := fun e ↦ match e with $alts:matchAlt*)

/-- Deriving handler for `ErrorStatus` (and `HttpError` alias). -/
def mkErrorStatusHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size != 1 then return false
  let some (.inductInfo indVal) := (← getEnv).find? declNames[0]! | return false
  let cmd ← liftTermElabM (mkErrorStatusCmd indVal)
  elabCommand cmd
  return true

/-- Deriving handler for `PolyFunServer.Api.ApiGroup`. -/
def mkApiGroupHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size != 1 then return false
  let some (.inductInfo indVal) := (← getEnv).find? declNames[0]! | return false
  let levelNames ← getLevelNames
  let cmds ← liftTermElabM (mkApiGroupCmds indVal levelNames)
  elabCmdsWithDocs (isPrivateName indVal.name) cmds
  return true

initialize
  registerDerivingHandler ``PolyFunServer.Api.ApiGroup mkApiGroupHandler
  registerDerivingHandler ``PolyFunServer.Api.ErrorStatus mkErrorStatusHandler
  registerDerivingHandler ``PolyFunServer.Api.HttpError mkErrorStatusHandler

end PolyFunServer.Api.Deriving
