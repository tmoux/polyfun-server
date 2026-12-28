module

public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Term
public meta import PolyFunServer.Schema.Derive
public import PolyFunServer.Api.Group

/-!
# Deriving handlers for `StateGuards` and `ApiGroup`, and inline `when%` / `prism%` macros

* `deriving StateGuards`: generates per-constructor `<Type>.<ctor>Pred : S → Bool` or
  `<Type>.<ctor>Preview : S → Option C` abbreviations for any non-indexed `Type 0` inductive
  state type:
  * 0 explicit `Type 0` fields → `<Type>.<ctor>Pred : S → Bool`.
  * 1 explicit `Type 0` field → `<Type>.<ctor>Preview : S → Option Field`.
  * Multiple non-dependent explicit `Type 0` fields → right-nested `×` preview.
  * Multiple dependent explicit `Type 0` fields → right-nested `Sigma` preview.
* `deriving ApiGroup`: generates `@[api_spec_simp]`-tagged `<Struct>.toApiSpec`,
  `<Struct>.Record.{v}`, and `instance : ApiGroup.{v} <Struct> S_in S_out` for any non-indexed,
  monomorphic `Type 1` structure (optionally parameterized) whose fields live in `Type 1` and
  implement `ApiGroup S_in S_out`.
* `when%` / `prism%`: inline multi-constructor state guard macros.
-/

@[expose] public section

namespace PolyFunServer.Api

/-- Marker class for `deriving StateGuards`, generating `<Type>.<ctor>Pred : S → Bool` or
`<Type>.<ctor>Preview : S → Option C` for each constructor of an inductive state type. -/
class StateGuards (S : Type) : Prop where

/-- Inline predicate guard matching one or more patterns, automatically appending `| _ => false`
when the arms are not already exhaustive: `when% | .unauth | .closed`. -/
syntax (name := whenGuard) "when%" withPosition((colGe "| " term)+) : term

/-- Inline prism guard matching patterns and extracting context, wrapping each right-hand side
in `some (...)` and automatically appending `| _ => none` when the arms are not already exhaustive:
`prism% | .active u | .locked u | .stepUp u => u`. -/
syntax (name := prismGuard) "prism%" withPosition((colGe "| " sepBy1(term, " | ") " => " term)+) :
  term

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

/-- Elaborate `withoutCatchAll` first in an isolated message log; if it succeeds without errors
or synthetic error terms, keep it (avoiding redundant-alternative warnings). Otherwise fall back
cleanly to `withCatchAll`. -/
private def elabGuardMatch (withCatchAll withoutCatchAll : Term) (expectedType? : Option Expr) :
    TermElabM Expr := do
  let saved ← saveState
  let savedLog ← Core.getMessageLog
  Core.resetMessageLog
  try
    let e ← withoutErrToSorry <| withSynthesize <| elabTerm withoutCatchAll expectedType?
    let e ← instantiateMVars e
    let specLog ← Core.getMessageLog
    if !specLog.hasErrors && !e.hasSorry then
      Core.setMessageLog (savedLog.append specLog)
      return e
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then
      restoreState saved
      throw ex
  restoreState saved
  elabTerm withCatchAll expectedType?

/-- Build a right-nested tuple `(a₀, (a₁, ... aₙ))` for a non-empty array of terms. -/
private def mkRightTuple (items : Array Term) : TermElabM Term := do
  let mut acc := items[items.size - 1]!
  for i in [:items.size - 1] do
    acc ← `(($(items[items.size - 2 - i]!), $acc))
  return acc

/-- Build right-nested dependent `Sigma` type and optional payload term. -/
private def mkRightSigmaType (vars : Array Ident) (types : Array Term) : TermElabM Term := do
  let last := vars.size - 1
  let mut tyAcc : Term := types[last]!
  for i in [:vars.size - 1] do
    let idx := last - 1 - i
    tyAcc ← `(Sigma fun ($(vars[idx]!) : $(types[idx]!)) ↦ $tyAcc)
  return tyAcc

/-- Build an annotated right-nested dependent `Sigma` value for dependent constructor fields. -/
private def mkRightSigmaVal (vars : Array Ident) (types : Array Term) :
    TermElabM (Term × Term) := do
  let last := vars.size - 1
  let mut valAcc : Term := vars[last]!
  for i in [:vars.size - 1] do
    valAcc ← `(Sigma.mk $(vars[last - 1 - i]!) $valAcc)
  let tyAcc ← mkRightSigmaType vars types
  return (← `(($valAcc : $tyAcc)), tyAcc)

/-- Collected fresh parameter binders and arguments for a deriving target inductive. -/
private structure ParamInfo where
  paramFVars : Array Expr
  usedNames : Array String
  lctx : LocalContext
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  argTerms : Array Term
  paramPatArgs : Array Term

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
    let mut paramPatArgs : Array Term := #[]
    for i in [:paramFVars.size] do
      let decl ← paramFVars[i]!.fvarId!.getDecl
      let pId := mkIdent paramNames[i]!
      let pTy ← exprToTerm decl.type
      let b ← if decl.binderInfo.isInstImplicit then `(bracketedBinder| [$pId : $pTy])
              else `(bracketedBinder| {$pId : $pTy})
      binders := binders.push b
      argTerms := argTerms.push pId
      paramPatArgs := paramPatArgs.push (← if ← isProp decl.type then `(.($pId)) else `(_))
    return { paramFVars, usedNames, lctx, binders, argTerms, paramPatArgs }

/-! ## Inline `when%` and `prism%` guard macros -/

/-- Term elaborator for `when% | pat₁ | pat₂ ...` predicate state guards. -/
@[term_elab PolyFunServer.Api.whenGuard]
def elabWhenGuard : TermElab := fun stx expectedType? => do
  match stx with
  | `(when% $[| $pats:term]*) =>
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for pat in pats do
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => true))
    let altsWith := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => false))
    elabGuardMatch
      (← `(fun s ↦ match s with $altsWith:matchAlt*))
      (← `(fun s ↦ match s with $alts:matchAlt*))
      expectedType?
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
    elabGuardMatch
      (← `(fun s ↦ match s with $altsWith:matchAlt*))
      (← `(fun s ↦ match s with $alts:matchAlt*))
      expectedType?
  | _ => throwUnsupportedSyntax

/-! ## `deriving StateGuards` -/

/-- Classify constructor fields into pattern vars and explicit `Type 0` data fields. -/
private def scanCtorFields (ctorName : Name) (fields : Array Expr) (usedInit : Array String) :
    TermElabM (LocalContext × Array Ident × Array Ident × Array Expr × Bool) := do
  let mut patVars : Array Ident := #[]
  let mut dataFVars : Array FVarId := #[]
  let mut dataVars : Array Ident := #[]
  let mut dataExprs : Array Expr := #[]
  let mut nonDataFVars : Array FVarId := #[]
  let mut hasDep := false
  let mut fieldLctx ← getLCtx
  let mut fieldUsed := usedInit
  for fIdx in [:fields.size] do
    let fvar := fields[fIdx]!
    let decl ← fvar.fvarId!.getDecl
    let vStr := freshFieldName fieldUsed s!"a{fIdx}"
    fieldUsed := fieldUsed.push vStr
    let vName := Name.mkSimple vStr
    let vId := mkIdent vName
    patVars := patVars.push vId
    fieldLctx := fieldLctx.setUserName fvar.fvarId! vName
    if decl.binderInfo.isExplicit && (← isDefEq (← inferType decl.type) (mkSort Level.one)) then
      if decl.type.hasAnyFVar (fun id => nonDataFVars.contains id) then
        throwError "deriving StateGuards: constructor '{ctorName}' has data field \
          '{decl.userName}' depending on a non-data (implicit/Prop) field; \
          define its prism manually"
      if decl.type.hasAnyFVar (fun id => dataFVars.contains id) then
        hasDep := true
      dataFVars := dataFVars.push fvar.fvarId!
      dataVars := dataVars.push vId
      dataExprs := dataExprs.push decl.type
    else
      nonDataFVars := nonDataFVars.push fvar.fvarId!
  return (fieldLctx, patVars, dataVars, dataExprs, hasDep)

/-- Build the guard lambda body and optional context type for a single constructor. -/
private def mkCtorGuardBody (ctorName : Name) (ctorType : Expr) (pInfo : ParamInfo)
    (needCatchAll : Bool) (sId : Ident) : TermElabM (Term × Bool × Option Term) :=
  forallTelescopeReducing ctorType fun fields _ => do
    let used0 := pInfo.usedNames.push sId.getId.toString
    let (fieldLctx, patVars, dataVars, dataExprs, hasDep) ← scanCtorFields ctorName fields used0
    let ctorId := mkCIdent ctorName
    let allArgs : Array Term := pInfo.paramPatArgs ++ patVars.map fun v => (v : Term)
    let ctorPat ← if allArgs.isEmpty then `(@$ctorId) else `(@$ctorId $allArgs*)
    if dataVars.isEmpty then
      let mut alts := #[← `(Lean.Parser.Term.matchAltExpr| | $ctorPat => true)]
      if needCatchAll then
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => false))
      return (← `(fun $sId ↦ match $sId:term with $alts:matchAlt*), true, none)
    let (payload, ctxTy) ← withLCtx fieldLctx (← getLocalInstances) do
      let dataTerms ← dataExprs.mapM exprToTerm
      if hasDep then
        mkRightSigmaVal dataVars dataTerms
      else
        let mut tyAcc : Term := dataTerms[dataTerms.size - 1]!
        for i in [:dataTerms.size - 1] do
          tyAcc ← `($(dataTerms[dataTerms.size - 2 - i]!) × $tyAcc)
        pure (← mkRightTuple (dataVars.map fun v => (v : Term)), tyAcc)
    let mut alts := #[← `(Lean.Parser.Term.matchAltExpr| | $ctorPat => some $payload)]
    if needCatchAll then
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
    return (← `(fun $sId ↦ match $sId:term with $alts:matchAlt*), false, some ctxTy)

/-- Generate `<Type>.<ctor>Pred` or `<Type>.<ctor>Preview` abbreviations and the `StateGuards`
marker instance for `indVal`. -/
private def mkStateGuardsCmds (indVal : InductiveVal) :
    TermElabM (Array (Command × Array (Name × String))) :=
  forallTelescopeReducing indVal.type fun params _ => do
    let pInfo ← collectParams indVal params
    withLCtx pInfo.lctx (← getLocalInstances) do
      let indIdent := mkCIdent indVal.name
      let targetTy ← if pInfo.argTerms.isEmpty then `($indIdent)
                     else `(@$indIdent $(pInfo.argTerms)*)
      let isPriv := isPrivateName indVal.name
      let vis? ← mkOptVis isPriv
      let userIndName := if isPriv then privateToUserName indVal.name else indVal.name
      let needCatchAll := indVal.ctors.length > 1
      let sId := mkIdent (← mkFreshUserName `s)
      let mut cmds : Array (Command × Array (Name × String)) := #[]
      for cIdx in [:indVal.ctors.length] do
        let ctorName := indVal.ctors[cIdx]!
        let ctorInfo ← getConstInfoCtor ctorName
        let ctorLeaf := nameLeafStr ctorName.eraseMacroScopes s!"ctor{cIdx}"
        let ctorType ← instantiateForall ctorInfo.type pInfo.paramFVars
        let (body, isPred, ctxTy?) ← mkCtorGuardBody ctorName ctorType pInfo needCatchAll sId
        let gName := userIndName ++ Name.mkSimple (ctorLeaf ++ if isPred then "Pred" else "Preview")
        let rId := mkIdent (`_root_ ++ gName)
        let retTy ← match ctxTy? with | none => `(Bool) | some ct => `(Option $ct)
        let cmd ← `($[$vis?:visibility]? abbrev $rId $(pInfo.binders):bracketedBinder* :
                      $targetTy → $retTy := $body)
        let uCtor := (if isPrivateName ctorName then privateToUserName ctorName
                      else ctorName).eraseMacroScopes
        let doc := s!"State guard function matching `{uCtor}` (derived by `StateGuards`)."
        cmds := cmds.push (cmd, #[(gName, doc)])
      let instCmd ← `($[$vis?:visibility]? instance $(pInfo.binders):bracketedBinder* :
                        PolyFunServer.Api.StateGuards $targetTy := ⟨⟩)
      return cmds.push (instCmd, #[])

/-- Deriving handler for `PolyFunServer.Api.StateGuards`. -/
def mkStateGuardsHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size != 1 then return false
  let some (.inductInfo indVal) := (← getEnv).find? declNames[0]! | return false
  if indVal.numIndices != 0 || !indVal.levelParams.isEmpty then return false
  let isType0 ← liftTermElabM do
    forallTelescopeReducing indVal.type fun _ res => isDefEq res (mkSort Level.one)
  if !isType0 then return false
  let cmds ← liftTermElabM (mkStateGuardsCmds indVal)
  elabCmdsWithDocs (isPrivateName indVal.name) cmds
  return true

initialize
  registerDerivingHandler ``PolyFunServer.Api.StateGuards mkStateGuardsHandler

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

/-- Emit `<G>.toApiSpec`, `HasApiSpec`, `<G>.Record`, and `ApiGroup` commands. -/
private def buildApiGroupCommands (ctx : ApiGroupCtx) :
    TermElabM (Array (Command × Array (Name × String))) := do
  let toApiSpecName := ctx.userStructName ++ `toApiSpec
  let recordName := ctx.userStructName ++ `Record
  let rToApi := mkIdent (`_root_ ++ toApiSpecName)
  let rRec := mkIdent (`_root_ ++ recordName)
  let rRecMk := mkIdent (`_root_ ++ recordName ++ `mk)
  let vis? ← mkOptVis ctx.isPriv
  let (gId, fId, rId, xId, vId) := (ctx.gId, ctx.fId, ctx.rId, ctx.xId, ctx.vId)
  let recFields ← ctx.fieldNames.mapM fun fn => do
    let fnId := mkIdent fn
    `(Lean.Parser.Command.structSimpleBinder|
      $fnId:ident : PolyFunServer.Api.ApiGroup.Record.{$vId} ($gId.$fnId) $fId)
  let ofAltArgs ← (Array.range ctx.fieldNames.size).mapM fun i => do
    `(PolyFunServer.Api.ApiGroup.ofAlt $(← mkAltProj xId ctx.fieldNames.size i))
  let ofAltBody ← if ctx.fieldNames.isEmpty then `({}) else `($rRecMk $ofAltArgs*)
  let toApiSpecBody ← mkToApiSpecBody gId ctx.fieldNames
  let toAltBody ← mkToAltBody rId ctx.fieldNames
  let (toOfBody, ofToBody) ← mkAltLawBodies gId xId ctx.fieldNames
  let recApp ← if ctx.argTerms.isEmpty then `($rRec.{$vId})
               else `(@$rRec.{$vId} $(ctx.argTerms)*)
  let specApp ← if ctx.argTerms.isEmpty then `($rToApi)
                else `(@$rToApi $(ctx.argTerms)*)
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
  let mut recDocs := #[(recordName,
    s!"Named record view for `{ctx.userStructName}` (derived by `ApiGroup`).")]
  for fn in ctx.fieldNames do
    recDocs := recDocs.push (recordName ++ fn,
      s!"Projected entry for route `{fn}` in `{ctx.userStructName}` (derived by `ApiGroup`).")
  let specDoc := s!"Compiled `ApiSpec` for `{ctx.userStructName}` (derived by `ApiGroup`)."
  return #[(toApiCmd, #[(toApiSpecName, specDoc)]), (hasApiCmd, #[]),
           (recCmd, recDocs), (instCmd, #[])]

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
          in `Type 1` (expected `Endpoint`, `ApiSpec`, or `ApiGroup`)"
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
      let (vId, _) := fresh "v" usedV
      buildApiGroupCommands {
        paramBinders := pInfo.binders
        argTerms := pInfo.argTerms
        fieldNames
        sInTerm := ← exprToTerm sInExpr
        sOutTerm := ← exprToTerm sOutExpr
        isPriv
        userStructName := if isPriv then privateToUserName indVal.name else indVal.name
        targetTy, gId, fId, rId, xId, vId
      }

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

end PolyFunServer.Api.Deriving
