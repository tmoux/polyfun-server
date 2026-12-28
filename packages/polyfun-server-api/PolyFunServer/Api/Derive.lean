module

public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Term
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
  monomorphic structure (optionally parameterized) whose fields are `Endpoint S_in S_out` or
  nested `ApiGroup` values.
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

/-! ## Shared helpers -/

/-- Elaborate a list of commands and attach docstrings to newly created declarations without
overwriting existing documentation. -/
private def elabCmdsWithDocs (isPriv : Bool)
    (cmds : Array (Command × Array (Name × String))) : CommandElabM Unit := do
  for (cmd, docs) in cmds do
    let envBefore ← getEnv
    elabCommand cmd
    let env ← getEnv
    for (targetName, doc) in docs do
      let declBefore := if isPriv then mkPrivateName envBefore targetName else targetName
      let declName := if isPriv then mkPrivateName env targetName else targetName
      if !envBefore.contains declBefore && env.contains declName then
        addDocStringCore declName doc

/-- Check whether a message string reports a redundant match alternative. -/
private def isRedundantAltMsg (msg : String) : Bool :=
  (msg.splitOn "edundant alternative").length > 1

/-- Elaborate a guard `match` term with a catch-all arm first; if the catch-all is reported as
redundant (either via a logged message or an exception because the user's arms are already
exhaustive or include a wildcard), retry without it. -/
private def elabGuardMatch (withCatchAll withoutCatchAll : Term) (expectedType? : Option Expr) :
    TermElabM Expr := do
  let saved ← saveState
  let prevMsgCount := (← Core.getMessageLog).toList.length
  let retryWithout : TermElabM Expr := do
    restoreState saved
    elabTerm withoutCatchAll expectedType?
  try
    let e ← elabTerm withCatchAll expectedType?
    let newMsgs := (← Core.getMessageLog).toList.drop prevMsgCount
    let mut redundant := false
    for m in newMsgs do
      if isRedundantAltMsg (← m.toString) then
        redundant := true
        break
    if redundant then
      retryWithout
    else
      return e
  catch e =>
    if isRedundantAltMsg (← e.toMessageData.toString) then
      retryWithout
    else
      throw e

/-- Extract a printable leaf string from a `Name` without partial projections. -/
private def nameLeafStr (n : Name) (fallback : String) : String :=
  if n.hasMacroScopes then
    fallback
  else
    match n with
    | .str _ s => if !s.isEmpty then s else fallback
    | _ => fallback

/-- Choose a name not already present in `used`, appending `_1`, `_2`, ... if needed. -/
private def freshName (used : Array String) (base : String) : String := Id.run do
  if !used.contains base then
    return base
  let mut k := 1
  while used.contains s!"{base}_{k}" do
    k := k + 1
  return s!"{base}_{k}"

/-- Convert a local `Expr` into a `Term` without proof/depth truncation. -/
private def exprToTerm (e : Expr) : TermElabM Term :=
  withOptions (fun o => o.setBool `pp.proofs true |>.setBool `pp.deepTerms true) do
    PrettyPrinter.delab e

/-- Build a right-nested tuple `(a₀, (a₁, ... aₙ))` for a non-empty array of terms. -/
private def mkRightTuple (items : Array Term) : TermElabM Term := do
  let mut acc := items[items.size - 1]!
  for i in [:items.size - 1] do
    let item := items[items.size - 2 - i]!
    acc ← `(($item, $acc))
  return acc

/-- Build an annotated right-nested dependent `Sigma` payload
`(⟨a₀, ⟨a₁, ...⟩⟩ : Σ (a₀ : T₀), Σ (a₁ : T₁), ...)` for dependent constructor fields. -/
private def mkRightSigma (vars : Array Ident) (types : Array Term) : TermElabM Term := do
  let last := vars.size - 1
  let mut valAcc : Term := vars[last]!
  let mut tyAcc : Term := types[last]!
  for i in [:vars.size - 1] do
    let idx := last - 1 - i
    let v := vars[idx]!
    let ty := types[idx]!
    valAcc ← `(Sigma.mk $v $valAcc)
    tyAcc ← `(Sigma fun ($v : $ty) ↦ $tyAcc)
  `(($valAcc : $tyAcc))

/-! ## Inline `when%` and `prism%` guard macros -/

/-- Term elaborator for `when% | pat₁ | pat₂ ...` predicate state guards. -/
@[term_elab PolyFunServer.Api.whenGuard]
def elabWhenGuard : TermElab := fun stx expectedType? => do
  match stx with
  | `(when% $[| $pats:term]*) =>
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for pat in pats do
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => true))
    let altsWithCatchAll := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => false))
    let withCatchAll ← `(fun s ↦ match s with $altsWithCatchAll:matchAlt*)
    let withoutCatchAll ← `(fun s ↦ match s with $alts:matchAlt*)
    elabGuardMatch withCatchAll withoutCatchAll expectedType?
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
    let altsWithCatchAll := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
    let withCatchAll ← `(fun s ↦ match s with $altsWithCatchAll:matchAlt*)
    let withoutCatchAll ← `(fun s ↦ match s with $alts:matchAlt*)
    elabGuardMatch withCatchAll withoutCatchAll expectedType?
  | _ => throwUnsupportedSyntax

/-! ## `deriving StateGuards` -/

/-- Generate `<Type>.<ctor>Pred` or `<Type>.<ctor>Preview` abbreviations (with docstrings) and a
`StateGuards` marker instance for `indVal`. -/
private def mkStateGuardsCmds (indVal : InductiveVal) :
    TermElabM (Array (Command × Array (Name × String))) := do
  forallTelescopeReducing indVal.type fun params _ => do
    let paramFVars := params.extract 0 indVal.numParams
    let mut lctx ← getLCtx
    let mut usedNames : Array String := #[]
    let mut paramNames : Array Name := #[]
    for i in [:paramFVars.size] do
      let fvar := paramFVars[i]!
      let decl ← fvar.fvarId!.getDecl
      let base := nameLeafStr decl.userName s!"p{i}"
      let freshStr := freshName usedNames base
      usedNames := usedNames.push freshStr
      let freshNm := Name.mkSimple freshStr
      paramNames := paramNames.push freshNm
      lctx := lctx.setUserName fvar.fvarId! freshNm
    withLCtx lctx (← getLocalInstances) do
      let mut paramBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut argTerms : Array Term := #[]
      let mut paramPatArgs : Array Term := #[]
      for i in [:paramFVars.size] do
        let fvar := paramFVars[i]!
        let decl ← fvar.fvarId!.getDecl
        let pIdent := mkIdent paramNames[i]!
        let pType ← exprToTerm decl.type
        let binder ←
          if decl.binderInfo.isInstImplicit then
            `(bracketedBinder| [$pIdent : $pType])
          else
            `(bracketedBinder| {$pIdent : $pType})
        paramBinders := paramBinders.push binder
        argTerms := argTerms.push pIdent
        if (← isProp decl.type) then
          paramPatArgs := paramPatArgs.push (← `(.($pIdent)))
        else
          paramPatArgs := paramPatArgs.push (← `(_))
      let indIdent := mkCIdent indVal.name
      let targetTy ←
        if argTerms.isEmpty then `($indIdent)
        else `(@$indIdent $argTerms*)
      let isPriv := isPrivateName indVal.name
      let userIndName := if isPriv then privateToUserName indVal.name else indVal.name
      let mut cmds : Array (Command × Array (Name × String)) := #[]
      let needCatchAll := indVal.ctors.length > 1
      let sId := mkIdent (← mkFreshUserName `s)
      for cIdx in [:indVal.ctors.length] do
        let ctorName := indVal.ctors[cIdx]!
        let ctorInfo ← getConstInfoCtor ctorName
        let ctorLeaf := nameLeafStr ctorName.eraseMacroScopes s!"ctor{cIdx}"
        let ctorType ← instantiateForall ctorInfo.type paramFVars
        let (guardBody, isPred, ctxTy?) ← forallTelescopeReducing ctorType fun fields _ => do
          let mut patVars : Array Ident := #[]
          let mut dataFVars : Array FVarId := #[]
          let mut dataVars : Array Ident := #[]
          let mut dataExprs : Array Expr := #[]
          let mut nonDataFVars : Array FVarId := #[]
          let mut hasDep := false
          let mut fieldLctx ← getLCtx
          let mut fieldUsed := usedNames.push sId.getId.toString
          for fIdx in [:fields.size] do
            let fvar := fields[fIdx]!
            let decl ← fvar.fvarId!.getDecl
            let vStr := freshName fieldUsed s!"a{fIdx}"
            fieldUsed := fieldUsed.push vStr
            let vName := Name.mkSimple vStr
            let vId := mkIdent vName
            patVars := patVars.push vId
            fieldLctx := fieldLctx.setUserName fvar.fvarId! vName
            let isExplicitType0 :=
              decl.binderInfo.isExplicit && (← isDefEq (← inferType decl.type) (mkSort Level.one))
            if isExplicitType0 then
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
          let ctorId := mkCIdent ctorName
          let allArgs : Array Term := paramPatArgs ++ patVars.map fun v => (v : Term)
          let ctorPat ←
            if allArgs.isEmpty then `(@$ctorId)
            else `(@$ctorId $allArgs*)
          if dataVars.isEmpty then
            let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[
              ← `(Lean.Parser.Term.matchAltExpr| | $ctorPat => true)
            ]
            if needCatchAll then
              alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => false))
            let matchTerm ← `(match $sId:term with $alts:matchAlt*)
            pure (← `(fun $sId ↦ $matchTerm), true, none)
          else
            let (payload, ctxTy) ←
              if hasDep then
                withLCtx fieldLctx (← getLocalInstances) do
                  let dataTerms ← dataExprs.mapM exprToTerm
                  let p ← mkRightSigma dataVars dataTerms
                  let last := dataVars.size - 1
                  let mut tyAcc : Term := dataTerms[last]!
                  for i in [:dataVars.size - 1] do
                    let idx := last - 1 - i
                    let v := dataVars[idx]!
                    let ty := dataTerms[idx]!
                    tyAcc ← `(Sigma fun ($v : $ty) ↦ $tyAcc)
                  pure (p, tyAcc)
              else
                let dataTerms ← withLCtx fieldLctx (← getLocalInstances) do
                  dataExprs.mapM exprToTerm
                let mut tyAcc : Term := dataTerms[dataTerms.size - 1]!
                for i in [:dataTerms.size - 1] do
                  let ty := dataTerms[dataTerms.size - 2 - i]!
                  tyAcc ← `($ty × $tyAcc)
                pure (← mkRightTuple (dataVars.map fun v => (v : Term)), tyAcc)
            let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[
              ← `(Lean.Parser.Term.matchAltExpr| | $ctorPat => some $payload)
            ]
            if needCatchAll then
              alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
            let matchTerm ← `(match $sId:term with $alts:matchAlt*)
            pure (← `(fun $sId ↦ $matchTerm), false, some ctxTy)
        let suffix := if isPred then "Pred" else "Preview"
        let gName := userIndName ++ Name.mkSimple (ctorLeaf ++ suffix)
        let rGuardIdent := mkIdent (`_root_ ++ gName)
        let retTy ← match ctxTy? with
          | none => `(Bool)
          | some ct => `(Option $ct)
        let cmd ←
          if isPriv then
            `(private abbrev $rGuardIdent $paramBinders:bracketedBinder* :
                $targetTy → $retTy := $guardBody)
          else
            `(abbrev $rGuardIdent $paramBinders:bracketedBinder* :
                $targetTy → $retTy := $guardBody)
        let userCtorName :=
          (if isPrivateName ctorName then privateToUserName ctorName else ctorName).eraseMacroScopes
        let doc := s!"State guard function matching `{userCtorName}` (derived by `StateGuards`)."
        cmds := cmds.push (cmd, #[(gName, doc)])
      let instCmd ←
        if isPriv then
          `(private instance $paramBinders:bracketedBinder* :
              PolyFunServer.Api.StateGuards $targetTy := ⟨⟩)
        else
          `(instance $paramBinders:bracketedBinder* :
              PolyFunServer.Api.StateGuards $targetTy := ⟨⟩)
      cmds := cmds.push (instCmd, #[])
      return cmds

/-- Deriving handler for `PolyFunServer.Api.StateGuards`. -/
def mkStateGuardsHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size != 1 then
    return false
  let declName := declNames[0]!
  let some (.inductInfo indVal) := (← getEnv).find? declName
    | return false
  if indVal.numIndices != 0 || !indVal.levelParams.isEmpty then
    return false
  let isType0 ← liftTermElabM do
    forallTelescopeReducing indVal.type fun _ res => isDefEq res (mkSort Level.one)
  if !isType0 then
    return false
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

/-- Build the `ApiSpec`, `Record`, and `toAlt`/`ofAlt` term bodies for `mkApiGroupCmds`. -/
private def buildApiGroupCommands (ctx : ApiGroupCtx) :
    TermElabM (Array (Command × Array (Name × String))) := do
  let toApiSpecName := ctx.userStructName ++ `toApiSpec
  let recordName := ctx.userStructName ++ `Record
  let rootToApiSpec := mkIdent (`_root_ ++ toApiSpecName)
  let rootRecord := mkIdent (`_root_ ++ recordName)
  let rootRecordMk := mkIdent (`_root_ ++ recordName ++ `mk)
  let gId := ctx.gId
  let fId := ctx.fId
  let rId := ctx.rId
  let xId := ctx.xId
  let vId := ctx.vId
  let fieldNames := ctx.fieldNames
  let projField (base : Ident) (fn : Name) : TermElabM Term := do
    let fIdent := mkIdent fn
    `($base.$fIdent)
  let altProj (i : Nat) : TermElabM Term := do
    let mut cur : Term := xId
    if fieldNames.size > 1 then
      for _ in [:i] do
        cur ← `(PolyFunServer.Api.HandlerAlt.right $cur)
      if i + 1 < fieldNames.size then
        cur ← `(PolyFunServer.Api.HandlerAlt.left $cur)
    return cur
  let toApiSpecBody ←
    if fieldNames.isEmpty then
      `(PolyFunServer.Api.ApiSpec.empty)
    else
      let mut acc ← `(PolyFunServer.Api.HasApiSpec.toApiSpec
        $(← projField gId fieldNames[fieldNames.size - 1]!))
      for i in [:fieldNames.size - 1] do
        let fn := fieldNames[fieldNames.size - 2 - i]!
        let lhs ← `(PolyFunServer.Api.HasApiSpec.toApiSpec $(← projField gId fn))
        acc ← `(PolyFunServer.Api.ApiSpec.alt $lhs $acc)
      pure acc
  let mut recFields : Array (TSyntax ``Lean.Parser.Command.structSimpleBinder) := #[]
  for fn in fieldNames do
    let fnIdent := mkIdent fn
    let gProj ← projField gId fn
    let fld ← `(Lean.Parser.Command.structSimpleBinder|
      $fnIdent:ident : PolyFunServer.Api.ApiGroup.Record.{$vId} $gProj $fId)
    recFields := recFields.push fld
  let toAltBody ←
    if fieldNames.isEmpty then
      `(PUnit.unit)
    else
      let mut acc ← `(PolyFunServer.Api.ApiGroup.toAlt
        $(← projField rId fieldNames[fieldNames.size - 1]!))
      for i in [:fieldNames.size - 1] do
        let fn := fieldNames[fieldNames.size - 2 - i]!
        let lhs ← `(PolyFunServer.Api.ApiGroup.toAlt $(← projField rId fn))
        acc ← `(PolyFunServer.Api.HandlerAlt.mk $lhs $acc)
      pure acc
  let mut ofAltArgs : Array Term := #[]
  for i in [:fieldNames.size] do
    ofAltArgs := ofAltArgs.push (← `(PolyFunServer.Api.ApiGroup.ofAlt $(← altProj i)))
  let ofAltBody ←
    if fieldNames.isEmpty then `({})
    else `($rootRecordMk $ofAltArgs*)
  let toAltOfAltBody ←
    if fieldNames.isEmpty then
      `(fun x ↦ by cases x; rfl)
    else if fieldNames.size == 1 then
      let f0 := mkIdent fieldNames[0]!
      `(fun {$gId _} $xId ↦ by
        dsimp only
        exact PolyFunServer.Api.ApiGroup.toAlt_ofAlt (g := ($gId.$f0)) $xId)
    else
      let mut acc ← `(PolyFunServer.Api.ApiGroup.toAlt_ofAlt
        $(← altProj (fieldNames.size - 1)))
      for i in [:fieldNames.size - 1] do
        let idx := fieldNames.size - 2 - i
        let lhs ← `(PolyFunServer.Api.ApiGroup.toAlt_ofAlt $(← altProj idx))
        acc ← `(congrArg₂ PolyFunServer.Api.HandlerAlt.mk $lhs $acc)
      `(fun $xId ↦ $acc)
  let ofAltToAltBody ←
    if fieldNames.isEmpty then
      `(fun r ↦ by cases r; rfl)
    else if fieldNames.size == 1 then
      `(fun {$gId _} r ↦ by
        cases r
        dsimp only
        exact congrArg _ (PolyFunServer.Api.ApiGroup.ofAlt_toAlt _))
    else
      `(fun {$gId _} r ↦ by
        cases r
        dsimp only
        congr <;> exact PolyFunServer.Api.ApiGroup.ofAlt_toAlt _)
  let recordApplied ←
    if ctx.argTerms.isEmpty then `($rootRecord.{$vId})
    else `(@$rootRecord.{$vId} $(ctx.argTerms)*)
  let toApiSpecApplied ←
    if ctx.argTerms.isEmpty then `($rootToApiSpec)
    else `(@$rootToApiSpec $(ctx.argTerms)*)
  let pb := ctx.paramBinders
  let targetTy := ctx.targetTy
  let sInTerm := ctx.sInTerm
  let sOutTerm := ctx.sOutTerm
  let toApiSpecCmd ←
    if ctx.isPriv then
      `(@[api_spec_simp]
        private def $rootToApiSpec $pb:bracketedBinder* ($gId : $targetTy) :
          PolyFunServer.Api.ApiSpec $sInTerm $sOutTerm :=
        $toApiSpecBody)
    else
      `(@[api_spec_simp]
        def $rootToApiSpec $pb:bracketedBinder* ($gId : $targetTy) :
          PolyFunServer.Api.ApiSpec $sInTerm $sOutTerm :=
        $toApiSpecBody)
  let hasApiSpecCmd ←
    if ctx.isPriv then
      `(private instance $pb:bracketedBinder* :
          PolyFunServer.Api.HasApiSpec $targetTy $sInTerm $sOutTerm where
        toApiSpec := $toApiSpecApplied)
    else
      `(instance $pb:bracketedBinder* :
          PolyFunServer.Api.HasApiSpec $targetTy $sInTerm $sOutTerm where
        toApiSpec := $toApiSpecApplied)
  let recordCmd ←
    if ctx.isPriv then
      `(universe $vId in
        private structure $rootRecord $pb:bracketedBinder* ($gId : $targetTy)
          ($fId : ∀ {A B : Type}, PolyFunServer.Api.StateOptic $sInTerm $sOutTerm A B →
            PolyFunServer.Api.Endpoint A B → Type $vId) : Type $vId where
        $[$recFields]*)
    else
      `(universe $vId in
        structure $rootRecord $pb:bracketedBinder* ($gId : $targetTy)
          ($fId : ∀ {A B : Type}, PolyFunServer.Api.StateOptic $sInTerm $sOutTerm A B →
            PolyFunServer.Api.Endpoint A B → Type $vId) : Type $vId where
        $[$recFields]*)
  let instCmd ←
    if ctx.isPriv then
      `(universe $vId in
        private instance $pb:bracketedBinder* :
          PolyFunServer.Api.ApiGroup.{$vId} $targetTy $sInTerm $sOutTerm where
        Record := $recordApplied
        toAlt := fun {$gId $fId} $rId ↦ $toAltBody
        ofAlt := fun {$gId $fId} $xId ↦ $ofAltBody
        toAlt_ofAlt := $toAltOfAltBody
        ofAlt_toAlt := $ofAltToAltBody)
    else
      `(universe $vId in
        instance $pb:bracketedBinder* :
          PolyFunServer.Api.ApiGroup.{$vId} $targetTy $sInTerm $sOutTerm where
        Record := $recordApplied
        toAlt := fun {$gId $fId} $rId ↦ $toAltBody
        ofAlt := fun {$gId $fId} $xId ↦ $ofAltBody
        toAlt_ofAlt := $toAltOfAltBody
        ofAlt_toAlt := $ofAltToAltBody)
  let mut recDocs : Array (Name × String) :=
    #[(recordName, s!"Named record view for `{ctx.userStructName}` (derived by `ApiGroup`).")]
  for fn in fieldNames do
    let fdoc :=
      s!"Projected entry for route `{fn}` in `{ctx.userStructName}` (derived by `ApiGroup`)."
    recDocs := recDocs.push (recordName ++ fn, fdoc)
  let toApiSpecDoc :=
    s!"Compiled `ApiSpec` for `{ctx.userStructName}` (derived by `ApiGroup`)."
  return #[
    (toApiSpecCmd, #[(toApiSpecName, toApiSpecDoc)]),
    (hasApiSpecCmd, #[]),
    (recordCmd, recDocs),
    (instCmd, #[])
  ]

/-- Generate `<G>.toApiSpec` (tagged `@[api_spec_simp]`), `<G>.Record.{v}`, and
`instance : ApiGroup.{v} <G> S_in S_out` for a non-indexed structure (optionally parameterized)
whose fields are `Endpoint S_in S_out` or nested `ApiGroup` values. -/
private def mkApiGroupCmds (indVal : InductiveVal) :
    TermElabM (Array (Command × Array (Name × String))) := do
  let env ← getEnv
  if !isStructure env indVal.name then
    throwError "deriving ApiGroup: '{indVal.name}' is not a structure"
  if indVal.numIndices != 0 || !indVal.levelParams.isEmpty then
    throwError "deriving ApiGroup: '{indVal.name}' must be a non-indexed, monomorphic structure"
  forallTelescopeReducing indVal.type fun params resSort => do
    let paramFVars := params.extract 0 indVal.numParams
    let isType1 ← isDefEq resSort (mkSort (Level.succ Level.one))
    if !isType1 then
      throwError "deriving ApiGroup: '{indVal.name}' must live in `Type 1` \
        (e.g. `structure Foo : Type 1 where` for empty route groups)"
    let mut lctx ← getLCtx
    let mut usedNames : Array String := #[]
    let mut paramNames : Array Name := #[]
    for i in [:paramFVars.size] do
      let decl ← paramFVars[i]!.fvarId!.getDecl
      let base := nameLeafStr decl.userName s!"p{i}"
      let freshStr := freshName usedNames base
      usedNames := usedNames.push freshStr
      let freshNm := Name.mkSimple freshStr
      paramNames := paramNames.push freshNm
      lctx := lctx.setUserName paramFVars[i]!.fvarId! freshNm
    withLCtx lctx (← getLocalInstances) do
      let mut paramBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut argTerms : Array Term := #[]
      for i in [:paramFVars.size] do
        let decl ← paramFVars[i]!.fvarId!.getDecl
        let pIdent := mkIdent paramNames[i]!
        let pType ← exprToTerm decl.type
        let binder ←
          if decl.binderInfo.isInstImplicit then `(bracketedBinder| [$pIdent : $pType])
          else `(bracketedBinder| {$pIdent : $pType})
        paramBinders := paramBinders.push binder
        argTerms := argTerms.push pIdent
      let fieldNames := getStructureFields env indVal.name
      let ctorInfo ← getConstInfoCtor indVal.ctors[0]!
      let ctorType ← instantiateForall ctorInfo.type paramFVars
      let (sInExpr, sOutExpr) ← forallTelescopeReducing ctorType fun fields _ => do
        if fields.isEmpty then
          return (Lean.mkConst ``PUnit [Level.one], Lean.mkConst ``PUnit [Level.one])
        let sIn ← mkFreshExprMVar (mkSort Level.one)
        let sOut ← mkFreshExprMVar (mkSort Level.one)
        for i in [:fields.size] do
          let fType ← inferType fields[i]!
          let cls := mkApp3 (Lean.mkConst ``PolyFunServer.Api.ApiGroup [Level.zero]) fType sIn sOut
          try
            let _ ← synthInstance cls
          catch _ =>
            throwError "deriving ApiGroup: field '{fieldNames[i]!}' of type '{fType}' is not a \
              compatible `ApiGroup`"
        let sIn ← instantiateMVars sIn
        let sOut ← instantiateMVars sOut
        if sIn.hasMVar || sOut.hasMVar then
          throwError "deriving ApiGroup: could not infer state types for '{indVal.name}'"
        return (sIn, sOut)
      let isPriv := isPrivateName indVal.name
      let structIdent := mkCIdent indVal.name
      let targetTy ←
        if argTerms.isEmpty then `($structIdent)
        else `(@$structIdent $argTerms*)
      let usedNames := fieldNames.foldl (fun acc fn ↦ acc.push (nameLeafStr fn "")) usedNames
      let gId := mkIdent (Name.mkSimple (freshName usedNames "g"))
      let usedNames := usedNames.push gId.getId.toString
      let fId := mkIdent (Name.mkSimple (freshName usedNames "F"))
      let usedNames := usedNames.push fId.getId.toString
      let rId := mkIdent (Name.mkSimple (freshName usedNames "r"))
      let usedNames := usedNames.push rId.getId.toString
      let xId := mkIdent (Name.mkSimple (freshName usedNames "x"))
      buildApiGroupCommands {
        paramBinders
        argTerms
        fieldNames
        sInTerm := ← exprToTerm sInExpr
        sOutTerm := ← exprToTerm sOutExpr
        isPriv
        userStructName := if isPriv then privateToUserName indVal.name else indVal.name
        targetTy
        gId, fId, rId, xId
        vId := mkIdent `v
      }

/-- Deriving handler for `PolyFunServer.Api.ApiGroup`. -/
def mkApiGroupHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size != 1 then
    return false
  let declName := declNames[0]!
  let some (.inductInfo indVal) := (← getEnv).find? declName
    | return false
  let cmds ← liftTermElabM (mkApiGroupCmds indVal)
  elabCmdsWithDocs (isPrivateName indVal.name) cmds
  return true

initialize
  registerDerivingHandler ``PolyFunServer.Api.ApiGroup mkApiGroupHandler

end PolyFunServer.Api.Deriving
