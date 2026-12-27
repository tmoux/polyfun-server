module

public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Term
public import PolyFunServer.Api.Spec

/-!
# Deriving handler for `StateGuards` and inline `when%` / `prism%` guard macros

Automatically derives per-constructor `StateGuard` abbreviations (`<Type>.<ctor>Guard`) for any
non-indexed `Type 0` inductive state type with non-dependent explicit data fields, eliminating
repetitive boilerplate:

* Constructors with 0 explicit `Type 0` fields derive `StateGuard.when` (predicate guard, no extra
  handler argument). Implicit, typeclass-instance, and `Prop` constructor fields are ignored.
* Constructors with 1 explicit `Type 0` field derive `StateGuard.ofPrism` extracting the payload
  directly.
* Constructors with multiple non-dependent explicit `Type 0` fields derive `StateGuard.ofPrism`
  extracting a right-nested tuple matching Lean's `×` pattern matching.

Also provides inline `when%` and `prism%` macros for ad-hoc multi-constructor guards:
```lean
abbrev authedGuard : StateGuard SessionState :=
  prism% | .active u | .locked u | .stepUp u => u
```
-/

@[expose] public section

namespace PolyFunServer.Api

/-- Marker class for `deriving StateGuards`, generating `<Type>.<ctor>Guard : StateGuard <Type>`
for each constructor of an inductive state type. -/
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

/-- Term elaborator for `when% | pat₁ | pat₂ ...` predicate state guards. -/
@[term_elab PolyFunServer.Api.whenGuard]
def elabWhenGuard : TermElab := fun stx expectedType? => do
  match stx with
  | `(when% $[| $pats:term]*) =>
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for pat in pats do
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => true))
    let altsWithCatchAll := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => false))
    let withCatchAll ←
      `(PolyFunServer.Api.StateGuard.when fun s ↦ match s with $altsWithCatchAll:matchAlt*)
    let withoutCatchAll ←
      `(PolyFunServer.Api.StateGuard.when fun s ↦ match s with $alts:matchAlt*)
    elabGuardMatch withCatchAll withoutCatchAll expectedType?
  | _ => throwUnsupportedSyntax

/-- Term elaborator for `prism% | pat => rhs ...` prism state guards. -/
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
    let withCatchAll ←
      `(PolyFunServer.Api.StateGuard.ofPrism fun s ↦ match s with $altsWithCatchAll:matchAlt*)
    let withoutCatchAll ←
      `(PolyFunServer.Api.StateGuard.ofPrism fun s ↦ match s with $alts:matchAlt*)
    elabGuardMatch withCatchAll withoutCatchAll expectedType?
  | _ => throwUnsupportedSyntax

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

/-- Generate `<Type>.<ctor>Guard` abbreviations (with docstrings) and a `StateGuards` marker
instance for `indVal`. -/
private def mkStateGuardsCmds (indVal : InductiveVal) :
    TermElabM (Array (Command × Option (Name × String))) := do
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
        -- Use inaccessible pattern `.($pIdent)` for `Prop` params so match compilation
        -- does not leave unsolved proof metavariables.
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
      let mut cmds : Array (Command × Option (Name × String)) := #[]
      let needCatchAll := indVal.ctors.length > 1
      let sId := mkIdent (← mkFreshUserName `s)
      for cIdx in [:indVal.ctors.length] do
        let ctorName := indVal.ctors[cIdx]!
        let ctorInfo ← getConstInfoCtor ctorName
        let ctorLeaf := nameLeafStr ctorName.eraseMacroScopes s!"ctor{cIdx}"
        let guardName := userIndName ++ Name.mkSimple (ctorLeaf ++ "Guard")
        let rootGuardIdent := mkIdent (`_root_ ++ guardName)
        let ctorType ← instantiateForall ctorInfo.type paramFVars
        let guardBody ← forallTelescopeReducing ctorType fun fields _ => do
          let mut patVars : Array Ident := #[]
          let mut dataVars : Array Term := #[]
          let mut seenFieldFVars : Array FVarId := #[]
          for fIdx in [:fields.size] do
            let fvar := fields[fIdx]!
            let decl ← fvar.fvarId!.getDecl
            let vId := mkIdent (← mkFreshUserName (`a |>.appendIndexAfter fIdx))
            patVars := patVars.push vId
            let isExplicitType0 :=
              decl.binderInfo.isExplicit && (← isDefEq (← inferType decl.type) (mkSort Level.one))
            if isExplicitType0 then
              if decl.type.hasAnyFVar (fun id => seenFieldFVars.contains id) then
                throwError "deriving StateGuards: constructor '{ctorName}' has dependent data \
                  field '{decl.userName}'; define its prism guard manually"
              dataVars := dataVars.push vId
            seenFieldFVars := seenFieldFVars.push fvar.fvarId!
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
            `(PolyFunServer.Api.StateGuard.when fun $sId ↦ $matchTerm)
          else
            let payload ← mkRightTuple dataVars
            let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[
              ← `(Lean.Parser.Term.matchAltExpr| | $ctorPat => some $payload)
            ]
            if needCatchAll then
              alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
            let matchTerm ← `(match $sId:term with $alts:matchAlt*)
            `(PolyFunServer.Api.StateGuard.ofPrism fun $sId ↦ $matchTerm)
        let cmd ←
          if isPriv then
            `(private abbrev $rootGuardIdent $paramBinders:bracketedBinder* :
                PolyFunServer.Api.StateGuard $targetTy :=
              $guardBody)
          else
            `(abbrev $rootGuardIdent $paramBinders:bracketedBinder* :
                PolyFunServer.Api.StateGuard $targetTy :=
              $guardBody)
        let userCtorName :=
          (if isPrivateName ctorName then privateToUserName ctorName else ctorName).eraseMacroScopes
        let doc := s!"State guard matching `{userCtorName}` (derived by `StateGuards`)."
        cmds := cmds.push (cmd, some (guardName, doc))
      let instCmd ←
        if isPriv then
          `(private instance $paramBinders:bracketedBinder* :
              PolyFunServer.Api.StateGuards $targetTy := ⟨⟩)
        else
          `(instance $paramBinders:bracketedBinder* :
              PolyFunServer.Api.StateGuards $targetTy := ⟨⟩)
      cmds := cmds.push (instCmd, none)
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
  let isPriv := isPrivateName indVal.name
  for (cmd, docInfo?) in cmds do
    let envBefore ← getEnv
    elabCommand cmd
    if let some (guardName, doc) := docInfo? then
      let declBefore := if isPriv then mkPrivateName envBefore guardName else guardName
      let env ← getEnv
      let declName := if isPriv then mkPrivateName env guardName else guardName
      if !envBefore.contains declBefore && env.contains declName then
        addDocStringCore declName doc
  return true

initialize
  registerDerivingHandler ``PolyFunServer.Api.StateGuards mkStateGuardsHandler

end PolyFunServer.Api.Deriving
