module

public meta import Lean.Elab.Deriving.Basic
public import PolyFunServer.Schema.Classes

/-!
# Deriving handlers for `WireCodec`, `LawfulWireCodec`, and `Wire`

Automatically derives `WireCodec` and kernel-verified `LawfulWireCodec` instances for
non-recursive, non-indexed `Type 0` structures and inductive types:

* `structure` types derive named-field `Schema.record` schemas using the declared field names.
* `inductive` types derive named-tag `Schema.tagged` schemas using the declared constructor names
  (with `.scalar .unit` for 0-argument constructors, the payload schema directly for 1-argument
  constructors, and a nested `Schema.record` for multi-argument constructors).
* Polymorphic type parameters `(α : Type)` automatically receive `[WireCodec α]` (and
  `[LawfulWireCodec α]` for `LawfulWireCodec`).

Usage:
```lean
structure User where
  name : String
  age : Nat
  deriving DecidableEq, Repr, Wire
```
-/

public meta section

namespace PolyFunServer.Schema.Deriving

open Lean Elab Meta Command Term Lean.Parser.Term

/-- Extract a printable leaf string from a `Name` without calling partial projections. -/
def nameLeafStr (n : Name) (fallback : String) : String :=
  if n.hasMacroScopes then
    fallback
  else
    match n with
    | .str _ s => if !s.isEmpty then s else fallback
    | _ => fallback

/-- Choose a name not already present in `used`, appending `_1`, `_2`, ... if needed. -/
def freshName (used : Array String) (base : String) : String := Id.run do
  if !used.contains base then
    return base
  let mut k := 1
  while used.contains s!"{base}_{k}" do
    k := k + 1
  return s!"{base}_{k}"

/-- Choose distinct field names for a multi-argument constructor's fields. -/
private def mkCtorFieldNames (names : Array Name) : Array String := Id.run do
  let mut used : Array String := #[]
  let mut out : Array String := #[]
  for i in [:names.size] do
    let final := freshName used (nameLeafStr names[i]! s!"arg{i}")
    used := used.push final
    out := out.push final
  return out

/-- Build nested `Prod.snd` projections `(w.2.2...1)` selecting field index `idx` from a
right-nested `Entries.RecordDenote` tuple `base`. -/
private def mkRecordProj (base : Term) (idx : Nat) : TermElabM Term := do
  let mut cur := base
  for _ in [:idx] do
    cur ← `($cur.2)
  `($cur.1)

/-- Wrap `inner` in `idx` layers of `Sum.inr` around `Sum.inl` (for both values and patterns). -/
private def mkTaggedSum (inner : Term) (idx : Nat) : TermElabM Term := do
  let mut cur ← `(Sum.inl $inner)
  for _ in [:idx] do
    cur ← `(Sum.inr $cur)
  return cur

/-- Build the trailing empty-variant pattern `.inr (.inr ... e)` after `count` variants. -/
private def mkTaggedEmptyPat (varId : Ident) (count : Nat) : TermElabM Term := do
  let mut cur : Term := varId
  for _ in [:count] do
    cur ← `(Sum.inr $cur)
  return cur

/-- Build a right-nested `Entries` term from `(name, schemaTerm)` pairs. -/
private def mkEntriesTerm (entries : Array (String × Term)) : TermElabM Term := do
  let mut acc ← `(PolyFunServer.Schema.Entries.nil)
  for (name, sch) in entries.reverse do
    acc ← `(PolyFunServer.Schema.Entries.cons $(quote name) none $sch $acc)
  return acc

/-- Build a right-nested wire tuple `(t₀, (t₁, ... ()))` for a record payload. -/
private def mkWireTuple (items : Array Term) : TermElabM Term := do
  let mut acc ← `(())
  for item in items.reverse do
    acc ← `(($item, $acc))
  return acc

/-- Shared record-codec builder for both structures and multi-argument constructors: produces the
`Schema.record` term, right-nested wire tuple `toWire` body, and `ofWire` `do`-bindings. -/
private def mkRecordCodec (wId : Ident) (fields : Array (String × Term × Term × Ident)) :
    TermElabM (Term × Term × Array (TSyntax ``Lean.Parser.Term.doSeqItem)) := do
  let mut entries : Array (String × Term) := #[]
  let mut toWireItems : Array Term := #[]
  let mut doStmts : Array (TSyntax ``Lean.Parser.Term.doSeqItem) := #[]
  for i in [:fields.size] do
    let (fStr, fTypeTerm, valTerm, outVar) := fields[i]!
    entries := entries.push (fStr, ← `(PolyFunServer.Schema.WireCodec.schema (α := $fTypeTerm)))
    toWireItems := toWireItems.push
      (← `(PolyFunServer.Schema.WireCodec.toWire (α := $fTypeTerm) $valTerm))
    let wProj ← mkRecordProj wId i
    doStmts := doStmts.push (← `(Lean.Parser.Term.doSeqItem|
      let $outVar ← PolyFunServer.Schema.WireCodec.ofWire (α := $fTypeTerm) $wProj))
  let entriesTerm ← mkEntriesTerm entries
  let schemaTerm ← `(PolyFunServer.Schema.Schema.record $entriesTerm)
  let toWireBody ← mkWireTuple toWireItems
  return (schemaTerm, toWireBody, doStmts)

/-- Convert a local `Expr` into a `Term` with proof/depth truncation disabled so delaborated types
never emit `⋯` placeholders. -/
def exprToTerm (e : Expr) : TermElabM Term :=
  withOptions (fun o => o.setBool `pp.proofs true |>.setBool `pp.deepTerms true) do
    PrettyPrinter.delab e

/-- Parameter setup for deriving an instance on `indVal`: binders, applied target type, and
parameter `fvar`s in a collision-free local context. -/
private structure ParamSetup where
  /-- Binders for the inductive type's parameters (preserving `.instImplicit`). -/
  paramBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  /-- Typeclass constraint binders `[WireCodec p]` (and `[LawfulWireCodec p]`). -/
  instBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  /-- Applied target type term `T` or `@T p₀ p₁ ...`. -/
  targetType : Term
  /-- Parameter identifiers matching `paramBinders`. -/
  paramNames : Array Name
  /-- Parameter `fvar` expressions in telescope order. -/
  paramFVars : Array Expr
  /-- Subset of `paramFVars` whose type is `Type 0`. -/
  typeParamFVars : Array Expr

private def withParamSetup {α : Type} (indVal : InductiveVal) (includeLawful : Bool)
    (k : ParamSetup → TermElabM α) : TermElabM α := do
  forallTelescopeReducing indVal.type fun params _ => do
    let paramFVars := params.extract 0 indVal.numParams
    let mut lctx ← getLCtx
    let mut usedNames : Array String := #[]
    let mut paramNames : Array Name := #[]
    for i in [:paramFVars.size] do
      let fvar := paramFVars[i]!
      let decl ← fvar.fvarId!.getDecl
      let freshStr := freshName usedNames (nameLeafStr decl.userName s!"p{i}")
      usedNames := usedNames.push freshStr
      let freshNm := Name.mkSimple freshStr
      paramNames := paramNames.push freshNm
      lctx := lctx.setUserName fvar.fvarId! freshNm
    withLCtx lctx (← getLocalInstances) do
      let mut paramBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut instBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut argTerms : Array Term := #[]
      let mut typeParamFVars : Array Expr := #[]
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
        if (← isDefEq decl.type (mkSort Level.one)) then
          typeParamFVars := typeParamFVars.push fvar
          instBinders := instBinders.push
            (← `(bracketedBinder| [PolyFunServer.Schema.WireCodec $pIdent]))
          if includeLawful then
            instBinders := instBinders.push
              (← `(bracketedBinder| [PolyFunServer.Schema.LawfulWireCodec $pIdent]))
      let indIdent := mkCIdent indVal.name
      let targetType ←
        if argTerms.isEmpty then `($indIdent)
        else `(@$indIdent $argTerms*)
      k { paramBinders, instBinders, targetType, paramNames, paramFVars, typeParamFVars }

/-- Run `k` in a local context extended with `[WireCodec p]` instances for each `Type 0`
parameter. -/
private def withSchemaLocalInsts {α : Type} (typeParamFVars : Array Expr) (idx : Nat)
    (k : TermElabM α) : TermElabM α := do
  if h : idx < typeParamFVars.size then
    let p := typeParamFVars[idx]
    let instTy := mkApp (mkConst ``PolyFunServer.Schema.WireCodec) p
    withLocalDecl (← mkFreshUserName `inst) .instImplicit instTy fun _ =>
      withSchemaLocalInsts typeParamFVars (idx + 1) k
  else
    k

/-- Check basic eligibility of an inductive type for `WireCodec` / `LawfulWireCodec` deriving,
reporting actionable diagnostics when unsupported shapes (recursive, indexed, universe-polymorphic,
or higher-sort types) are requested. -/
private def checkEligible (classLabel : String) (declNames : Array Name) :
    CommandElabM (Option InductiveVal) := do
  if declNames.size != 1 then
    return none
  let declName := declNames[0]!
  let some (.inductInfo indVal) := (← getEnv).find? declName
    | return none
  if indVal.isRec || indVal.isNested then
    throwError
      "cannot derive {classLabel} for recursive/nested inductive `{declName}`: \
       `Schema` is a closed non-recursive universe; provide a manual `{classLabel}` instance \
       instead"
  if indVal.numIndices != 0 then
    throwError
      "cannot derive {classLabel} for indexed inductive `{declName}`: \
       only non-indexed `Type 0` types are supported"
  if !indVal.levelParams.isEmpty then
    throwError
      "cannot derive {classLabel} for universe-polymorphic type `{declName}`: \
       `Schema` only models `Type 0` values"
  let isType0 ← liftTermElabM do
    forallTelescopeReducing indVal.type fun _ res => isDefEq res (mkSort Level.one)
  if !isType0 then
    throwError
      "cannot derive {classLabel} for `{declName}`: expected a `Type 0` type"
  return some indVal

/-- Derive `WireCodec` for a `structure` type as a named-field `Schema.record`. -/
private def mkStructWireCodec (indVal : InductiveVal) : TermElabM Command :=
  withParamSetup indVal false fun ps => do
    let env ← getEnv
    let fieldNames := getStructureFieldsFlattened env indVal.name (includeSubobjectFields := false)
    let xName ← mkFreshUserName `x
    let xId := mkIdent xName
    let wId := mkIdent (← mkFreshUserName `w)
    let targetExpr := mkAppN (mkConst indVal.name) ps.paramFVars
    let fieldInfos ← withLocalDeclD xName targetExpr fun xFVar => do
      let mut out : Array (String × Term × Ident) := #[]
      for i in [:fieldNames.size] do
        let fname := fieldNames[i]!
        let fStr := nameLeafStr fname.eraseMacroScopes s!"field{i}"
        let fIdent := mkIdent fname
        let projExpr ← elabTerm (← `($xId.$fIdent)) none
        let fieldType ← instantiateMVars (← inferType projExpr)
        if fieldType.containsFVar xFVar.fvarId! then
          throwError
            "cannot derive WireCodec for `{indVal.name}`: field `{fname}` depends on earlier fields"
        if !(← isDefEq (← inferType fieldType) (mkSort Level.one)) then
          throwError
            "cannot derive WireCodec for `{indVal.name}`: field `{fname}` is not in `Type 0`"
        out := out.push (fStr, ← exprToTerm fieldType, fIdent)
      pure out
    let mut recFields : Array (String × Term × Term × Ident) := #[]
    let mut fieldInits : Array (TSyntax ``Lean.Parser.Term.structInstField) := #[]
    for i in [:fieldInfos.size] do
      let (fStr, fTypeTerm, fIdent) := fieldInfos[i]!
      let vId := mkIdent (← mkFreshUserName (`f |>.appendIndexAfter i))
      recFields := recFields.push (fStr, fTypeTerm, ← `(($xId).$fIdent), vId)
      fieldInits := fieldInits.push
        (← `(Lean.Parser.Term.structInstField| $fIdent:ident := $vId))
    let (schemaTerm, toWireBody, doStmts) ← mkRecordCodec wId recFields
    let targetTy := ps.targetType
    let retStmt ←
      if fieldInits.isEmpty then
        `(Lean.Parser.Term.doSeqItem| pure ({} : $targetTy))
      else
        `(Lean.Parser.Term.doSeqItem| pure ({ $[$fieldInits:structInstField],* } : $targetTy))
    let allStmts := doStmts.push retStmt
    let ofWireBody ← `(do $allStmts*)
    let binders := ps.paramBinders ++ ps.instBinders
    `(instance $binders:bracketedBinder* : PolyFunServer.Schema.WireCodec $targetTy where
        schema := $schemaTerm
        toWire := fun $xId ↦ $toWireBody
        ofWire := fun $wId ↦ $ofWireBody)

/-- Inspect a constructor's non-dependent `Type 0` field types, raw names, and fresh binder ids. -/
private def inspectCtorFields (indVal : InductiveVal) (ctorName : Name) (fields : Array Expr) :
    TermElabM (Array Term × Array Name × Array Ident) := do
  let mut fieldTypes : Array Term := #[]
  let mut rawNames : Array Name := #[]
  let mut patVars : Array Ident := #[]
  for fIdx in [:fields.size] do
    let decl ← fields[fIdx]!.fvarId!.getDecl
    if decl.type.hasAnyFVar (fun fid => fields[:fIdx].any (·.fvarId! == fid)) then
      throwError
        "cannot derive WireCodec for `{indVal.name}`: constructor `{ctorName}` has dependent field"
    if !(← isDefEq (← inferType decl.type) (mkSort Level.one)) then
      throwError
        "cannot derive WireCodec for `{indVal.name}`: constructor `{ctorName}` has \
         non-`Type 0` field"
    fieldTypes := fieldTypes.push (← exprToTerm decl.type)
    rawNames := rawNames.push decl.userName
    patVars := patVars.push (mkIdent (← mkFreshUserName (`a |>.appendIndexAfter fIdx)))
  return (fieldTypes, rawNames, patVars)

/-- Build the applied constructor expression using exact parameter names (handles phantom
params). -/
private def mkCtorApp (ctorName : Name) (paramNames : Array Name) (patVars : Array Ident) :
    TermElabM Term := do
  let ctorId := mkCIdent ctorName
  let allArgs : Array Term := (paramNames.map mkIdent) ++ patVars.map fun v => (v : Term)
  if allArgs.isEmpty then `(@$ctorId) else `(@$ctorId $allArgs*)

/-- Build schema, `toWire` alt, and `ofWire` alt for a single constructor. -/
private def mkCtorCodec (indVal : InductiveVal) (ps : ParamSetup) (cIdx : Nat) :
    TermElabM (String × Term × TSyntax ``Lean.Parser.Term.matchAlt ×
      TSyntax ``Lean.Parser.Term.matchAlt) := do
  let ctorName := indVal.ctors[cIdx]!
  let ctorInfo ← getConstInfoCtor ctorName
  let tagStr := nameLeafStr ctorName.eraseMacroScopes s!"ctor{cIdx}"
  let ctorType ← instantiateForall ctorInfo.type ps.paramFVars
  let (varSchema, toAlt, ofAlt) ← forallTelescopeReducing ctorType fun fields _ => do
    let (fieldTypes, rawNames, patVars) ← inspectCtorFields indVal ctorName fields
    let ctorTerm ← mkCtorApp ctorName ps.paramNames patVars
    let patWilds : Array Term ← Array.replicate indVal.numParams () |>.mapM fun _ => `(_)
    let ctorPatArgs : Array Term := patWilds ++ patVars.map fun v => (v : Term)
    let ctorPat ← if ctorPatArgs.isEmpty then `(@$(mkCIdent ctorName))
      else `(@$(mkCIdent ctorName) $ctorPatArgs*)
    match fields.size with
    | 0 =>
      let sch ← `(PolyFunServer.Schema.Schema.scalar .unit)
      let tAlt ← `(Lean.Parser.Term.matchAltExpr| | $ctorPat => $(← mkTaggedSum (← `(())) cIdx))
      let oAlt ← `(Lean.Parser.Term.matchAltExpr|
        | $(← mkTaggedSum (← `(_)) cIdx) => Except.ok $ctorTerm)
      pure (sch, tAlt, oAlt)
    | 1 =>
      let ty0 := fieldTypes[0]!
      let v0 := patVars[0]!
      let pvId := mkIdent (← mkFreshUserName `pw)
      let sch ← `(PolyFunServer.Schema.WireCodec.schema (α := $ty0))
      let w0 ← `(PolyFunServer.Schema.WireCodec.toWire (α := $ty0) $v0)
      let tAlt ← `(Lean.Parser.Term.matchAltExpr| | $ctorPat => $(← mkTaggedSum w0 cIdx))
      let oAlt ← `(Lean.Parser.Term.matchAltExpr|
        | $(← mkTaggedSum pvId cIdx) =>
          (PolyFunServer.Schema.WireCodec.ofWire (α := $ty0) $pvId).map (fun $v0 ↦ $ctorTerm))
      pure (sch, tAlt, oAlt)
    | n =>
      let fNames := mkCtorFieldNames rawNames
      let pvId := mkIdent (← mkFreshUserName `pw)
      let mut recFields : Array (String × Term × Term × Ident) := #[]
      for j in [:n] do
        recFields := recFields.push (fNames[j]!, fieldTypes[j]!, (patVars[j]! : Term), patVars[j]!)
      let (sch, tup, doStmts) ← mkRecordCodec pvId recFields
      let tAlt ← `(Lean.Parser.Term.matchAltExpr| | $ctorPat => $(← mkTaggedSum tup cIdx))
      let allStmts := doStmts.push (← `(Lean.Parser.Term.doSeqItem| pure $ctorTerm))
      let oAlt ← `(Lean.Parser.Term.matchAltExpr| | $(← mkTaggedSum pvId cIdx) => do $allStmts*)
      pure (sch, tAlt, oAlt)
  return (tagStr, varSchema, toAlt, ofAlt)

/-- Derive `WireCodec` for a general `inductive` type as a named-tag `Schema.tagged`. -/
private def mkInductWireCodec (indVal : InductiveVal) : TermElabM Command :=
  withParamSetup indVal false fun ps => do
    let xId := mkIdent (← mkFreshUserName `x)
    let wId := mkIdent (← mkFreshUserName `w)
    let targetTy := ps.targetType
    let binders := ps.paramBinders ++ ps.instBinders
    if indVal.ctors.isEmpty then
      return ← `(instance $binders:bracketedBinder* : PolyFunServer.Schema.WireCodec $targetTy where
        schema := PolyFunServer.Schema.Schema.tagged .nil
        toWire := fun $xId ↦ nomatch $xId
        ofWire := fun $wId ↦ nomatch $wId)
    let mut variantEntries : Array (String × Term) := #[]
    let mut toAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    let mut ofAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for cIdx in [:indVal.ctors.length] do
      let (tagStr, varSchema, toAlt, ofAlt) ← mkCtorCodec indVal ps cIdx
      variantEntries := variantEntries.push (tagStr, varSchema)
      toAlts := toAlts.push toAlt
      ofAlts := ofAlts.push ofAlt
    let emptyVar := mkIdent (← mkFreshUserName `e)
    let emptyPat ← mkTaggedEmptyPat emptyVar indVal.ctors.length
    ofAlts := ofAlts.push (← `(Lean.Parser.Term.matchAltExpr| | $emptyPat => nomatch $emptyVar))
    let schemaTerm ← `(PolyFunServer.Schema.Schema.tagged $(← mkEntriesTerm variantEntries))
    `(instance $binders:bracketedBinder* : PolyFunServer.Schema.WireCodec $targetTy where
        schema := $schemaTerm
        toWire := fun $xId ↦ match $xId:term with $toAlts:matchAlt*
        ofWire := fun $wId ↦ match $wId:term with $ofAlts:matchAlt*)

/-- Derive `LawfulWireCodec` for any `structure` or `inductive` whose `WireCodec` was derived by
`mkWireCodecHandler`. -/
private def mkLawfulWireCodec (indVal : InductiveVal) : TermElabM Command :=
  withParamSetup indVal true fun ps => do
    let targetTy := ps.targetType
    let binders := ps.paramBinders ++ ps.instBinders
    let targetExpr := mkAppN (mkConst indVal.name) ps.paramFVars
    let instExpr ← withSchemaLocalInsts ps.typeParamFVars 0 do
      try
        synthInstance (mkApp (mkConst ``PolyFunServer.Schema.WireCodec) targetExpr)
      catch _ =>
        throwError
          "cannot derive LawfulWireCodec for `{indVal.name}`: no `WireCodec` instance found \
           (derive `WireCodec` first)"
    let some instConstName := instExpr.getAppFn.constName?
      | throwError
          "cannot derive LawfulWireCodec for `{indVal.name}`: unable to identify \
           `WireCodec` instance constant"
    let instId := mkCIdent instConstName
    if indVal.ctors.isEmpty then
      return ← `(instance $binders:bracketedBinder* :
          PolyFunServer.Schema.LawfulWireCodec $targetTy where
        wf := by unfold $instId:ident; rfl
        ofWire_toWire := fun x ↦ nomatch x)
    `(instance $binders:bracketedBinder* : PolyFunServer.Schema.LawfulWireCodec $targetTy where
        wf := by
          unfold $instId:ident
          try dsimp only
          simp only [PolyFunServer.Schema.Schema.WF, PolyFunServer.Schema.Schema.isWF,
            PolyFunServer.Schema.Schema.isWFFor, PolyFunServer.Schema.Entries.isWF,
            PolyFunServer.Schema.Entries.isWFFor, PolyFunServer.Schema.Entries.names,
            PolyFunServer.Schema.LawfulWireCodec.wf, Bool.and_true, Bool.true_and]
          all_goals first | rfl | decide
        ofWire_toWire := fun x ↦ by
          cases x <;> first
            | rfl
            | (unfold $instId:ident
               try dsimp only
               simp only [PolyFunServer.Schema.LawfulWireCodec.ofWire_toWire,
                 bind, Except.bind, pure, Except.pure, Except.map]))

/-- Deriving handler for `PolyFunServer.Schema.WireCodec`. -/
def mkWireCodecHandler (declNames : Array Name) : CommandElabM Bool := do
  let some indVal ← checkEligible "WireCodec" declNames | return false
  let cmd ← liftTermElabM do
    if isStructure (← getEnv) indVal.name then mkStructWireCodec indVal
    else mkInductWireCodec indVal
  elabCommand cmd
  return true

/-- Deriving handler for `PolyFunServer.Schema.LawfulWireCodec`. -/
def mkLawfulWireCodecHandler (declNames : Array Name) : CommandElabM Bool := do
  let some indVal ← checkEligible "LawfulWireCodec" declNames | return false
  let cmd ← liftTermElabM (mkLawfulWireCodec indVal)
  elabCommand cmd
  return true

/-- Deriving handler for `PolyFunServer.Schema.Wire` (emits both `WireCodec` and
`LawfulWireCodec`). -/
def mkWireHandler (declNames : Array Name) : CommandElabM Bool := do
  if !(← mkWireCodecHandler declNames) then return false
  mkLawfulWireCodecHandler declNames

initialize
  registerDerivingHandler ``PolyFunServer.Schema.WireCodec mkWireCodecHandler
  registerDerivingHandler ``PolyFunServer.Schema.LawfulWireCodec mkLawfulWireCodecHandler
  registerDerivingHandler ``PolyFunServer.Schema.Wire mkWireHandler

end PolyFunServer.Schema.Deriving
