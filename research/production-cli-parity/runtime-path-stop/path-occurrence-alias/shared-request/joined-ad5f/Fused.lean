import WriterLaw
import Patchelf.Main
import Lean

open Lean Meta Elab Command
open Patchelf.Elf Patchelf.CLI Patchelf.CLI.OccurrenceComparison

theorem oldRoleF : @PathOccurrences.roleGoal = @originalRoleGoal := by
  funext a b c d e f g
  exact goal_exact a b c d e f g

theorem oldWriteF : replaceMultiplePathsBytes = originalWrite := by
  funext a b c d
  exact write_exact a b c d

theorem oldShrinkF : @ShrinkPath.selectRole.{u} = @originalSelectRole.{u} := by
  funext m inst p a r
  exact @shrink_exact m inst p a r

namespace WholeProof
private def equation (n : Name) := `PreEquation ++ n

private def previousPrimary (rows : Array (Nat × ByteArray)) :=
  let last := fun (tag : Nat) => (rows.filter (fun (k,_) => k == tag)).back?.map Prod.snd
  (last 29).orElse (fun _ => last 15)

private def currentPrimary (rows : Array (Nat × ByteArray)) :=
  (ShrinkPath.occurrences rows Prod.fst Prod.snd).1

private theorem primaryEq : currentPrimary = previousPrimary :=
  funext lastText

private def flagReplacement : MetaM Expr := do
  let body := (← getConstInfo `Patchelf.CLI.flagFile).value!
  withLocalDeclD `pick (← inferType (mkConst ``currentPrimary)) fun pick => do
    let newBody := body.replace fun t => Id.run do
      let candidate := match t with
        | .proj `Prod 0 e => some e
        | _ => if t.isAppOfArity `Prod.fst 3 then some t.getAppArgs[2]! else none
      if let some e := candidate then
        if e.getAppFn.isConstOf `Patchelf.Elf.ShrinkPath.occurrences then
          let args := e.getAppArgs
          return some (mkApp pick args[2]!)
      return none
    if newBody == body then throwError "no primary projection in flagFile body"
    mkCongrArg (← mkLambdaFVars #[pick] newBody) (mkConst ``primaryEq)

set_option maxHeartbeats 3000000 in
private def derive (original : Environment) (helpers : NameSet) (n : Name)
    (bindings : List (Name × Name × Name)) : MetaM Unit := do
  let some base := original.find? n | throwError "unknown original {n}"
  let active ← getConstInfo n
  unless base.type == active.type do throwError "declaration type changed for {n}"
  let ls := base.levelParams.map Level.param
  let mut rhs := (base.value!).replace fun t => match t with
    | .const nm us => if helpers.contains nm then some (mkConst (`OriginalKernel ++ nm) us) else none
    | _ => none
  let mut proof : Option Expr := none
  for (src, to, law) in bindings do
    -- Every application in this ordinary root is monomorphic except selectRole.
    -- The actual universe arguments come from the archived expression itself.
    let saved ← IO.mkRef (#[] : Array (List Level))
    rhs.forEach fun term => do
      if let .const nm us := term then
        if nm == src && !(← saved.get).contains us then saved.modify (·.push us)
    let seen ← saved.get
    for us in seen do
      let priorFn := mkConst src us
      let dest := mkConst to us
      let (next, h) ← withLocalDeclD `reader (← inferType priorFn) fun x => do
        let abstracted := rhs.replace fun t => if t == priorFn then some x else none
        let f ← mkLambdaFVars #[x] abstracted
        return (rhs.replace (fun t => if t == priorFn then some dest else none), ← mkCongrArg f (mkConst law us))
      proof ← mkEqTrans? proof h
      rhs := next
  let old := `OriginalKernel ++ n
  let eqn := equation n
  let some h := proof | throwError "no replaced read in {n}"
  let h ← if n == `Patchelf.CLI.flagFile then mkEqTrans (← flagReplacement) h else pure h
  addDecl <| .thmDecl {name := eqn, levelParams := base.levelParams, type := ← mkEq (mkConst n ls) (mkConst old ls), value := h}

/-- Traverse the actual predecessor's reachable kernel constants, including its imported SDK and Cli. -/
private partial def audit (old new : Environment) (todo : List Name) (seen : NameSet)
    (changed : List Name := []) : Except String (NameSet × List Name) := do
  match todo with
  | [] => return (seen, changed)
  | n :: rest =>
    if seen.contains n then return ← audit old new rest seen changed
    let some a := old.find? n | throw s!"missing original {n}"
    let same := (new.find? n).any fun c =>
      a.levelParams == c.levelParams && a.type == c.type && a.value? true == c.value? true
    let deps := a.getUsedConstantsAsSet.toList
    audit old new (deps ++ rest) (seen.insert n) (if same then changed else n :: changed)

private def pinned (n : Name) := `OriginalKernel ++ n

private def transport (domains : NameSet) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const nm us => if domains.contains nm then some (mkConst (pinned nm) us) else none
    | _ => none

private def restore (original : Environment) (done expected : NameSet) (n : Name) : MetaM Unit := do
  let some base := original.find? n | throwError "missing original {n}"
  for dep in base.getUsedConstantsAsSet do
    if expected.contains dep && !done.contains dep then throwError "unrestored dependency {n} → {dep}"
  let spec := {name := pinned n, levelParams := base.levelParams, type := transport done base.type, value := transport done (base.value! true), hints := .abbrev, safety := .safe : DefinitionVal}
  addDecl <| .defnDecl spec

private def terminal (original : Environment) (n localName : Name) : MetaM Unit := do
  let some base := original.find? n | throwError "unknown terminal {n}"
  let ls := base.levelParams.map Level.param
  addDecl <| .thmDecl {name := `TerminalBody ++ n, levelParams := base.levelParams, type := ← mkEq (mkConst localName ls) (mkConst (pinned n) ls), value := ← mkEqRefl (mkConst localName ls)}

run_cmd do
  let some dir ← IO.getEnv "OCCURRENCE_ANCESTOR" | throwError "supply checked ad5f module root"
  let sp ← searchPathRef.get
  let archivedEnv ← try
    searchPathRef.set (System.FilePath.mk dir :: sp)
    importModules #[{module := `Patchelf.Main}] {}
  finally searchPathRef.set sp
  let mut bindings := [
    (`Patchelf.CLI.PathOccurrences.roleGoal,`Patchelf.CLI.OccurrenceComparison.originalRoleGoal,`oldRoleF),
    (`Patchelf.CLI.replaceMultiplePathsBytes,`Patchelf.CLI.OccurrenceComparison.originalWrite,`oldWriteF),
    (`Patchelf.Elf.ShrinkPath.selectRole,`Patchelf.CLI.OccurrenceComparison.originalSelectRole,`oldShrinkF)]
  let current ← getEnv
  let (reachable, changed) ← ofExcept (audit archivedEnv current [`main] {})
  logInfo m!"{reachable.size} original constants reachable from main; {(reachable.toList.filter (·.toString.contains "Patchelf.")).length} have project names. Changed or absent types/bodies: {changed}"
  let restoreOrder := [`Patchelf.Elf.ShrinkPath.selectRole,
    `Patchelf.CLI.PathOccurrences.roleGoal._sparseCasesOn_3,
    `Patchelf.CLI.PathOccurrences.roleGoal.match_1,
    (changed.find? (·.toString.endsWith "replaceMultiplePathsBytes.match_14")).get!,
    `Patchelf.Elf.ShrinkPath.roleRequests,
    `Patchelf.CLI.PathOccurrences.roleGoal.match_8,
    `Patchelf.CLI.PathOccurrences.roleGoal.match_3,
    `Patchelf.CLI.PathOccurrences.roleGoal.match_6,
    `Patchelf.CLI.PathOccurrences.roleGoal.match_10,
    `Patchelf.CLI.PathOccurrences.Evidence.place.match_8,
    `Patchelf.CLI.PathOccurrences.check.match_1,
    `Patchelf.CLI.PathOccurrences.Evidence.place.match_6,
    `Patchelf.CLI.replaceMultiplePathsBytes,
    `Patchelf.CLI.PathOccurrences.roleGoal,
    `Patchelf.CLI.flagPathResult,
    `Patchelf.CLI.PathOccurrences.goal,
    `Patchelf.CLI.PathOccurrences.checkCounted,
    `Patchelf.CLI.flagReplacePathBytes,
    `Patchelf.CLI.PathOccurrences.check,
    `Patchelf.CLI.publishFlagFile,
    `Patchelf.CLI.storedMode?,
    `Patchelf.CLI.PathOccurrences.repairVersion,
    `Patchelf.CLI.classOsAbiPath,
    `Patchelf.CLI.publishPathFile,
    `Patchelf.CLI.PathOccurrences.checkOrRepair,
    `Patchelf.CLI.publishPathOrNeeded,
    `Patchelf.CLI.PathOccurrences.choose,
    `Patchelf.CLI.PathOccurrences.Evidence.choose,
    `Patchelf.CLI.PathOccurrences.Evidence.place,
    `Patchelf.CLI.flagRunActions,
    `Patchelf.CLI.ordinaryPathBody,
    `Patchelf.CLI.preferredPathOutput,
    `Patchelf.CLI.ordinaryPathOutput,
    `Patchelf.CLI.flagFile,
    `Patchelf.CLI.runFlags,
    `main]
  let expected := restoreOrder.foldl NameSet.insert {}
  let helpers := (changed.filter (fun n => n.toString.contains "match_" || n.toString.contains "_sparseCasesOn_")).foldl NameSet.insert {}
  for n in changed do
    unless expected.contains n do throwError "unaccounted changed original declaration {n}"
  for n in reachable do
    if !expected.contains n then
      let some c := archivedEnv.find? n | throwError "missing {n}"
      for child in c.getUsedConstantsAsSet do
        if expected.contains child then throwError "unaccounted affected caller {n} → {child}"
  let mut done : NameSet := {}
  for n in restoreOrder do
    liftTermElabM <| restore archivedEnv done expected n
    done := done.insert n
  for (n, localName, _) in bindings do
    liftTermElabM <| terminal archivedEnv n localName
  let order := [`Patchelf.CLI.PathOccurrences.goal,
    `Patchelf.CLI.PathOccurrences.checkCounted,
    `Patchelf.CLI.flagPathResult,
    `Patchelf.Elf.ShrinkPath.roleRequests,
    `Patchelf.CLI.PathOccurrences.check,
    `Patchelf.CLI.publishFlagFile,
    `Patchelf.CLI.flagReplacePathBytes,
    `Patchelf.CLI.storedMode?,
    `Patchelf.CLI.PathOccurrences.repairVersion,
    `Patchelf.CLI.publishPathFile,
    `Patchelf.CLI.classOsAbiPath,
    `Patchelf.CLI.PathOccurrences.checkOrRepair,
    `Patchelf.CLI.publishPathOrNeeded,
    `Patchelf.CLI.PathOccurrences.choose,
    `Patchelf.CLI.PathOccurrences.Evidence.choose,
    `Patchelf.CLI.PathOccurrences.Evidence.place,
    `Patchelf.CLI.flagRunActions,
    `Patchelf.CLI.ordinaryPathBody,
    `Patchelf.CLI.ordinaryPathOutput,
    `Patchelf.CLI.preferredPathOutput,
    `Patchelf.CLI.flagFile, `Patchelf.CLI.runFlags, `main]
  for n in order do
    liftTermElabM <| derive archivedEnv helpers n bindings
    bindings := (n,pinned n,equation n) :: bindings

end WholeProof

#check PreEquation.Patchelf.CLI.flagFile
#print axioms PreEquation.Patchelf.CLI.flagFile

#check PreEquation.main
#print axioms PreEquation.main
