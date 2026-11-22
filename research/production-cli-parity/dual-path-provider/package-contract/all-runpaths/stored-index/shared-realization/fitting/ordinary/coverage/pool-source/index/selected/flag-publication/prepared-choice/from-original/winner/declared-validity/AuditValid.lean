import Lean
import PublicWinner
import Implication
open Lean Elab Command
run_elab do
  let env ← getEnv
  let owned := #[`Patchelf.CLI.Flags,`ValidPairLaw,`DataRoles,`ReadWinner,`QualifiedData,`QualifiedMover,`Normal,`PublicWinner,`Implication]
  for owner in owned do
    let some idx := env.getModuleIdx? owner | throwError "missing {owner}"
    let mut count := 0
    for (name,_) in env.constants.toList do
      if env.getModuleIdxFor? name == some idx then
        let bad := (← collectAxioms name).filter fun ax => ![ ``propext, ``Classical.choice, ``Quot.sound ].contains ax
        unless bad.isEmpty do throwError "nonstandard {name} {bad}"
        count := count+1
    logInfo m!"{owner} {count}"
