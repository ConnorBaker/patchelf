import Lean
import Infix
import Windows
open Lean
run_elab do
  let env ← getEnv
  let mut count := 0
  for (name,decl) in env.constants.toList do
    let some id := env.getModuleIdxFor? name | continue
    unless [`FileByte,`Infix,`Windows].contains env.header.moduleNames[id.toNat]! do continue
    let axs ← collectAxioms name
    if decl.isUnsafe || axs.any (fun ax => ![`propext,`Classical.choice,`Quot.sound].contains ax) then
      throwError "unexpected declaration {name} {axs}"
    count := count+1
  logInfo m!"{count} standard-axiom declarations"
