import Lean
import Source
import WholeEq
open Lean
run_elab do
  let env ← getEnv
  let mut count := 0
  for (name,decl) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless [`Entry,`Fitted,`Source,`Bits,`WholeEq,`ReadSlot].contains env.header.moduleNames[index.toNat]! do continue
    let axs ← collectAxioms name
    if decl.isUnsafe || axs.any (fun ax => ![`propext,`Classical.choice,`Quot.sound].contains ax) then
      throwError "unexpected declaration {name} {axs}"
    count := count+1
  logInfo m!"{count} research declarations with standard axioms"
