import Lean
import StorageBacking
open Lean
run_elab do
  let env ← getEnv
  let mut n := 0
  for (name, decl) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[index.toNat]!
    if [`StorageLaw,`DefaultStorage,`StorageBacking].contains origin ||
        ([`Patchelf.CLI.dynamicStorageEnd,`Patchelf.CLI.encodePathStorage].any (·.isPrefixOf name)) then
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a)
        then throwError "unexpected declaration {name} {axioms}"
      n := n+1
  logInfo m!"{n} declarations, standard axioms"
