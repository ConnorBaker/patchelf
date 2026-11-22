import Lean
import Patchelf.CLI.Flags

open Lean
run_elab do
  let env ← getEnv
  for mod in [`Patchelf.Elf.PrivateNeededSpelling, `Patchelf.Elf.StoredNeeded, `Patchelf.CLI.Flags] do
    let mut total := 0
    for (name, decl) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[idx.toNat]! != mod then continue
      let dependencies ← collectAxioms name
      if decl.isUnsafe || dependencies.any (fun a => ![`propext, `Classical.choice, `Quot.sound].contains a) then
        throwError "unexpected declaration {name} {dependencies}"
      total := total + 1
    if total == 0 then throwError "no owned declarations in {mod}"
    logInfo m!"{mod}: {total} module declarations"
