import Priority
import Ordinary
import Lean
open Lean Elab Command
run_elab do
  let env ← getEnv
  let owners := [`Priority,`OriginalPlacement,`Least,`Pipeline,`Ordinary].filterMap env.getModuleIdx?
  let changed := [`Patchelf.Elf.ClassView.PathVersionNeeds.importCoordinate,
    `Patchelf.Elf.ClassView.PathVersionNeeds.versionAddress,`Patchelf.Elf.ClassView.PathVersionNeeds.roleImports,
    `Patchelf.Elf.ClassView.MappedPathSet.versionPoolAddress,`Patchelf.Elf.ClassView.MappedPathSet.moveRawPool,
    `Patchelf.CLI.moveOrdinaryPool,`Patchelf.CLI.flagFile]
  for (name, _) in env.constants.toList do
    if (env.getModuleIdxFor? name).any owners.contains || changed.contains name then
      let axioms ← Lean.collectAxioms name
      let bad := axioms.filter fun n => n != ``propext && n != ``Classical.choice && n != ``Quot.sound
      unless bad.isEmpty do throwError "{name} uses {bad}"
      logInfo m!"{name} {axioms}"
