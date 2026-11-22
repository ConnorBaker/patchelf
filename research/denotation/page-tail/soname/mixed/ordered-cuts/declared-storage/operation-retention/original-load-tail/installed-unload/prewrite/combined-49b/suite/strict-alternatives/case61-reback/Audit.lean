import Witness
import Patchelf.CLI.Flags
import Lean
open Lean Elab Command
run_elab do
  let env ← getEnv
  let owners := [`Patchelf.Elf.RebackPath, `Witness].filterMap env.getModuleIdx?
  unless owners.length == 2 do throwError "missing owned module"
  let mut n := 0
  for (name,_) in env.constants.toList do
    if (env.getModuleIdxFor? name).any owners.contains ||
        name.toString.contains "rebackOnFailure" || name == `Patchelf.CLI.addWholeNeeded then
      let axioms ← Lean.collectAxioms name
      unless axioms.all (fun ax => #[``propext,``Classical.choice,``Quot.sound].contains ax) do
        throwError "extra axiom in {name}: {axioms}"
      n := n+1
  logInfo m!"audited {n} declarations"
