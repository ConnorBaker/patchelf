import FileResult
import Lean
open Lean Elab Command
run_elab do
  let e ← getEnv
  let mut count := 0
  for (name,_) in e.constants.toList do
    let some i := e.getModuleIdxFor? name | continue
    let m := e.header.moduleNames[i]!
    if [`StoredSource,`Prepare,`FileResult].contains m ||
        [`Patchelf.Elf.ClassView.MappedPathSet.role,`Patchelf.Elf.ClassView.MappedPathSet.prepare,
         `Patchelf.CLI.storedRoleAppend].any (·.isPrefixOf name) then
      let ax ← Lean.collectAxioms name
      unless ax.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do throwError m!"{name} {ax}"
      count := count+1
  logInfo m!"standard axioms: {count}"
