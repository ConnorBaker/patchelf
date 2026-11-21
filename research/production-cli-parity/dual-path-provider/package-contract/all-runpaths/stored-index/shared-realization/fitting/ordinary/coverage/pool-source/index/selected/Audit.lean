import Lean
import SelectedCases
import FlagGate
open Lean Elab Command
run_elab do
  let env ← getEnv
  let builtin := fun (s : String) => s.startsWith "Patchelf." || s.startsWith "Init" ||
    s.startsWith "Std" || s.startsWith "Lean" || s.startsWith "Lake" || s.startsWith "Batteries" || s.startsWith "Cli."
  let mods := env.header.moduleNames.filter fun n => !builtin n.toString ||
    [`Patchelf.Elf.ClassObjects,`Patchelf.Elf.MappedRequirements,`Patchelf.Elf.PathVersionNeeds,`Patchelf.Elf.MappedPathSet,`Patchelf.Elf.Ops.ReplacePath,`Patchelf.Elf.ClassPathSlot,`Patchelf.Elf.NeededReplacement,`Patchelf.Elf.PathProgramReads,`Patchelf.CLI,`Patchelf.CLI.FlagArgs,`Patchelf.Elf.ClassSymbolVersions,`Patchelf.Elf.PathVersionPlacement,`Patchelf.CLI.Maps,`Patchelf.CLI.OldSections,`Patchelf.CLI.PathSharing,`Patchelf.CLI.PathOccurrences,`Patchelf.CLI.PathRows,`Patchelf.CLI.RenameNames,`Patchelf.Elf.ClassCacheInvalidation,`Patchelf.Elf.OrderedAdd,`Patchelf.Elf.DirectRemoval,`Patchelf.Elf.NeededSpelling,`Patchelf.Elf.MixedPathSpelling,`Patchelf.CLI.Flags].contains n
  let mut counts := #[]
  for mod in mods do
    let found := env.getModuleIdx? mod
    let some idx := found | throwError "missing {mod}"
    let mut ct := 0
    for (name,_) in env.constants.toList do
      if env.getModuleIdxFor? name == some idx then
        let bad := (← Lean.collectAxioms name).filter fun a => ![``propext,``Classical.choice,``Quot.sound].contains a
        unless bad.isEmpty do throwError "nonstandard {name}: {bad}"
        ct := ct+1
    counts := counts.push (mod,ct)
  logInfo m!"standard axioms {counts}"
