import Lean
import Original
open Lean Elab Command
run_elab do
  let env ← getEnv
  let modules := [`ProgramBacking,`AllocationBacking,`NoteMemoryView,`MappedElection,`SonameProjection,
    `SonameRelocations,`StoredProjection,`Stored,`EntryCore,`Recorded,`Correspondence,`Registration,
    `RegisteredSource,`Original]
  let product := [`Patchelf.CLI.FileConsumer,`Patchelf.CLI.Options.cleanupReads,`Patchelf.CLI.FileConsumer.check,
    `Patchelf.CLI.flagFile,`Patchelf.CLI.moveOrdinaryPoolUsing,`Patchelf.CLI.moveOrdinaryPool,
    `Patchelf.CLI.separateOrdinaryPool,`Patchelf.CLI.storedMode?,`Patchelf.CLI.ordinaryPathStage,
    `Patchelf.CLI.PathOccurrences.Evidence.place,`Patchelf.CLI.PathOccurrences.Evidence.choose,
    `Patchelf.CLI.PathOccurrences.choose,`Patchelf.Elf.ClassView.MappedPathSet.finishChecked,
    `Patchelf.Elf.ClassView.MappedPathSet.chooseChanged,`Patchelf.Elf.ClassView.MappedPathSet.chooseSet]
  let indices ← modules.mapM fun n => env.getModuleIdx? n |>.getDM (throwError "missing {n}")
  let mut count := 0
  for (name,_) in env.constants.toList do
    if (env.getModuleIdxFor? name).any indices.contains || product.any (·.isPrefixOf name) then
      let axioms ← collectAxioms name
      let extra := axioms.filter fun n => ![``propext,``Classical.choice,``Quot.sound].contains n
      unless extra.isEmpty do throwError "unexpected axioms on {name}: {extra}"
      count := count+1
  logInfo m!"{count} declarations, standard axioms"
