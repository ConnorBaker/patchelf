import Lean
import SourceFile
open Lean
run_elab do
  let env ← getEnv
  for mod in [`Published,`SourceOffers,`ExactFramed,`SparseOffers,`BarePublication,`BareStep,`BareActions,`ReplacementRun,`CaseRestore,`Hole,`BodyResult,`Selected,`FileEntry,`SourceFile,`NoteMemoryView,`ObjectRoster,`ObjectReadFrame,`NativeHeaderFrame,`ExtractAt,`ProjectedSpellingPool,`DecodedFrame,`ModeImage,`DynamicValidity,`Coverage,`NeededWord,`WordImage,`WordSource] do
    let mut counts := (0,0)
    for (name, decl) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[idx.toNat]! != mod then continue
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
        throwError "unexpected declaration {name} {axioms}"
      counts := (counts.1 + 1, counts.2 + if decl matches .thmInfo _ then 1 else 0)
    logInfo m!"{mod} {counts.1} declarations, {counts.2} theorems"
