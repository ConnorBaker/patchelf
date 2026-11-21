import Lean
import ValidityRun
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let owners := [`CanonicalModel,`CanonicalSections,`CanonicalSource,`DecodedFrame,`ModeImage,`ModeValidator,
    `NativeHeaderFrame,`NoteMemoryView,`OriginalFacts,`PoolSliceRead,`PoolSource,`ProjectedSpellingPool,
    `RetagGeometry,`RetagValid,`RetagValidation,`RewriteFrame,`RewriteRange,`ShapeUpdate,`TagCellRead,`TagMapRead,
    `OrdinaryFitFields,`OrdinaryValidity,`ValidityRun]
  let mut total := 0
  for owner in owners do
    let some i := env.getModuleIdx? owner | throwError "unimported {owner}"
    let mut count := 0
    for (name, _) in env.constants.toList do
      if env.getModuleIdxFor? name == some i then
        let axioms ← collectAxioms name
        unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do throwError "{name} uses {axioms}"
        count := count+1
    unless count > 0 do throwError "empty module {owner}"
    total := total+count
  logInfo m!"Audited {total} declarations from {owners.length} compiled modules"
