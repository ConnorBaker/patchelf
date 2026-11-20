import Lean
import Public136
import PublicObjects
import SwapCase
import WritePublic136
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for moduleName in [`Patchelf.Elf.ClassViewFrame,`Patchelf.Elf.ClassDynamicReadback,`MappedTableFrame,`MappedTableCapture,`NeededRoleRows,`NoteMemoryView,`ProjectedSpellingPool,`LinkedStringFrame,`MappedElection,`StringRolesFrame,`NeededRoleSource,`NeededRoleChange,`ProjectedHeader,`ProjectedGroup,`RoleSource,`RelocationRoles,`MappedRelocationExtent,`OriginalOperands,`FactorAction,`JointElection,`OriginalOwner,`ForeignProfile,`GnuBloom,`PltDemand,`RoleSymbolProjection,`ObjectRole,`ObjectElection,`ProjectObjects,`ProjectFile,`WindowMeaning,`OccurrenceProof,`OriginalLinked,`RoleLaw,`NoteSelectors,`NoteFrameCapture,`NoteByUse,`OccurrenceSource,`PriorityMeaning,`PrioritySelection,`ElectedReadback,`DirectRepair,`RepairFootprint,`EarlierStored,`PossibleNominal,`Ranges,`PriorityPublic,`ForeignOutput,`ForeignArgs,`ForeignCache,`ForeignFile,`NeededDash,`ForeignIngress,`ForeignMain,`Swap,`Public136,`WritePublic136,`ObjectSpelling,`ObjectProjection,`SourceChoice,`PublicObjects,`SwapCase] do
    let some idx := env.getModuleIdx? moduleName | throwError "module missing {moduleName}"
    let mut count := 0
    for (name, _) in env.constants.toList do
      if env.getModuleIdxFor? name == some idx then
        let axioms ← collectAxioms name
        unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
          throwError "{name} uses {axioms}"
        count := count + 1
    unless count > 0 do throwError "empty module"
    logInfo m!"owned {moduleName} {count} std3"
