import Lean
import MainNeeded
import NeededAction
import RemovalAction
import FreshCommand
import StoredSonameCommand
import StoredSonameIdentity
import Public

open Lean in
run_cmd do
  let env ← getEnv
  let mods := [`ProgramBacking, `CacheFrame, `NormalFlags, `CommandSource, `RunCommand, `PublicNeeded, `NeededDispatch, `MainNeeded, `NeededAction, `RemovalAction, `AllocCache, `AllocatedVerdef, `AllocatedVersionRoles, `AllocationBacking, `AllocationReduction, `AllocationRelocations, `AllocationRetention, `CacheTables, `CacheWindow, `ForeignArgs, `ForeignIngress, `ForeignOutput, `FreshAllocation, `FreshCommand, `FreshCommon, `FreshDual, `FreshObservation, `FreshUseful, `FreshVersionPlan, `FreshVersionUseful, `LinkedVerdef, `MappedElection, `NeededDash, `NoteMemoryView, `Ordered, `OriginalFields, `Owners, `Patchelf.Elf.ClassDynamicReadback, `Patchelf.Elf.ClassViewFrame, `PathEffect, `PoolRead, `ProgramPlan, `Public, `RefCertificate, `Refs, `Relocations, `RetainedPoolRead, `RetainedSegments, `Room, `RowLaws, `RuntimeVerdef, `Singleton, `SonameAllocOp, `SonameAllocationFinish, `SonameAllocationGeometry, `SonameAllocationMachine, `SonameAllocationReads, `SonameAllocationView, `SonameDash, `SonameGeometryShape, `SonameGeometryWitness, `SonameProjection, `SonamePublication, `SonameRelocations, `SonameRows, `SourceStage, `StoredSonameCommand, `StoredSonameEffect, `StoredSonameIdentity, `StoredSonamePlan, `StoredSonameSource, `VerifyGates, `VersionInputs]
  let ids ← mods.mapM fun m => do
    let some i := env.getModuleIdx? m | throwError "missing {m}"
    return i
  let mut total := 0
  for (decl, _) in env.constants.toList do
    if (env.getModuleIdxFor? decl).any ids.contains then
      let ax ← collectAxioms decl
      unless ax.all ([``propext, ``Quot.sound, ``Classical.choice].contains ·) do
        throwError "unexpected axioms {decl}: {ax}"
      total := total + 1
  logInfo m!"{total} declarations across {mods.length} modules"
