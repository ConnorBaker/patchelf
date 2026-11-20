import Lean
import FreshCommand

open Lean in
run_cmd do
  let env ← getEnv
  let mods := [`AllocCache, `AllocatedVerdef, `AllocatedVersionRoles, `AllocationBacking, `AllocationReduction, `AllocationRelocations, `AllocationRetention, `CacheTables, `CacheWindow, `ForeignArgs, `ForeignIngress, `ForeignOutput, `FreshAllocation, `FreshCommand, `FreshDual, `FreshUseful, `FreshVersionPlan, `FreshVersionUseful, `FrozenFold, `LinkedVerdef, `MappedElection, `NeededDash, `NoteMemoryView, `Ordered, `OriginalFields, `Owners, `Patchelf.Elf.ClassDynamicReadback, `Patchelf.Elf.ClassViewFrame, `PoolRead, `ProgramPlan, `RefCertificate, `Refs, `Relocations, `RetainedPoolRead, `RetainedSegments, `Room, `RuntimeVerdef, `Singleton, `SonameAllocOp, `SonameAllocationFinish, `SonameAllocationGeometry, `SonameAllocationMachine, `SonameAllocationReads, `SonameAllocationView, `SonameDash, `SonameGeometryShape, `SonameGeometryWitness, `SonameProjection, `SonamePublication, `SourceStage, `VerifyGates]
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
