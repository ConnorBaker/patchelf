import Lean
open Lean
def audit (mods : List Name) : CoreM (List String) := do
  let env ← getEnv
  mods.mapM fun mod => do
    let mut counts := (0,0)
    for (name, decl) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[idx.toNat]! != mod then continue
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then
        throwError "unexpected declaration {name} {axioms}"
      counts := (counts.1 + 1, counts.2 + if decl matches .thmInfo _ then 1 else 0)
    return s!"{mod} {counts.1} declarations, {counts.2} theorems"
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module:=`CachePublication}] {} (level:=.private)
  for msg in ← (audit [`BarePublication,`BareStep,`CacheActions,`CacheBody,`CacheDrop,`CacheEntry,`CacheFileSource,`CacheFrame,`CacheHoles,`CacheNotes,`CacheProjection,`CachePublication,`CacheRun,`CacheSource,`CacheStep,`CacheWords,`CaseRestore,`Coverage,`DecodedFrame,`DynamicValidity,`ErasePhases,`ErasedObjects,`ExactFramed,`ExtractAt,`Hole,`LayoutPhases,`LayoutTransfer,`ModeImage,`NativeHeaderFrame,`NeededWord,`NoteGroups,`NoteMemoryView,`NoteRename,`ObjectReadFrame,`ObjectReads,`ObjectRoster,`OrderedOffers,`OriginalGeometry,`OwnedErase,`Patchelf.Elf.ClassViewFrame,`Patchelf.Elf.DynamicReadCongr,`PhysicalOwners,`PlanOps,`ProjectedCache,`ProjectedNotes,`ProjectedSpellingPool,`Published,`Selected,`SourceFinish,`SurvivingNotes,`WordImage,`WordLanes,`WordSource]).toIO' {fileName:="<audit>",fileMap:=FileMap.ofString ""} {env} do IO.println msg
