import Patchelf.Elf.ResolutionCache
namespace Patchelf.Elf.ResolutionCache
/-- Actual mapped-note and section readers supply the source facts for the no-cache case. -/
theorem cacheOwner_none_of_reads (parsed : ClassView.view src = .ok v)
    (mapped : v.runtimeCacheNotes src = .ok [])
    (names : e.findIdxByName sectionName.toUTF8 = none) :
    cacheOwner src e = .ok none := by
  simp only [cacheOwner,parsed,mapped,names,Option.map_none,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem remove_identity_of_reads (parsed : ClassView.view src = .ok v)
    (mapped : v.runtimeCacheNotes src = .ok [])
    (names : e.findIdxByName sectionName.toUTF8 = none) :
    removeWithProgramMap src e = .ok (src,pure) := by
  simp only [removeWithProgramMap,cacheOwner_none_of_reads parsed mapped names,Bind.bind,Except.bind,Pure.pure,Except.pure]
end Patchelf.Elf.ResolutionCache
