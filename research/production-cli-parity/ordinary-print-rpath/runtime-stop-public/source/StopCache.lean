import RuntimeStopPayload
import Patchelf.Elf.ResolutionCache
namespace Patchelf.Elf.ClassView.RuntimePathStop
open ResolutionCache

theorem cache_prepared {e : ElfFile} (reading : read src = .ok r)
    (named : e.findIdxByName sectionName.toUTF8 = none)
    (empty : r.head.v.runtimeCacheNotes src = .ok []) :
    cacheOwner src e = .ok none ∧ prepareEdit src e = .ok (src,pure,none) := by
  have owner : cacheOwner src e = .ok none := by
    simp only [cacheOwner,read_view reading,empty,named,Bind.bind,Except.bind,Option.map_none]; rfl
  have unchanged : removeWithProgramMap src e = .ok (src,pure) := by
    unfold removeWithProgramMap
    rw [owner]
    rfl
  have selfBytes : (src == src) = true := (BEq.rfl : (src.data == src.data) = true)
  exact ⟨owner,by simp [prepareEdit,unchanged,selfBytes]; rfl⟩
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.cache_prepared
