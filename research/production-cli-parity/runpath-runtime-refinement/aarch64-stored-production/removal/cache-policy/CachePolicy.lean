import Patchelf.Elf.ResolutionCache
open Patchelf.Elf
namespace CachePolicy

theorem remove_cache_absent (src : ByteArray) (e : ElfFile)
    (h : ResolutionCache.cacheOwner src e = .ok none) :
    ResolutionCache.removeWithProgramMap src e = .ok (src,pure) := by
  simp only [ResolutionCache.removeWithProgramMap,h,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem prepare_cache_absent (src : ByteArray) (e : ElfFile)
    (h : ResolutionCache.cacheOwner src e = .ok none) :
    ResolutionCache.prepareEdit src e = .ok (src,pure,none) := by
  have self : (src == src) = true := by
    cases src with | mk arr => exact beq_self_eq_true arr
  simp only [ResolutionCache.prepareEdit,remove_cache_absent src e h,self,ite_true,Pure.pure,Except.pure]

#print axioms remove_cache_absent
#print axioms prepare_cache_absent
end CachePolicy
