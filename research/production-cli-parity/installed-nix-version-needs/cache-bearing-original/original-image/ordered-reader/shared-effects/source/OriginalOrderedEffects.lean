import OriginalWithImage
import CacheObjectFinish
import RelocationOwner
import ForcedRun
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache ResolutionCache.Phases OriginalComparison.ForceCLI
namespace SourcePlanImage.Original

def effects (src text : ByteArray) (dest : String) : Except String
    ((ws : Words) × {t // ∃ s n values,
      pathNameSource src = .ok (some s) ∧ pathNameSource (emit src ws)=.ok (some t) ∧
      MappedPathSet.initialObjectsAt src s=.ok values ∧
      MappedPathSet.initialObjectsAt (emit src ws) t=.ok (CacheObject.shift n values) ∧
      relocationViews src View.i386ProgramRoles DirectRelocations.sample =
        relocationViews (emit src ws) View.i386ProgramRoles DirectRelocations.sample}) :=
  withImage src text (singleOptions dest false) fun a f ok v viewOut t fresh => do
  let ws := f.words ++ a.x.val
  let ⟨some s,orig⟩ ← marked (pathNameSource src) | throw "missing original path"
  let p ← CacheObject.sourcePlan src ws ok a.n s t
  let ⟨values,seen⟩ ← marked (MappedPathSet.initialObjectsAt src s)
  let ⟨rel⟩ ← Relocations.observed src ws a.old v a.source viewOut ok
  have objects := p.result t rfl rfl rfl
  return ⟨ws,t,s,a.n,values,orig,fresh,seen,by simpa [seen,Except.map] using objects,rel⟩
end SourcePlanImage.Original

