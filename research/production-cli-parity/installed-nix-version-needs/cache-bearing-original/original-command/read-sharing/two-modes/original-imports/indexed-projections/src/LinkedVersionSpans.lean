import ErasedVersionSections
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
open VersionSupport ResolutionCache.Projection MappedPathSet CacheRoles
namespace CacheFitImage

/-- The compacted view supplies the section ordinal and numeric link.
    Its sh_info is computed from the original and the planned assignments. -/
def linkedVersionSpans (src : ByteArray) (ws : Words) (v : View) (valid : Licensed src ws []) :
    Except String {initial // PathVersionNeeds.sectionsWith versionNameSpans (emit src ws) v = .ok initial} := do
  let counts := fun i => field src ws v.format v.format.sectionTable (v.shBase i) .info
  let rs := roots v counts
  let ⟨values,_,fresh⟩ ← collectCommon (rootResult versionNameSpans src ws v.format
    (poolPlan _ _ _ _) "cache compaction changes a version provider row") rs
  let ⟨initial,seen⟩ ← marked values
  have info : countAt v (emit src ws) = counts := funext fun i => field_eq valid v.format _ _ _
  return ⟨initial,by rw [sectionsWith_roots,info]; exact fresh.trans seen⟩

end CacheFitImage
#print axioms CacheFitImage.linkedVersionSpans
