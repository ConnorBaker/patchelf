import OriginalWithImage
import SourcePlanImage
import ImageEquality
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache ResolutionCache.Phases
namespace SourcePlanImage
theorem withImage_eq (src text : ByteArray) (opts : Options)
    (use : {e : ElfFile} → (a : Ready src e) → (f : OriginalComparison.Source opts src text e) →
      let ws := f.words ++ a.x.val
      Licensed src ws [] → (v : View) → view (emit src ws) = .ok v →
      (t : PathNameSource) → pathNameSource (emit src ws) = .ok (some t) → Except String α) :
    withImage src text opts use = Original.withImage src text opts use := by
  unfold withImage Original.withImage
  simp only [CacheRoles.acquireImage_eq]
  rfl
end SourcePlanImage
#print axioms SourcePlanImage.withImage_eq
