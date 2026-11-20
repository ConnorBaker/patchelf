import OldBefore
import CacheModePair
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
example (a : Ready src e) (p : PathNameSource)
    (fresh : pathNameSource (emit src a.x.val) = .ok (some p)) :
    BeforeComparison.oldSourceBefore a p fresh = CacheFitImage.TwoMode.sourceBefore a p fresh := rfl
