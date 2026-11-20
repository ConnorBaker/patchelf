import SourcePairWitness
import CrossCompatible
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
namespace CacheFitImage.TwoMode
def deriveRoles (q : FullOutput force src text pe dest #[file])
    (valid : Licensed src (q.a.f.words++q.b.x.val) [])
    (table : ResolutionCache.Projection.table src (q.a.f.words++q.b.x.val) = .ok q.b.v) :=
  crossSourceFixed q.b >>= fun c => fromIndependentPair q c valid q.b.v table
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.deriveRoles
