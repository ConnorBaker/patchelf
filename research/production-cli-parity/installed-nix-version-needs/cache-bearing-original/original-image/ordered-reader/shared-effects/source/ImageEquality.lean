import SourceAcquisition
import OriginalImage
import Equivalence
open Patchelf.Elf ClassView StoredNeeded NameWalk
namespace CacheRoles

theorem acquireImage_eq (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (v : View)
    (viewOut : view (emit src ws) = .ok v) :
    acquireImage src ws valid v viewOut = Original.acquireImage src ws valid v viewOut := by
  unfold acquireImage Original.acquireImage
  have same : acquireWorldStep src ws valid v = Original.acquireWorldStep src ws valid v := by
    funext w worlds
    exact acquireWorld_eq src ws valid v w worlds
  rw [same]
  rfl

end CacheRoles
#print axioms CacheRoles.acquireImage_eq
