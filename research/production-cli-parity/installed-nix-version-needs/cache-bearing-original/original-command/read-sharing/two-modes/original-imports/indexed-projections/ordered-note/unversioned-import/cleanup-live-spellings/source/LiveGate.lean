import LivePlan
import FixedCleanup
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace CleanupProof.Live

def admits (src : ByteArray) (before : PathNameSource) (ws : Words)
    (valid : Licensed src ws []) (v : View) (seen : view (emit src ws) = .ok v) :
    Except String (PLift (∃ h, CachedCleanup.fixed src before (emit src ws) = some h)) := do
  let ⟨h⟩ ← qualify src before ws valid v seen
  return ⟨⟨_, CachedCleanup.accepts h⟩⟩

end CleanupProof.Live
#print axioms CleanupProof.Live.admits
