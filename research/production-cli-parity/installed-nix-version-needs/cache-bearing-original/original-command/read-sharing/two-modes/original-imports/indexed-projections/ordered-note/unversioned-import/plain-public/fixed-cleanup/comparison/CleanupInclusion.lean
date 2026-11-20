import FixedCleanup
import CleanupPlanned
open Patchelf.Elf ClassView StoredNeeded
namespace CachedCleanup
theorem source_accepts {src : ByteArray} {before : PathNameSource} {ws : List (Span × ByteArray)}
    {valid : Licensed src ws []} {v : View} {viewOut : view (emit src ws) = .ok v}
    (original : (CleanupProof.cleanupAt src before ws valid v viewOut).isOk = true) :
    (fixed src before (emit src ws)).isSome = true := by
  cases result : CleanupProof.cleanupAt src before ws valid v viewOut with
  | error reason => simp [result, Except.isOk, Except.toBool] at original
  | ok cert => rw [accepts cert.down]; rfl
end CachedCleanup
#print axioms CachedCleanup.source_accepts
