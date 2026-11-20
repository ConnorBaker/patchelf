import WorldAcquisition
import OriginalWorld
open Patchelf.Elf ClassView StoredNeeded NameWalk
namespace CacheRoles
theorem acquireRuntime_eq (r : RuntimeRead src ws v layers origin) (roles : List PathNameRole) :
    acquireRuntimeStep r roles = Original.acquireRuntimeStep r roles := by
  simp only [acquireRuntimeStep, acquireRole, Original.acquireRuntimeStep, bind_assoc, pure_bind]
  rfl

theorem acquireWorld_eq (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
    (v : View) (w : World) (worlds : Worlds) :
    acquireWorldStep src ws valid v w worlds = Original.acquireWorldStep src ws valid v w worlds := by
  unfold acquireWorldStep Original.acquireWorldStep
  simp only [acquireRuntime_eq]
  rfl
end CacheRoles
#print axioms CacheRoles.acquireWorld_eq
