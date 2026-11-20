import CacheImportRole
import CacheVirtualRead
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds VersionSupport RuntimePathStop
open Patchelf.Research.Soname
namespace CacheRoles

def importReadBatch (src : ByteArray) (ws : Words) (v w : View) (a b : PathNameRole)
    (cell : ∀ s, Except String (PLift (physical src ws s))) : CommonBytes src ws v w a b := fun va n => do
  match h : w.runtimeOrigin (some b.layers) src va n with
  | .ok s =>
    if let .ok ⟨untouched⟩ := cell s then
      let ⟨raw,old⟩ ← marked (v.runtimeBytes (some a.layers) src va n)
      let ⟨eq⟩ ← Patchelf.Research.Soname.demand (s.bytes src = raw) "different elected import cell"
      let read := mappedBytes ((sameOrigin w src ws b.layers va n).trans h)
      return ⟨raw,old,read.trans (congrArg Except.ok ((emit_read untouched (by simp)).trans eq))⟩
    else sharedRead src ws v w a.layers b.layers va n
  | .error _ => sharedRead src ws v w a.layers b.layers va n
end CacheRoles
