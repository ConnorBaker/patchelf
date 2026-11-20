import Certify
import MappedNameCells
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop
open Patchelf.Research.Soname
namespace CacheRoles

/-- Compare a source-elected virtual window with the original cells at its
    planned backing, including equal values from different physical owners. -/
def sharedRead (src : ByteArray) (ws : Words) (old new : View)
    (oldLayers newLayers : List LoadPages) (a n : Nat) :
    Except String {b : ByteArray //
      old.runtimeBytes (some oldLayers) src a n = .ok b ∧
      new.runtimeBytes (some newLayers) (emit src ws) a n = .ok b} := do
  let ⟨b,oldRead⟩ ← marked (old.runtimeBytes (some oldLayers) src a n)
  match chosen : new.runtimeOrigin (some newLayers) src a n with
  | .ok span =>
    let ⟨cells,atSpan⟩ ← originalSpan src ws span
    let ⟨same⟩ ← demand (cells = b) "changed initial bytes at elected virtual address"
    let mapped := mappedBytes ((sameOrigin new src ws newLayers a n).trans chosen)
    return ⟨b,oldRead,mapped.trans (congrArg Except.ok (atSpan.trans same))⟩
  | .error _ =>
    let ⟨frame⟩ ← VersionSupport.virtualFrame src ws new newLayers a n
    let ⟨cells,before⟩ ← marked (new.runtimeBytes (some newLayers) src a n)
    let ⟨same⟩ ← demand (cells = b) "changed split virtual read"
    return ⟨b,oldRead,(VersionSupport.virtual_eq frame).trans (before.trans (congrArg Except.ok same))⟩

end CacheRoles
#print axioms CacheRoles.sharedRead
