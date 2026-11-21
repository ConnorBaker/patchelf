import CoordinateSource
import VersionCheck
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds CacheVersions CacheRoles VersionSupport Patchelf.Research.Soname
namespace JoinedImport
def source (src : ByteArray) (ws : Words) (s t : PathNameSource) (valid : Licensed src ws []) :
    Except String (PLift (check src s (emit src ws) t=.ok ())) := do
  let ⟨common,left,right⟩ ← sectionResult src ws s.view t.view valid
  let ⟨ds,ok⟩ ← marked common
  let ⟨fmt⟩ ← demand (t.view.format.wide=s.view.format.wide ∧ t.view.format.msb=s.view.format.msb) "changed format"
  let cell ← licensedCell src ws
  let data ← readings src (emit src ws) s t ⟨ds,left.trans ok,right.trans ok⟩ fun r u => do
    let ⟨d,old,new⟩ ← keepNeed src ws s.view t.view r u
    let ⟨same⟩ ← SelectedCoordinates.role src ws s t r u (by cases i : t.view.format; cases j : s.view.format; simp_all) cell
    return ⟨d,old,new,same d⟩
  return ⟨data.check⟩
end JoinedImport
#print axioms JoinedImport.source
