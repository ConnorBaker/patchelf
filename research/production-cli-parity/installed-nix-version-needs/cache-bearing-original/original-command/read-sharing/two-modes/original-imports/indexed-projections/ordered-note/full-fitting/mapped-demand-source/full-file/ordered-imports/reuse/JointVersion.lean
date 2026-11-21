import VersionCheck
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds CacheVersions
namespace JointVersion
def source (src : ByteArray) (ws : Words) (s t : PathNameSource) (valid : Licensed src ws []) :
    Except String (PLift (check src s (emit src ws) t=.ok ())) := do
  return ⟨(← certifyWords src ws valid s t).check⟩
end JointVersion
#print axioms JointVersion.source
