import VersionEnrollment
import CrossVersionSections
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds VersionSupport
namespace CacheVersions

/-- The two role descriptions come from the original file and projected source
    fields; the returned certificate covers both production readers. -/
def certifyWords (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
    (s t : PathNameSource) : Except String (Readings src (emit src ws) s t) := do
  let ⟨values,old,fresh⟩ ← CacheRoles.sectionResult src ws s.view t.view valid
  let ⟨d,ok⟩ ← marked values
  let cell ← licensedCell src ws
  readings src (emit src ws) s t ⟨d,old.trans ok,fresh.trans ok⟩ (enrollRole src ws s t cell)

#print axioms certifyWords
end CacheVersions
