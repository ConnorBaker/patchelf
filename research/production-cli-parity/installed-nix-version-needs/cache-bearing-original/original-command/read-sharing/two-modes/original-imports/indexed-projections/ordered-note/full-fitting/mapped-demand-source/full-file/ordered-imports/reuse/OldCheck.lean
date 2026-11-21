import JointVersion
import VersionEnrollment
import CrossVersionSections
import VersionEffects
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds CacheVersions CacheRoles VersionSupport
namespace Expanded
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def source (src : ByteArray) (ws : Words) (s t : PathNameSource) (valid : Licensed src ws []) :
    Except String (PLift (check src s (emit src ws) t=.ok ())) := do
  let ⟨result,left,right⟩ ← sectionResult src ws s.view t.view valid
  let ⟨linked,ok⟩ ← marked result
  let license ← licensedCell src ws
  let seen ← readings src (emit src ws) s t ⟨linked,left.trans ok,right.trans ok⟩ (enrollRole src ws s t license)
  return ⟨by
    obtain ⟨value,old,new⟩ := seen.agreed
    unfold check
    split
    · rfl
    · simp [compareReadings,seen.before,seen.after,old,new,need,bind,Except.bind,pure,Except.pure]⟩
theorem same (src : ByteArray) (ws : Words) (s t : PathNameSource) (valid : Licensed src ws []) :
    source src ws s t valid=JointVersion.source src ws s t valid := by
  unfold source JointVersion.source certifyWords
  cases rows : sectionResult src ws s.view t.view valid with
  | error err => rfl
  | ok answer =>
    obtain ⟨value,l,r⟩ := answer
    cases value with
    | error err => rfl
    | ok ds =>
      cases cells : licensedCell src ws with
      | error err => rfl
      | ok cell =>
        dsimp only [bind,Except.bind,marked,pure,Except.pure]
end Expanded
#print axioms Expanded.same
