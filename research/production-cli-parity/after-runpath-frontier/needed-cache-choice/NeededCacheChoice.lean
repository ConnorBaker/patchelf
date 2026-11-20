import NeededWitness
import CachedWitness

namespace Patchelf.Research.NeededPublic

/-- Both real production stages certify the same observable dependency update
    and publication action. The ordinary case needs only source admission. -/
def certifiedReplacement (src old new : ByteArray) : Except String {out // Effect src out old new} :=
  match certified src old new with
  | .ok out => .ok out
  | .error _ => certifiedStages src old new

theorem certifiedReplacement_accepts (src old new : ByteArray) :
    (certifiedReplacement src old new).isOk =
      ((certified src old new).isOk || (certifiedStages src old new).isOk) := by
  unfold certifiedReplacement
  cases certified src old new <;> rfl

end Patchelf.Research.NeededPublic

