import SharedEffects
import OriginalOrderedEffects
import WithImageEquality
namespace SourcePlanImage
theorem effects_eq (src text : ByteArray) (dest : String) :
    effects src text dest = Original.effects src text dest := by
  unfold effects Original.effects
  apply withImage_eq
end SourcePlanImage
#print axioms SourcePlanImage.effects_eq
