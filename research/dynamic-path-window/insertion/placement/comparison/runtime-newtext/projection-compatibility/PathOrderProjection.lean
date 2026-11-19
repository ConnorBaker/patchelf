import CheckedGapInsertion
import PathOrderMeaning

namespace ElfDenotation.PathOrderProjection
open DirectSpecification RequestedEffects LocalRoles RoleCore

/-- At the actual public caller, the full ordered Effect entails the position-free answer. -/
theorem checked_projection (effect : CheckedGapInsertion.Effect before after (some (mode,text)) watch)
    (split : CheckedGapInsertion.entries before.image = left ++ right)
    (absent : ∀ e ∈ left ++ right, isPath e = false) :
    observe (CheckedGapInsertion.entries after.image) =
      observe (left ++ pathEntry mode text :: right) := by
  rw [effect.ordered, split, restore_position mode text left right absent]

end ElfDenotation.PathOrderProjection
