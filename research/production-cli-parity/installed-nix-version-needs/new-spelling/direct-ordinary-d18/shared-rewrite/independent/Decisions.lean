import ValidatorComparison
open Patchelf.Elf Patchelf.Research.FittingSlot
namespace IndependentValidator
theorem forwardingTable :
    instDecidableEqStringTable_enroll = instDecidableEqStringTable_typedFrame := rfl
theorem copiedTable :
    PriorFittingChecks.instDecidableEqStringTable_validatorComparison = instDecidableEqStringTable_enroll := by
  funext a b
  exact Subsingleton.elim _ _
theorem tagChoice :
    instDecidableEqDynTag_enroll = Patchelf.Elf.instDecidableEqDynTag := by
  funext a b
  exact Subsingleton.elim _ _
end IndependentValidator
