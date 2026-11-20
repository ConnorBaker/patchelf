import RelocEquality
import OldPlannedOutput
import PlannedOutput
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
namespace CacheFitImage
set_option smartUnfolding false in
theorem samePlannedOutput (src text dest files) :
    plannedOutput src text dest files = plannedOutputOriginal src text dest files := by
  have h : @Relocations.observed = @Relocations.observedOriginal := by
    funext; apply Relocations.observed_eq_original
  have f : @fittingRelocations = @fittingRelocationsOriginal := by
    unfold fittingRelocations fittingRelocationsOriginal; rw [h]; rfl
  have s : @stageFrom = @stageFromOriginal := by
    unfold stageFrom stageFromOriginal; rw [f]; rfl
  have a : @actionSource = @actionSourceOriginal := by
    unfold actionSource actionSourceOriginal; rw [s]; rfl
  unfold plannedOutput plannedOutputOriginal; rw [a]
  rfl
end CacheFitImage
