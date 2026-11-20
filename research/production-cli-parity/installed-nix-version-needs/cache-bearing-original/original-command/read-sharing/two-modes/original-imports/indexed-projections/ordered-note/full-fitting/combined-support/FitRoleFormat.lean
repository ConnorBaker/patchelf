import FittingRoots
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
namespace CacheFitImage

theorem roleFormat (roles : pathNameSource bs = .ok (some s)) (seen : view bs = .ok v) : v.format = le64 := by
  have id := (section_header_selection seen).1
  rw [← DormantFrame.identify_prefix bs] at id
  unfold pathNameSource at roles
  rw [id] at roles
  simp only [pure_bind] at roles
  split at roles
  · change Except.ok none = Except.ok (some s) at roles; cases roles
  · rename_i eligibility
    cases fmt : v.format with | mk w b =>
      cases w <;> cases b <;> first | rfl | simp [fmt] at eligibility
end CacheFitImage
