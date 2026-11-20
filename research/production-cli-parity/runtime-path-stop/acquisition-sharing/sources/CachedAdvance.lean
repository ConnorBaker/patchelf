module
public import Patchelf.Elf.PathDynamicAdvance
import all Patchelf.Elf.PathDynamicAdvance
@[expose] public section
namespace Patchelf.Elf.ClassView

theorem advanceFamily_cached (acquired : pathNameSource src = .ok (some source)) :
    advanceFamily src anchor (some source) = advanceFamily src anchor := by
  delta advanceFamily
  rw [acquired]
  rfl

theorem advanceWithAnchor_cached (acquired : pathNameSource src = .ok (some source)) :
    advanceWithAnchor src anchor (some source) = advanceWithAnchor src anchor := by
  simp only [advanceWithAnchor,advanceFamily_cached acquired]

theorem advanceLeadingPath_cached (acquired : pathNameSource src = .ok (some source)) :
    advanceLeadingPath src (some source) = advanceLeadingPath src :=
  advanceWithAnchor_cached acquired
end Patchelf.Elf.ClassView
