import Patchelf.Elf.NeededReplacement
namespace Patchelf.Elf.NeededReplacement
open StoredNeeded

/-- Every successful physical assignment has already preserved the full cache query. -/
theorem cache_of_stored (source : (noRuntimeCache src.size).run src = .ok ((),ss))
    (changed : foreignStored src pairs = .ok dst) :
    (noRuntimeCache dst.size).run dst = .ok ((),ss) := by
  unfold foreignStored at changed
  rw [source] at changed
  dsimp only [Bind.bind,Except.bind] at changed
  cases framed : setFramed src pairs ss with
  | error e => simp [framed] at changed
  | ok chosen =>
    have eq : chosen.val = dst := by simpa [framed,pure,Except.pure] using changed
    rw [← eq,chosen.property.2.2]
    exact (noRuntimeCache src.size).replay source chosen.property.2.1
end Patchelf.Elf.NeededReplacement
