import FinalVersions
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace CacheVersions

theorem Readings.check (r : Readings src out s t) : PathVersionNeeds.check src s out t = .ok () := by
  unfold PathVersionNeeds.check
  split
  · rfl
  · obtain ⟨_,left,right⟩ := r.agreed
    simp [compareReadings,r.before,r.after,left,right,need,
      bind,Except.bind,pure,Except.pure]

#print axioms Readings.check
end CacheVersions
