import VersionPairs
import VersionEffects
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace CacheVersions
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem Readings.accepted (r : Readings src out s t) : PathVersionNeeds.check src s out t = .ok () := by
  unfold PathVersionNeeds.check
  split
  · rfl
  · obtain ⟨_,left,right⟩ := r.agreed
    simp [compareReadings,r.before,r.after,left,right,need,
      bind,Except.bind,pure,Except.pure]

#print axioms Readings.accepted
end CacheVersions
