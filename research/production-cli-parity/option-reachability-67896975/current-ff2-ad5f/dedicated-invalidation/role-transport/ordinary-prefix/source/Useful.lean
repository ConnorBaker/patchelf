import VerifiedPrimary
open Patchelf Elf ClassView StoredNeeded
namespace CacheRemoval
/-- Original qualification suffices for actual primary success. This statement
    neither asserts nor assumes success of dedicated cache erasure. -/
theorem source_useful (h : primary src names=.ok q) :
 ∃ out, verifiedPrimary src names=.ok out ∧ removeMipsOrPrimary src names false=.ok out.val := by
 unfold verifiedPrimary
 rw [h]
 exact ⟨_,rfl,q.selected⟩
end CacheRemoval
#print axioms CacheRemoval.source_useful
