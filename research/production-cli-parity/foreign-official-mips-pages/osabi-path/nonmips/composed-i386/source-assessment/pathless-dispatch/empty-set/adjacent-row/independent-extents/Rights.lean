import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView StoredNeeded
namespace IndependentSizes

/-- The actual header preparation succeeds and all its selected words and reads
    are realized from an original-file plan and byte agreement. -/
theorem pathRoom_useful {v : View} (plan : v.pathRoomPlan src = .ok (words,reads))
    (license : Licensed src words reads) :
    v.pathRoom src = .ok (emit src words) ∧
    (∀ w ∈ words, w.1.bytes (emit src words) = w.2) ∧
    (∀ r ∈ reads, r.bytes (emit src words) = r.bytes src) := by
  refine ⟨?_,fun w h => emit_word license h,fun r h => emit_read license h⟩
  simpa [View.pathRoom,plan,bind,Except.bind] using DynamicRows.write_useful license

/-- The conditional assignment used by rowRoom is the least allowed extent. -/
theorem least (old required bound : Nat) :
    (if old < required then required else old) ≤ bound ↔ old ≤ bound ∧ required ≤ bound := by
  split <;> omega
end IndependentSizes
#print axioms IndependentSizes.pathRoom_useful
