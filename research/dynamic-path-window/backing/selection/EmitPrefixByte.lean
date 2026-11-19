import IsolatedLoad

namespace ElfDenotation.IsolatedLoad
open Growth ScheduleAudit ScheduleMaterialization SharedDocument ScalarDescriptionProbe

theorem prefix_byte (p : Placement src edited budget) (i : Nat) (inside : i < src.size) :
    (emit order p).byte i =
      applyAssignments (p.updates.map (OffsetUpdate.assignment order)) src.bytes ⟨i,inside⟩ := by
  change (SeparatedBacking.isolate
    (eagerBuffer (p.updates.map (OffsetUpdate.assignment order)) src.bytes)
    edited p.oldStart p.width p.sink).byte i = _
  rw [SeparatedBacking.original_prefix (by simpa [eagerBuffer_eq] using p.placed)
    (by simpa [eagerBuffer_eq] using inside)]
  rw [eagerBuffer_eq]
  simp [Buffer.byte,inside]
end ElfDenotation.IsolatedLoad
