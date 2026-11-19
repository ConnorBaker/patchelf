import IsolatedLoad

namespace ElfDenotation.IsolatedLoad
open Growth ScheduleAudit ScheduleMaterialization ScalarDescriptionProbe

theorem selected_offset_bytes (p : Placement original edited budget)
    (selected : OffsetUpdate original.size) (member : selected ∈ p.updates)
    (apart : p.updates.Pairwise (fun a b =>
      a.atByte+8 ≤ b.atByte ∨ b.atByte+8 ≤ a.atByte)) :
    ∀ i : Fin 8, (emit order p).byte (selected.atByte+i.val) =
      ((scalar64 order).symm selected.value) i := by
  have scheduleApart : (p.updates.map (OffsetUpdate.assignment order)).Pairwise
      (fun a b => a.field.Disjoint b.field) := by
    simpa only [List.pairwise_map, OffsetUpdate.assignment, Field.Disjoint] using apart
  have stored := getBytes_assignment_mem (p.updates.map (OffsetUpdate.assignment order))
    (selected.assignment order) (List.mem_map.mpr ⟨selected,member,rfl⟩)
    original.bytes scheduleApart
  intro i
  have bound : selected.atByte+i.val < original.size := by
    have := selected.fits; have := i.isLt; omega
  change (SeparatedBacking.isolate
    (eagerBuffer (p.updates.map (OffsetUpdate.assignment order)) original.bytes)
    edited p.oldStart p.width p.sink).byte (selected.atByte+i.val) = _
  rw [SeparatedBacking.original_prefix (by simpa [eagerBuffer_eq] using p.placed)
    (by simpa [eagerBuffer_eq] using bound), eagerBuffer_eq]
  simpa only [Buffer.byte, bound, ↓reduceDIte, OffsetUpdate.assignment,
    Field.getBytes, Field.index] using congrFun stored i

theorem selected_offset_read (p : Placement original edited budget)
    (selected : OffsetUpdate original.size) (member : selected ∈ p.updates)
    (apart : p.updates.Pairwise (fun a b =>
      a.atByte+8 ≤ b.atByte ∨ b.atByte+8 ≤ a.atByte)) :
    (((GrowRead.readSpan (⟨selected.atByte⟩ : Span 8)).run (emit order p)).value.map
      (scalar64 order)) = .ok selected.value := by
  have emitted := selected_offset_bytes (order := order) p selected member apart
  have fits : (⟨selected.atByte⟩ : Span 8).Fits (emit order p) := by
    change selected.atByte+8 ≤ p.sink+p.width
    have := selected.fits; have := p.placed; omega
  have bytes : (fun i : Fin 8 => (emit order p).byte (selected.atByte+i.val)) =
      (scalar64 order).symm selected.value := funext emitted
  simp only [GrowRead.readSpan, fits, ↓reduceIte]
  rw [bytes]
  change Except.ok ((scalar64 order) ((scalar64 order).symm selected.value)) = _
  rw [Equiv.apply_symm_apply]

end ElfDenotation.IsolatedLoad
