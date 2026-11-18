import SeparatedBacking
import BufferBoundary
import SharedWire

namespace ElfDenotation.IsolatedLoad
open Growth ScheduleAudit ScheduleMaterialization SharedDocument ScalarDescriptionProbe

/-- A file-header offset update, checked against the original file length. -/
structure OffsetUpdate (n : Nat) where
  atByte : Nat
  fits : atByte + 8 ≤ n
  value : UInt64

def OffsetUpdate.assignment (order : ByteOrder) (p : OffsetUpdate n) : Assignment n :=
  ⟨8,⟨p.atByte,p.fits⟩,(scalar64 order).symm p.value⟩

/-- Source/request geometry. Budget is the caller's inclusive limit on file length. -/
structure Placement (original edited : Buffer) (budget : Nat) where
  oldStart : Nat
  width : Nat
  sink : Nat
  sourceFits : oldStart + width ≤ edited.size
  placed : original.size ≤ sink
  affordable : sink + width ≤ budget
  updates : List (OffsetUpdate original.size)

private def headerEdits (original : Buffer) (order : ByteOrder)
    (updates : List (OffsetUpdate original.size)) : Buffer :=
  eagerBuffer (updates.map (OffsetUpdate.assignment order)) original.bytes

private theorem header_size : (headerEdits original order updates).size = original.size := by
  simp [headerEdits,eagerBuffer_eq]

def emit (order : ByteOrder) (p : Placement original edited budget) : Buffer :=
  SeparatedBacking.isolate (headerEdits original order p.updates) edited p.oldStart p.width p.sink

theorem within_budget (p : Placement original edited budget) :
    (emit order p).size ≤ budget := p.affordable

theorem placed_byte (p : Placement original edited budget) (inside : j < p.width) :
    (emit order p).byte (p.sink+j) = edited.bytes ⟨p.oldStart+j,by have := p.sourceFits; omega⟩ := by
  apply SeparatedBacking.moved_slice_bytes _ p.sourceFits inside
  simpa [header_size] using p.placed

theorem retained_byte (p : Placement original edited budget) (inside : i < original.size)
    (untouched : ∀ u ∈ p.updates, i < u.atByte ∨ u.atByte+8 ≤ i) :
    (emit order p).byte i = original.byte i := by
  unfold emit
  rw [SeparatedBacking.original_prefix (by simpa [header_size] using p.placed)
    (by simpa [header_size] using inside)]
  unfold headerEdits
  rw [eagerBuffer_eq]
  simp only [Buffer.byte,inside,↓reduceDIte]
  apply applyAssignments_frame
  intro a member
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp member
  exact untouched u hu

theorem gap_byte (p : Placement original edited budget) (outside : original.size ≤ i)
    (below : i < p.sink) : (emit order p).byte i = 0 := by
  apply SeparatedBacking.zero_gap _ below
  simpa [header_size] using outside

end ElfDenotation.IsolatedLoad
