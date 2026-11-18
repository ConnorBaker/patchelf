import FixedRootRemoval
import IsolatedLoad

namespace ElfDenotation.RelocatedTail
open Growth ScheduleAudit ScheduleMaterialization

theorem shifted_byte (source : Buffer) (base size : Nat) (fit)
    (inside : j < size-16) :
    (FixedRootRemoval.emit source base size fit).byte (base+j) = source.byte (base+16+j) := by
  have bounded : base+j < source.size := by omega
  have selected : base ≤ base+j ∧ base+j < base+(size-16) := by omega
  unfold FixedRootRemoval.emit
  rw [eagerBuffer_eq]
  simp [Buffer.byte, bounded, applyAssignments, Assignment.apply, Field.putBytes, selected]

/-- The actual backing emitter transports the shifted DYNAMIC tail into the moved LOAD.
Only source geometry is required; no successful target read or computation is assumed. -/
theorem placed_tail_byte (source : Buffer) (base size : Nat) (fit)
    (p : IsolatedLoad.Placement source (FixedRootRemoval.emit source base size fit) budget)
    (starts : p.oldStart ≤ base) (covered : base+(size-16) ≤ p.oldStart+p.width)
    (inside : j < size-16) :
    (IsolatedLoad.emit order p).byte (p.sink+(base-p.oldStart)+j) =
      source.byte (base+16+j) := by
  have position : base-p.oldStart+j < p.width := by omega
  have coordinate : p.oldStart+(base-p.oldStart+j) = base+j := by omega
  have moved := IsolatedLoad.placed_byte (order := order) p position
  rw [show p.sink+(base-p.oldStart+j) = p.sink+(base-p.oldStart)+j by omega] at moved
  rw [moved]
  have bounded : base+j < (FixedRootRemoval.emit source base size fit).size := by
    rw [FixedRootRemoval.emit_size]; omega
  have asByte : (FixedRootRemoval.emit source base size fit).bytes
      ⟨p.oldStart+(base-p.oldStart+j), by have := p.sourceFits; omega⟩ =
      (FixedRootRemoval.emit source base size fit).byte (base+j) := by
    simp [Buffer.byte, bounded, coordinate]
  rw [asByte]
  exact shifted_byte source base size fit inside

/-- The SAME span reader sees the source's second row at the new DYNAMIC root. -/
theorem first_row (source : Buffer) (base size : Nat) (fit)
    (p : IsolatedLoad.Placement source (FixedRootRemoval.emit source base size fit) budget)
    (starts : p.oldStart ≤ base) (covered : base+(size-16) ≤ p.oldStart+p.width)
    (rowPresent : 16 ≤ size-16) (sourceRowFits : base+32 ≤ source.size) :
    ((GrowRead.readSpan (⟨p.sink+(base-p.oldStart)⟩ : Span 16)).run
      (IsolatedLoad.emit order p)).value =
    ((GrowRead.readSpan (⟨base+16⟩ : Span 16)).run source).value := by
  have targetFits : (⟨p.sink+(base-p.oldStart)⟩ : Span 16).Fits
      (IsolatedLoad.emit order p) := by
    change p.sink+(base-p.oldStart)+16 ≤ p.sink+p.width
    omega
  have sourceFits : (⟨base+16⟩ : Span 16).Fits source := by
    change base+16+16 ≤ source.size
    omega
  simp only [GrowRead.readSpan, targetFits, sourceFits, ↓reduceIte]
  congr 1
  funext i
  exact placed_tail_byte source base size fit p starts covered (by have := i.isLt; omega)

end ElfDenotation.RelocatedTail
