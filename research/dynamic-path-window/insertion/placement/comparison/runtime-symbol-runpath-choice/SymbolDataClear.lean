import SymbolDataFrame
namespace ElfDenotation.LocalRoles.SymbolObservation
open Growth Growth.FormatSpec ScalarDescriptionProbe RuntimeTrailingRemoval

/-- A bounded source policy: protect every selected raw row and only each
    successfully decoded name through its first NUL. This is sufficient,
    not a claim that all overlapping writes are invalid ELF. -/
def dataClear (pool offset count : Nat) (cells : List Cell) (writes : List (Nat × Nat)) : Bool :=
  writes.all fun w => decide (Apart offset (count*24) w.1 w.2) &&
    cells.all (fun cell => decide (Apart (pool+cell.nameIndex.toNat) (cell.text.val.length+1) w.1 w.2))

/-- Connect source-computed clearance and the real writer's footprint frame
    to the SAME interpreted ordered cell reader. -/
theorem readCells_of_clear (source target : Buffer) (order : ByteOrder)
    (pool size offset count : Nat) (cells : List Cell) (writes : List (Nat × Nat))
    (read : readCells source order pool size offset count = .ok cells)
    (grows : source.size ≤ target.size) (poolFits : pool+size ≤ source.size)
    (clear : dataClear pool offset count cells writes = true)
    (frame : ∀ i, (∀ w ∈ writes, i < w.1 ∨ w.1+w.2 ≤ i) → target.byte i = source.byte i) :
    readCells target order pool size offset count = .ok cells := by
  apply readCells_of_bytes source target order pool size offset count cells read grows poolFits
  · intro i hi j
    apply frame
    intro w member
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp clear w member)).1
    have apart := of_decide_eq_true h
    have jb := j.isLt
    change offset+count*24 ≤ w.1 ∨ w.1+w.2 ≤ offset at apart
    rcases apart with l|r <;> omega
  · intro cell member j
    apply frame
    intro w written
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp clear w written)).2
    have apart := of_decide_eq_true (List.all_eq_true.mp h cell member)
    have jb := j.isLt
    change pool+cell.nameIndex.toNat+(cell.text.val.length+1) ≤ w.1 ∨
      w.1+w.2 ≤ pool+cell.nameIndex.toNat at apart
    rcases apart with l|r <;> omega
end ElfDenotation.LocalRoles.SymbolObservation
