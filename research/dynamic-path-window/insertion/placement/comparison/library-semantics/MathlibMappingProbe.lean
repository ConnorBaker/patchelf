import SharedLoadGeometry
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Set.LinearOrder
namespace ElfDenotation.MathlibMappingProbe
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedLoadGeometry

/-- Empty intervals deliberately excluded: the executable still tests their address. -/
theorem candidate_interval (positive : 0 < width) (row : Program) :
    candidate address width row = true ↔ row.kind.val = 1 ∧
      Set.Ico address (address+width) ⊆ Set.Ico row.address.val (row.address.val+row.fileSize.val) := by
  rw [Set.Ico_subset_Ico_iff (by omega)]
  simp only [candidate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]

private theorem unique_length (xs : List Nat) :
    (∃ offset, uniqueOffset xs = .ok offset) ↔ xs.length = 1 := by
  cases xs with
  | nil => simp [uniqueOffset]
  | cons x xs => cases xs <;> simp [uniqueOffset]

/-- Fin indices count occurrences, so equal rows and equal offsets are not deduplicated. -/
theorem mapped_unique_occurrence (ps : List Program) (address width : Nat) :
    (∃ offset, mapped (segments ps) address width = .ok offset) ↔
      ∃! i : Fin ps.length, candidate address width (ps.get i) = true := by
  rw [mapped_offsets,unique_length]
  simp only [mappingOffsets,List.length_map]
  rw [← List.countP_eq_length_filter]
  have count := List.countP_ofFn ps.get (candidate address width)
  rw [List.ofFn_get] at count
  rw [count,Finset.card_eq_one_iff_existsUnique]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem mapped_unique_interval (ps : List Program) (positive : 0 < width) :
    (∃ offset, mapped (segments ps) address width = .ok offset) ↔
      ∃! i : Fin ps.length, (ps.get i).kind.val = 1 ∧
        Set.Ico address (address+width) ⊆
          Set.Ico (ps.get i).address.val ((ps.get i).address.val+(ps.get i).fileSize.val) := by
  rw [mapped_unique_occurrence]
  simp_rw [candidate_interval positive]

end ElfDenotation.MathlibMappingProbe
