import GapInsertion
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe SharedDocument NameOnly.RuntimeCore

private theorem accepted_index {pred : Nat → Bool}
    (h : i < ((List.range n).takeWhile pred).length) : pred i := by
  rw [List.takeWhile_eq_take_findIdx_not, List.length_take,
    Nat.min_eq_left List.findIdx_le_length] at h
  simpa using List.not_of_lt_findIdx h

/-- A positive source program distinct from the two exempt occurrences stops interior reuse. -/
theorem prefixSlack_le_program_start {source : Buffer} {image : Image} {rw relro dyn : Program}
    (member : (dyn, di) ∈ image.programs.zipIdx) (notRW : di ≠ wi) (notRelro : di ≠ li)
    (starts : rw.address.val ≤ dyn.address.val) (positive : 0 < dyn.memorySize.val) :
    prefixSlack source image rw relro wi li size ≤ dyn.address.val - rw.address.val := by
  by_contra! longer
  unfold prefixSlack at longer
  have yes := accepted_index longer
  simp only [Bool.and_eq_true] at yes
  have test := List.all_eq_true.mp yes.2 (dyn, di) member
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at test
  have separated := (test.resolve_left (by tauto)).2
  exact (apart_iff.mp separated) ⟨dyn.address.val, by omega, by omega, by omega, by omega⟩

/-- Any protection cap beyond that positive source program is already redundant. -/
theorem protected_cap_redundant {source : Buffer} {image : Image} {rw relro dyn : Program}
    (member : (dyn, di) ∈ image.programs.zipIdx) (notRW : di ≠ wi) (notRelro : di ≠ li)
    (starts : rw.address.val ≤ dyn.address.val) (positive : 0 < dyn.memorySize.val)
    (covered : dyn.address.val + dyn.memorySize.val ≤ stop) :
    min (prefixSlack source image rw relro wi li size) (stop - rw.address.val) =
      prefixSlack source image rw relro wi li size := by
  apply Nat.min_eq_left
  have bound := prefixSlack_le_program_start (source := source) (relro := relro)
    (size := size) member notRW notRelro starts positive
  omega
end ElfDenotation.GapInsertion
