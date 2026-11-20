import Projected
open Patchelf.Elf.ClassView
namespace FirstStage
theorem names_bound (rows : Array α) (idx : Nat) (size name : α → Nat)
    (h : ∀ i (hi : i < rows.size), 0 < i → name rows[i] ≠ 0 →
      name rows[i] < (if idx == 0 then 0 else ((rows[idx]?).map size).getD 0)) :
    checkNameOffsets rows idx size name = .ok () := by
  unfold checkNameOffsets
  simp
  refine Eq.trans (b := (forIn' (List.range' 1 (rows.size - 1)) PUnit.unit fun _ _ _ =>
    pure (ForInStep.yield PUnit.unit) : Except String PUnit)) ?_ ?_
  · apply List.forIn'_congr rfl rfl
    intro i mem acc
    have lim := List.mem_range'_1.mp mem
    have hi : i < rows.size := by omega
    have bound := h i hi (by omega)
    simp only [beq_iff_eq] at bound
    split <;> simp_all <;> omega
  · simp
    exact congrArg (Except.ok (ε := String)) (Subsingleton.elim _ _)
end FirstStage
#print axioms FirstStage.names_bound
