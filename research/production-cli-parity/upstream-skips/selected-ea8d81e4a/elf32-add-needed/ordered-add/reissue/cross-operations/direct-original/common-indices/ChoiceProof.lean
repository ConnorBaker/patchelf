import Patchelf.CLI.Flags
namespace Patchelf.CLI.NeededIndex
theorem feasible : (choose first others current hold).isSome ↔
    ∃ n, n ∈ first ∧ (∀ s ∈ others, n ∈ s) ∧ (hold = true → n = current) := by
  simp only [choose,List.find?_isSome, List.mem_cons,allowed,Bool.and_eq_true,List.contains_iff_mem,
    List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  cases hold <;> simp <;> grind

theorem selected (h : choose first others current hold = some n) : allowed first others current hold n := 
  List.find?_some h

theorem retain (h : allowed first others current hold current) :
    choose first others current hold = some current := by simp [choose,h]

/-- Distinct positions admit one assignment exactly when each local intersection is inhabited. -/
theorem jointFeasible (sites : List Nat) (first : Nat → List Nat) (other : Nat → List (List Nat))
    (current : Nat → Nat) (hold : Nat → Bool) :
    (∀ p ∈ sites, (choose (first p) (other p) (current p) (hold p)).isSome) ↔
    ∃ n : Nat → Nat, ∀ p ∈ sites, allowed (first p) (other p) (current p) (hold p) (n p) := by
  constructor
  · intro all
    refine ⟨fun p => (choose (first p) (other p) (current p) (hold p)).getD (current p), ?_⟩
    intro p hp
    have ok := all p hp
    cases h : choose (first p) (other p) (current p) (hold p) with
    | none => simp [h] at ok
    | some n => simpa only [h, Option.getD_some] using (selected h)
  · rintro ⟨n, h⟩ p hp
    apply feasible.mpr
    refine ⟨n p, ?_⟩
    have valid := h p hp
    simp only [allowed,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at valid
    exact ⟨valid.1.1, valid.1.2, fun eq => by simpa [eq] using valid.2⟩

-- Two distinct permitted integers cannot both be the numerical result.
example : choose [3,2] [[3,2]] 2 false = some 2 := rfl
-- If the current integer only works for one consumer, choose a common alternative.
example : choose [3,2] [[3]] 2 false = some 3 := rfl
example : choose [3,2] [[3]] 2 true = none := rfl
end Patchelf.CLI.NeededIndex
#print axioms Patchelf.CLI.NeededIndex.jointFeasible
