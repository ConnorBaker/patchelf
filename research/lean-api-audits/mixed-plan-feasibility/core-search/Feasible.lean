import Patchelf.Elf.MixedPathSpelling
namespace Patchelf.Elf.NeededReplacement.Feasibility
open ClassView StoredNeeded MappedRequirements
theorem sufficient (acq : mixedPathChoices src text pairs s = .ok p)
    (lx : x ∈ p.left) (ry : y ∈ p.right) (lic : Licensed src (x++y) p.reads)
    (res : PathIndex.Resources p.m.format src .empty (p.projected src (x++y))
      p.m.allowed picked (x++y) p.reads p.m.goals) :
    ∃ ws, mixedPathPlan src text pairs s = .ok ws := by
  unfold mixedPathPlan; rw [acq]; simp only [Bind.bind,Except.bind]
  cases he : p.left.findSome? (fun a => p.right.findSome? (fun b => p.assignment? src (a++b))) with
  | some ws => exact ⟨ws,rfl⟩
  | none =>
    have hx := List.findSome?_eq_none_iff.mp he x lx
    have hy := List.findSome?_eq_none_iff.mp hx y ry
    simp [MixedPathChoices.assignment?,lic,planPathIndices_useful res] at hy
#print axioms sufficient
end Patchelf.Elf.NeededReplacement.Feasibility
