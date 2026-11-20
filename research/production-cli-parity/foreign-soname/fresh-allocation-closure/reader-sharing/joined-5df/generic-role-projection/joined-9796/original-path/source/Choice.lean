import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView
theorem uniqueIndex_matches (run : uniqueIndex xs p role = .ok i) :
    ∃ x, xs[i]? = some x ∧ p x = true := by
  unfold uniqueIndex at run
  dsimp only at run
  have mem : i ∈ xs.zipIdx.filterMap (fun (x,k) => if p x then some k else none) := by
    generalize eq : xs.zipIdx.filterMap (fun (x,k) => if p x then some k else none) = found at run ⊢
    obtain ⟨list⟩ := found
    cases list with
    | nil => cases run
    | cons j rest =>
      cases rest with
      | nil => cases run; simp
      | cons _ _ => cases run
  obtain ⟨⟨x,k⟩,member,selected⟩ := Array.mem_filterMap.mp mem
  by_cases keep : p x
  · simp [keep] at selected
    exact ⟨x,selected ▸ Array.mk_mem_zipIdx_iff_getElem?.mp member,keep⟩
  · simp [keep] at selected
end Patchelf.Elf.ClassView
