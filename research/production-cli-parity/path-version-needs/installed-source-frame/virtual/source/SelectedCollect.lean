import SelectedWorld
namespace Patchelf.Elf.ClassView.RuntimePathStop
def collect {α : Type} {P : α → Prop} (check : (a : α) → Except String (PLift (P a))) :
    (xs : List α) → Except String (PLift (∀ x ∈ xs, P x))
  | [] => .ok ⟨by simp⟩
  | x :: xs => do
    let ⟨here⟩ ← check x
    let ⟨rest⟩ ← collect check xs
    return ⟨by simpa only [List.forall_mem_cons] using And.intro here rest⟩
end Patchelf.Elf.ClassView.RuntimePathStop
