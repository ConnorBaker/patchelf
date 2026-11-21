import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView
theorem setPathRefs_comp (rows : Array (Nat × ByteArray)) (first last : Nat)
    (eligible : pathTag first = true) (a b : Option ByteArray) :
    setPathRefs last b (setPathRefs first a rows) = setPathRefs last (b.orElse fun _ => a) rows := by
  unfold setPathRefs
  rw [Array.map_map]
  congr 1
  funext r
  rcases r with ⟨tag,name⟩
  cases h : pathTag tag <;> cases b <;> simp [h,eligible,Option.orElse]
#print axioms setPathRefs_comp
end Patchelf.Elf.ClassView
