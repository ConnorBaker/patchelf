import Apps
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Research.Apps
/-- Every file-backed layer in any admitted world covers both halves or neither:
the watched pair is wholly inside their common 64-KiB-aligned page cell. -/
theorem fixed_cover (p : Slot → Nat) (page : Nat)
    (supported : page∈[4096,8192,16384,32768,65536]) :
    let f := (loadPages page p).fileVA
    (f.overlaps ⟨196657,16⟩ = true ∨ f.overlaps ⟨196673,16⟩ = true) →
      f.pos≤196657 ∧ 196689≤f.pos+f.len := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at supported
  rcases supported with rfl|rfl|rfl|rfl|rfl <;>
    simp only [loadPages,Span.overlaps,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] <;>
    omega
end Patchelf.Research.Apps
