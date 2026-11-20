import Patchelf.CLI

namespace Patchelf.CLI
open Patchelf.Elf

/-- Inspecting the rejected input for a more accurate diagnostic neither
widens nor narrows the established pool-ownership condition. -/
theorem pathPool_admission (bs : ByteArray) (e : ElfFile) :
    (requirePathPool bs e).isOk =
      ((e.dynamicIdx.bind (e.sections[·]?)).any (fun dyn => e.dynstrIdx == some dyn.link.toNat) &&
       e.phdrs.all (fun p => p.type != .PT_DYNAMIC || programReadRole bs e p == .dynamic)) := by
  unfold requirePathPool
  dsimp only
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    simp only [Bool.not_eq_true] at h
    rw [h]
    split
    · rfl
    · split <;> rfl
end Patchelf.CLI
