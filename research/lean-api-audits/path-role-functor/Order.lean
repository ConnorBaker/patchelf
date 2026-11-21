import Compare
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.NeededReplacement
private def ab : Array (Nat × Option ByteArray) := #[(1, some ByteArray.empty), (29, none)]
private def ba : Array (Nat × Option ByteArray) := #[(29, none), (1, some ByteArray.empty)]
example : observePathRole ab = observePathRole ba ∧
    renameProviderRefs [] ab ≠ renameProviderRefs [] ba := by constructor <;> decide +kernel
