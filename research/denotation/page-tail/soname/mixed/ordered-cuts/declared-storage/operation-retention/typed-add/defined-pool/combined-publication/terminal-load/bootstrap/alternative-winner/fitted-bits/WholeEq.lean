import ReadSlot
open Patchelf Elf ClassView MappedPathSet
theorem emptyRead (b : ByteArray) (a : Span) (i : Nat) (old raw : ByteArray) :
    withRead [] b a i old raw = versionSlotFrom b a i old raw := by
  rfl
