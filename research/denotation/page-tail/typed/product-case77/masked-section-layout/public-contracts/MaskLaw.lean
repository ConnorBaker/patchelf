import Init.Data.Array.MapIdx
import Patchelf.CLI.Flags
open Patchelf Elf
theorem growthMask_asFunction (e edited : ElfFile) :
    (edited.sections.mapIdx fun i _ => some i == e.dynstrIdx) =
    Array.ofFn (fun i : Fin edited.sections.size => some i.val == e.dynstrIdx) := by
  ext i hi hj <;> simp
