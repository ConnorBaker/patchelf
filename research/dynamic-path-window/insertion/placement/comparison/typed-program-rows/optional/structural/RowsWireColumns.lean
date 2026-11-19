import RowsWireBridge
namespace ElfDenotation.GapProgramAction.Bridge
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDefinitionProbe
open GapInsertion SharedDocument

def wordColumn (p : Program) : Fin 6 → Word .elf64
  | 0 => p.offset
  | 1 => p.address
  | 2 => p.physicalAddress
  | 3 => p.fileSize
  | 4 => p.memorySize
  | 5 => p.alignment

theorem interpret_column (order : ByteOrder) (raw : Fin 56 → UInt8) (c : Fin 6) :
    wordColumn (programInterpret ⟨.elf64,order⟩ raw) c =
      scalar order 8 (fun k => raw ⟨8*(c.val+1)+k.val,by have := c.isLt; have := k.isLt; omega⟩) := by
  obtain ⟨c,hc⟩ := c
  have cs : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl <;> apply congrArg (scalar order 8) <;> funext k <;> apply congrArg raw <;>
    apply Fin.ext
  · change 4+(4+(k.val)) = 8+k.val
    omega
  · change 4+(4+(8+(k.val))) = 16+k.val
    omega
  · change 4+(4+(8+(8+(k.val)))) = 24+k.val
    omega
  · change 4+(4+(8+(8+(8+(k.val))))) = 32+k.val
    omega
  · change 4+(4+(8+(8+(8+(8+(k.val)))))) = 40+k.val
    omega
  · change 4+(4+(8+(8+(8+(8+(8+(k.val))))))) = 48+k.val
    omega

theorem wire_column (order : ByteOrder) (p : Program) (c : Fin 6) (k : Fin 8) :
    (programInterpret ⟨.elf64,order⟩).symm p ⟨8*(c.val+1)+k.val,by change _ < 56; have := c.isLt; have := k.isLt; omega⟩ =
      (scalar order 8).symm (wordColumn p c) k := by
  have h := interpret_column order ((programInterpret ⟨.elf64,order⟩).symm p) c
  rw [Equiv.apply_symm_apply] at h
  rw [h,Equiv.symm_apply_apply]
  rfl

end ElfDenotation.GapProgramAction.Bridge
