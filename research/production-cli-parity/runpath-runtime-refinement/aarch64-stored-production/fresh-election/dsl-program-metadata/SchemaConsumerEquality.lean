import Patchelf.Elf.ClassView
open Patchelf.Elf Patchelf.Elf.ClassView
namespace MetadataAudit
def oldProgram (f : Format) : Schema :=
  let w := f.word
  if f.wide then
    [(.kind,4),(.flags,4),(.offset,w),(.address,w),(.physicalAddress,w),
     (.fileSize,w),(.memorySize,w),(.alignment,w)]
  else
    [(.kind,4),(.offset,w),(.address,w),(.physicalAddress,w),
     (.fileSize,w),(.memorySize,w),(.flags,4),(.alignment,w)]

theorem same_program (f : Format) : f.program = oldProgram f := by
  rcases f with ⟨wide,msb⟩; cases wide <;> rfl
theorem same_field (f : Format) (bs : ByteArray) (base : Nat) (slot : Slot) :
    f.field bs f.program base slot = f.field bs (oldProgram f) base slot := by
  rw [same_program]
theorem same_program_size (f : Format) : f.program.size = (oldProgram f).size := by
  rw [same_program]
theorem same_flag_origin (f : Format) (base : Nat) :
    f.program.locate .flags base = (oldProgram f).locate .flags base := by
  rw [same_program]
#print axioms same_program
#print axioms same_field
#print axioms same_program_size
#print axioms same_flag_origin
end MetadataAudit
