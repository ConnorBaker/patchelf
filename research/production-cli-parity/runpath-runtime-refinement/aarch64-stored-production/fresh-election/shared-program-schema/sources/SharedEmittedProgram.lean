import ActualEncodedPHT
import SharedSchemaLaw
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Elf.Writer Patchelf.Elf.Layout
namespace Patchelf.Elf.AllocationGeometry
/-- Actual emitted bytes, read by the class-indexed field observer. -/
theorem emitted_program_field (e : ElfFile) (separate : e.spliceRegionsDisjoint)
    (i : Nat) (hi : i < e.phdrs.size) (slot : Slot) :
    Format.field ⟨true,false⟩
      ((encodeBody e).extract (e.header.phoff.val+i*phdrSize)
        (e.header.phoff.val+i*phdrSize+phdrSize)) (Format.program ⟨true,false⟩) 0 slot =
      programValues (e.phdrs[i]'hi) slot % 256^((Format.program ⟨true,false⟩).locate slot 0).len := by
  have inside : i*phdrSize+phdrSize ≤ e.phdrs.size*phdrSize := by
    change i*56+56 ≤ e.phdrs.size*56; omega
  have same := ByteArray.extract_extract_window (encodeBody e) e.header.phoff.val
    (e.phdrs.size*phdrSize) (i*phdrSize) phdrSize
    (by rw [encodeBody_size_eq]; exact phdr_end_le_encodedFileSize e) inside
  rw [program_bytes e separate] at same
  rw [← same,writeArray_uniform_extract_at_index phdrSize ProgramHeader.write
    ProgramHeader.write_size e.phdrs i hi]
  rw [← programWrite_eq]
  exact SharedCodec.program_read _ _ slot

#print axioms emitted_program_field
end Patchelf.Elf.AllocationGeometry
