import ActualEncodedPHT
import ReadWindowProbe
open Patchelf.Elf Patchelf.Elf.Layout Patchelf.Elf.Encoder Patchelf.Elf.Writer Patchelf.Elf.ClassView
namespace Patchelf.Elf.AllocationGeometry
 theorem header_byte (e : ElfFile) (separate : e.spliceRegionsDisjoint)
    (r : Nat) (hr : r < ehdrSize) :
    Reader.readU8 (encodeBody e) r = Reader.readU8 e.header.write r := by
  have pe := phdr_end_le_encodedFileSize e
  have se := shdr_end_le_encodedFileSize e
  have he := encodedFileSize_ge_ehdr e
  rw [encodeBody_eq]
  rw [readU8_foldl_section_splice_preserved e.sections 0 ehdrSize _ (fun i hi => ?_)
    r (by omega) (by omega) (by simp only [splice_size,zeroBytes_size]; omega)]
  · have sh : r+1 ≤ e.header.shoff.val ∨ e.header.shoff.val+e.sections.size*shdrSize ≤ r := by
      rcases separate.hdr_shdr_disjoint with h | h <;> omega
    have ph : r+1 ≤ e.header.phoff.val ∨ e.header.phoff.val+e.phdrs.size*phdrSize ≤ r := by
      rcases separate.hdr_phdr_disjoint with h | h <;> omega
    rw [Reader.readU8_splice_disjoint _ _ _
      (by simpa only [splice_size,zeroBytes_size,writeArray_SectionHeader_size,Array.size_map] using se)
      _ (by simp only [splice_size,zeroBytes_size]; omega) (by simpa using sh)]
    rw [Reader.readU8_splice_disjoint _ _ _
      (by simpa only [splice_size,zeroBytes_size,writeArray_ProgramHeader_size] using pe)
      _ (by simp only [splice_size,zeroBytes_size]; omega) (by simpa using ph)]
    rw [Reader.readU8_splice_at_off_inside _ _ _
      (by simpa only [zeroBytes_size,ElfHeader.write_size] using he) r (by omega)
      (by simpa only [ElfHeader.write_size] using hr)]
    simp
  · by_cases hn : (e.sections[i]'hi).type = ShType.SHT_NOBITS
    · exact Or.inl hn
    · by_cases hz : (e.sections[i]'hi).type = ShType.SHT_NULL
      · exact Or.inr (Or.inl hz)
      · refine Or.inr (Or.inr ⟨?_,?_⟩)
        · exact (separate.hdr_sec_disjoint i hi).resolve_left hn |>.resolve_left hz
        · simpa only [splice_size,zeroBytes_size] using section_end_le_encodedFileSize e i hi hn hz
 theorem header_read (e : ElfFile) (separate : e.spliceRegionsDisjoint)
    (f : Format) (at_ width : Nat) (bound : at_+width ≤ ehdrSize) :
    f.read (encodeBody e) at_ width = f.read e.header.write at_ width := by
  apply read_congr
  intro i hi
  have small : at_+i < ehdrSize := by omega
  have inside : at_+i < (encodeBody e).size := by
    rw [encodeBody_size_eq]; have := encodedFileSize_ge_ehdr e; omega
  have word : at_+i < e.header.write.size := by simpa only [ElfHeader.write_size,ehdrSize] using small
  have eq := header_byte e separate (at_+i) small
  unfold Reader.readU8 at eq
  rw [dif_pos inside,dif_pos word] at eq
  change (encodeBody e).data[at_+i]? = e.header.write.data[at_+i]?
  have left : (encodeBody e).data[at_+i]? = some ((encodeBody e)[at_+i]) :=
    Array.getElem?_eq_getElem inside
  have right : e.header.write.data[at_+i]? = some (e.header.write[at_+i]) :=
    Array.getElem?_eq_getElem word
  exact left.trans ((congrArg some eq).trans right.symm)
#print axioms header_byte
#print axioms header_read
end Patchelf.Elf.AllocationGeometry
