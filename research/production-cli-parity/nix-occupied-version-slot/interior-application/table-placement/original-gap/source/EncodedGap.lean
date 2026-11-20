import HasData
import Patchelf.Elf.Encoder
open Patchelf.Elf Encoder Writer FileTrailer
namespace FixedOrigin

def Clear (e : ElfFile) (r : Interval) : Prop :=
  r.stop ≤ encodedFileSize e ∧
  IntervalDisjoint r.start r.stop 0 Layout.ehdrSize ∧
  IntervalDisjoint r.start r.stop e.header.phoff.val (e.header.phoff.val + e.phdrs.size * Layout.phdrSize) ∧
  IntervalDisjoint r.start r.stop e.header.shoff.val (e.header.shoff.val + e.sections.size * Layout.shdrSize) ∧
  ∀ (i : Fin e.sections.size), let sec := e.sections[i]
    sec.type = Layout.ShType.SHT_NOBITS ∨ sec.type = Layout.ShType.SHT_NULL ∨
      IntervalDisjoint r.start r.stop sec.offset.val (sec.offset.val+sec.encodedSize)

instance (e : ElfFile) (r : Interval) : Decidable (Clear e r) := by unfold Clear; infer_instance

private theorem across (b w : ByteArray) (j i : Nat) (fit : i < b.size)
    (h : IntervalDisjoint lo hi j (j+w.size)) (low : lo ≤ i) (high : i < hi) :
    Reader.readU8 (splice b j w) i = Reader.readU8 b i := by
  by_cases size : j+w.size ≤ b.size
  · apply Reader.readU8_splice_disjoint b j w size i fit
    rcases h with h | h <;> omega
  · simp [splice,size]

theorem encodeBody_gap (h : Clear e r) : hasData (encodeBody e) r = false := by
  obtain ⟨fit,header,program,sectionTable,sections⟩ := h
  change IntervalDisjoint r.start r.stop 0 64 at header
  rw [← ElfHeader.write_size e.header] at header
  rw [← writeArray_size_of_uniform ProgramHeader.write Layout.phdrSize ProgramHeader.write_size e.phdrs] at program
  have shSize := writeArray_size_of_uniform SectionHeader.write Layout.shdrSize SectionHeader.write_size (e.sections.map toShdr)
  rw [Array.size_map] at shSize
  rw [← shSize] at sectionTable
  apply Bool.eq_false_iff.mpr
  intro touched
  obtain ⟨i,lo,hi,nonzero⟩ := Patchelf.Research.TrailerFrame.hasData_iff.mp touched
  have iFit : i < encodedFileSize e := by omega
  have rawFit : i < (encodeBody e).size := by simpa only [encodeBody_size_eq] using iFit
  have readZero : Reader.readU8 (encodeBody e) i = 0 := by
    rw [encodeBody_eq]
    rw [readU8_foldl_section_splice_preserved e.sections r.start r.stop _ _ i lo (by omega)
      (by simpa only [splice_size,zeroBytes_size] using iFit)]
    · rw [across _ _ _ i (by simpa only [splice_size,zeroBytes_size] using iFit) sectionTable lo hi,
          across _ _ _ i (by simpa only [splice_size,zeroBytes_size] using iFit) program lo hi,
          across _ _ _ i (by simpa only [zeroBytes_size] using iFit) (by simpa using header) lo hi]
      simp only [Reader.readU8,ByteArray.getElem_eq_getElem_data,zeroBytes,Array.getElem_replicate,dite_eq_ite,ite_self]
    · intro j bounds
      rcases sections ⟨j,bounds⟩ with nbits | empty | free
      · exact Or.inl nbits
      · exact Or.inr (Or.inl empty)
      · by_cases nb : (e.sections[j]).type = Layout.ShType.SHT_NOBITS
        · exact Or.inl nb
        by_cases nl : (e.sections[j]).type = Layout.ShType.SHT_NULL
        · exact Or.inr (Or.inl nl)
        exact Or.inr (Or.inr ⟨free,by simpa only [splice_size,zeroBytes_size] using section_end_le_encodedFileSize e j bounds nb nl⟩)
  exact nonzero (by rw [getElem!_pos (encodeBody e) i rawFit]; simpa only [Reader.readU8,dif_pos rawFit] using readZero)
end FixedOrigin
#print axioms FixedOrigin.encodeBody_gap
