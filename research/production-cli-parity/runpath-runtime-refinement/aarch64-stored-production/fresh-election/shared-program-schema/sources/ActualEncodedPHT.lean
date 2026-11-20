import SyncLayout
open Patchelf.Elf Patchelf.Elf.Layout Patchelf.Elf.Encoder Patchelf.Elf.Writer
namespace Patchelf.Elf.AllocationGeometry

theorem program_byte (e : ElfFile) (separate : e.spliceRegionsDisjoint)
    (k : Nat) (bound : k < e.phdrs.size * phdrSize) :
    Reader.readU8 (encodeBody e) (e.header.phoff.val+k) =
      Reader.readU8 (writeArray ProgramHeader.write e.phdrs) k := by
  have pe := phdr_end_le_encodedFileSize e
  have se := shdr_end_le_encodedFileSize e
  rw [encodeBody_eq]
  rw [readU8_foldl_section_splice_preserved e.sections e.header.phoff.val
    (e.header.phoff.val+e.phdrs.size*phdrSize) _ (fun i hi => ?_)
    _ (by omega) (by omega) (by simp only [splice_size,zeroBytes_size]; omega)]
  · rw [Reader.readU8_splice_disjoint _ _ _
      (by simpa only [splice_size,zeroBytes_size,writeArray_SectionHeader_size,Array.size_map] using se)
      _ (by simp only [splice_size,zeroBytes_size]; omega) ?_]
    · have fit : e.header.phoff.val + (writeArray ProgramHeader.write e.phdrs).size ≤
          (splice (zeroBytes (encodedFileSize e)) 0 (ElfHeader.write e.header)).size := by
        simpa only [splice_size,zeroBytes_size,writeArray_ProgramHeader_size] using pe
      rw [Reader.readU8_splice_at_off_inside _ _ _ fit _ (by omega)
        (by rw [writeArray_ProgramHeader_size]; omega)]
      simp
    · rcases separate.phdr_shdr_disjoint with h | h
      · left; omega
      · right; simpa only [writeArray_SectionHeader_size,Array.size_map] using Nat.le_trans h (by omega)
  · by_cases hn : (e.sections[i]'hi).type = ShType.SHT_NOBITS
    · exact Or.inl hn
    · by_cases hz : (e.sections[i]'hi).type = ShType.SHT_NULL
      · exact Or.inr (Or.inl hz)
      · refine Or.inr (Or.inr ⟨?_,?_⟩)
        · exact (separate.phdr_sec_disjoint i hi).resolve_left hn |>.resolve_left hz
        · simpa only [splice_size,zeroBytes_size] using section_end_le_encodedFileSize e i hi hn hz

theorem program_bytes (e : ElfFile) (separate : e.spliceRegionsDisjoint) :
    (encodeBody e).extract e.header.phoff.val
      (e.header.phoff.val+e.phdrs.size*phdrSize) = writeArray ProgramHeader.write e.phdrs := by
  have pe := phdr_end_le_encodedFileSize e
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract,encodeBody_size_eq,writeArray_ProgramHeader_size]
    omega
  · intro i hi _
    have bound : i < e.phdrs.size*phdrSize := by
      simp only [ByteArray.size_extract,encodeBody_size_eq] at hi
      omega
    have inside : e.header.phoff.val+i < (encodeBody e).size := by
      rw [encodeBody_size_eq]; omega
    have word : i < (writeArray ProgramHeader.write e.phdrs).size := by
      simpa only [writeArray_ProgramHeader_size] using bound
    have same := program_byte e separate i bound
    unfold Reader.readU8 at same
    rw [dif_pos inside,dif_pos word] at same
    simpa only [ByteArray.getElem_extract] using same

theorem edit_program_bytes (page : Option Nat) (before edited : ElfFile) :
    let placed := (PoolGrowth.extend? before edited).getD edited
    lostMappings before placed = none →
    (∀ h : 0 < placed.sections.size, (placed.sections[0]'h).type = ShType.SHT_NULL) →
    placed.headerPhdrDisjoint → placed.headerShdrDisjoint → placed.phdrShdrDisjoint →
    placed.headerSectionDisjoint → placed.phdrSectionDisjoint →
    let normalized := prepLayoutForEncodeWith page (syncDtStrszInFile placed)
      (lostMappings before placed) (fun target => syncDtAddrTagsInFile target (placedAddress before target))
    (encodeEditWith page before edited).extract normalized.header.phoff.val
      (normalized.header.phoff.val+normalized.phdrs.size*phdrSize) =
      writeArray ProgramHeader.write normalized.phdrs := by
  intro placed noMask null hp hs ps hc pc normalized
  exact program_bytes normalized (edit_layout_disjoint page before edited noMask null hp hs ps hc pc)

#print axioms program_byte
#print axioms program_bytes
#print axioms edit_program_bytes
end Patchelf.Elf.AllocationGeometry
