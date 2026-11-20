import CanonicalSections
open Patchelf Patchelf.Elf ClassView StoredNeeded
namespace OriginalComparison.ModeImage
open OriginalComparison.ModeValidity

def original (src : ByteArray) (h : ElfHeader) : ElfFile :=
  ⟨h,Decode.decodePhdrs src h.phoff.val h.phnum.toNat,(rows src h).map (sectionFromShdr src)⟩

theorem original_parse (header : Parse.parseHeader src = .ok h) :
    parseImage src = .ok (original src h) := by
  simp [parseImage,header,original,sectionsFromShdrs,rows,Functor.map,Except.map]

theorem canonical (valid : Licensed src ws []) (resource : Resource src ws h)
    (di pi : Nat) (dynBound : di < (rows src h).size) (poolBound : pi < (rows src h).size)
    (distinct : di ≠ pi)
    (dynKind : (rows src h)[di].type = Layout.ShType.SHT_DYNAMIC)
    (poolKind : (rows src h)[pi].type = Layout.ShType.SHT_STRTAB)
    (cells : ∀ i, i < (rows src h)[di].size.val/16 →
      EntryResource src ws ((rows src h)[di].offset.val+i*16) force)
    (other : ∀ k (hk : k < (rows src h).size), k ≠ di → k ≠ pi →
      Licensed src ws [field (rows src h)[k]])
    (poolRead : (field (rows src h)[pi]).bytes (emit src ws) = fresh.bytes) :
    model src ws h = ((original src h).updateSectionContent pi (.strtab fresh)).updateSectionContent di
      (.dynamic ((Decode.decodeDynamic src (rows src h)[di].offset.val ((rows src h)[di].size.val/16)).map (retag force))) := by
  let ds := (Decode.decodeDynamic src (rows src h)[di].offset.val ((rows src h)[di].size.val/16)).map (retag force)
  have hi : di < (original src h).sections.size := by simpa only [original,Array.size_map] using dynBound
  have hp : pi < (original src h).sections.size := by simpa only [original,Array.size_map] using poolBound
  have hi' : di < ((original src h).updateSectionContent pi (.strtab fresh)).sections.size := by simpa only [ElfFile.updateSectionContent_sections_size] using hi
  have sectionEq : (model src ws h).sections =
      (((original src h).updateSectionContent pi (.strtab fresh)).updateSectionContent di (.dynamic ds)).sections := by
    apply Array.ext
    · simp [model,original]
    · intro k hk hk'
      have bound : k < (rows src h).size := by simpa only [model,Array.size_map] using hk
      by_cases isDyn : k = di
      · subst k
        rw [ElfFile.updateSectionContent_getElem_self _ _ _ hi' hk']
        rw [ElfFile.updateSectionContent_getElem_ne _ _ _ _ hi distinct]
        simp only [model,original,Array.getElem_map]
        exact dynamic_section valid dynKind (resource _ (Array.getElem_mem dynBound)) cells
      · rw [ElfFile.updateSectionContent_getElem_ne _ _ _ _ (by simpa only [ElfFile.updateSectionContent_sections_size,original,Array.size_map] using bound) isDyn hk']
        by_cases isPool : k = pi
        · subst k
          rw [ElfFile.updateSectionContent_getElem_self _ _ _ hp]
          simp only [model,original,Array.getElem_map]
          exact pool_section valid poolKind (resource _ (Array.getElem_mem poolBound)) poolRead
        · rw [ElfFile.updateSectionContent_getElem_ne _ _ _ _ (by simpa only [original,Array.size_map] using bound) isPool]
          simp only [model,original,Array.getElem_map]
          exact kept_section valid (other _ bound isDyn isPool)
  cases finalEq : (((original src h).updateSectionContent pi (.strtab fresh)).updateSectionContent di (.dynamic ds)) with
  | mk hd ps ss =>
    have hdEq := congrArg ElfFile.header finalEq
    have psEq := congrArg ElfFile.phdrs finalEq
    simp only [ElfFile.updateSectionContent_header,ElfFile.updateSectionContent_phdrs,original] at hdEq psEq
    simp only [finalEq] at sectionEq
    change ElfFile.mk h _ _ = ElfFile.mk hd ps ss
    cases hdEq
    cases psEq
    cases sectionEq
    rfl
end OriginalComparison.ModeImage
