import Patchelf.Elf.ByteRoundtrip
open Patchelf.Elf Encoder Reader Writer Layout
namespace FixedOrigin.Payload

private def overlay (r off width : Nat) (payload : Unit → ByteArray) (prior : UInt8) : UInt8 :=
  if off ≤ r ∧ r < off+width then readU8 (payload ()) (r-off) else prior

private theorem overlay_eq (buf w : ByteArray) (r off : Nat) (within : off+w.size ≤ buf.size)
    (fits : r < buf.size) : readU8 (splice buf off w) r =
      overlay r off w.size (fun _ => w) (readU8 buf r) := by
  unfold overlay
  split
  · rename_i h
    exact readU8_splice_at_off_inside _ _ _ within _ h.1 h.2
  · apply readU8_splice_disjoint _ _ _ within _ fits
    omega

private def inSection (r : Nat) (prior : UInt8) (s : Section) :=
  if s.type = ShType.SHT_NOBITS ∨ s.type = ShType.SHT_NULL then prior
  else overlay r s.offset.val s.encodedSize (fun _ => s.writeContent) prior

private theorem sectionsByte (ss : List Section) (r : Nat) (buf : ByteArray)
    (fits : r < buf.size) (within : ∀ s ∈ ss, s.type ≠ ShType.SHT_NOBITS →
      s.type ≠ ShType.SHT_NULL → s.offset.val+s.encodedSize ≤ buf.size) :
    readU8 (ss.foldl sectionFoldStep buf) r = ss.foldl (inSection r) (readU8 buf r) := by
  induction ss generalizing buf with
  | nil => rfl
  | cons s tail ih =>
    simp only [List.foldl_cons]
    by_cases h : s.type = ShType.SHT_NOBITS ∨ s.type = ShType.SHT_NULL
    · simp only [sectionFoldStep,inSection,if_pos h]
      exact ih _ fits (fun z hz => within z (by simp [hz]))
    · simp only [sectionFoldStep,inSection,if_neg h]
      rw [ih _ (by simpa only [splice_size] using fits)
        (fun z hz h1 h2 => by simpa only [splice_size] using within z (by simp [hz]) h1 h2)]
      rw [overlay_eq _ _ _ _ (by rw [Section_writeContent_size_eq]; exact within _ (by simp) (fun v => h (.inl v)) (fun v => h (.inr v))) fits,Section_writeContent_size_eq]

/-- Read a selected coordinate from the planned header and section writes. An
    unowned byte is zero, including padding between adjacent NOTE sections. -/
def plannedByte (t : ElfFile) (r : Nat) :=
  let head := overlay r 0 ehdrSize (fun _ => t.header.write) 0
  let prog := overlay r t.header.phoff.val (t.phdrs.size*phdrSize)
    (fun _ => writeArray ProgramHeader.write t.phdrs) head
  let sh := overlay r t.header.shoff.val (t.sections.size*shdrSize)
    (fun _ => writeArray SectionHeader.write (t.sections.map toShdr)) prog
  t.sections.foldl (inSection r) sh

theorem plannedByte_eq (t : ElfFile) (r : Nat) (fits : r < encodedFileSize t) :
    readU8 (encodeBody t) r = plannedByte t r := by
  rw [encodeBody_eq]
  unfold plannedByte
  simp only [← Array.foldl_toList]
  rw [sectionsByte _ _ _ (by simpa only [splice_size,zeroBytes_size] using fits)
    (fun s hs nb nl => by
      obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hs)
      subst s
      simpa only [splice_size,zeroBytes_size] using section_end_le_encodedFileSize t i hi nb nl)]
  rw [overlay_eq,overlay_eq,overlay_eq]
  all_goals simp only [splice_size,zeroBytes_size,ElfHeader.write_size,writeArray_ProgramHeader_size,
    writeArray_SectionHeader_size,Array.size_map,Nat.zero_add]
  all_goals first | exact fits | exact shdr_end_le_encodedFileSize t | exact phdr_end_le_encodedFileSize t |
    exact encodedFileSize_ge_ehdr t | skip
  have zero : readU8 (zeroBytes (encodedFileSize t)) r = 0 := by
    unfold readU8
    rw [dif_pos (by simpa only [zeroBytes_size] using fits)]
    change (Array.replicate (encodedFileSize t) (0 : UInt8))[r]'_ = 0
    exact Array.getElem_replicate ..
  rw [zero]
  rfl

end FixedOrigin.Payload
