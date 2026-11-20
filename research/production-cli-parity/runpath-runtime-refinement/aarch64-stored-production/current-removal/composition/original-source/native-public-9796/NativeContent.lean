import NativeImage
namespace Patchelf.Research.NativeExtents
open Patchelf.Elf ClassView StoredNeeded StoredRunpath

theorem within_read {read : ByteArray → Nat → α} (outer : Span) (within : outer ∈ frame)
    (lic : Licensed src ws frame) (atByte len : Nat) (lo : outer.pos ≤ atByte)
    (hi : atByte+len ≤ outer.pos+outer.len)
    (slice : ∀ b : ByteArray, atByte+len ≤ b.size →
      read b atByte = read (b.extract atByte (atByte+len)) 0) :
    read (emit src ws) atByte = read src atByte := by
  have fit := (lic.2 _ within).1
  have back : atByte+len ≤ src.size := by omega
  have eq := emit_read_inside (s := ⟨atByte,len⟩) lic outer within lo hi
  exact (slice _ (by simpa only [emit_size] using back)).trans
    ((congrArg (fun b => read b 0) eq).trans (slice _ back).symm)

def payloadSpan (sh : SectionHeader) : Span := ⟨sh.offset.val,sh.size.val⟩

theorem other_content (s : SectionHeader) (nonDyn : s.type ≠ Layout.ShType.SHT_DYNAMIC)
    (lic : Licensed src ws frame)
    (enrolled : s.type ≠ Layout.ShType.SHT_NOBITS → payloadSpan s ∈ frame) :
    sectionFromShdr (emit src ws) s = sectionFromShdr src s := by
  suffices eq : decodeSectionContent (emit src ws) s = decodeSectionContent src s by
    simp only [sectionFromShdr,eq]
  unfold decodeSectionContent
  by_cases a : s.type = Layout.ShType.SHT_NOBITS
  · simp only [dif_pos a]
  simp only [dif_neg a,dif_neg nonDyn]
  have mem := enrolled a
  have block := emit_read lic mem
  by_cases b : s.type = Layout.ShType.SHT_STRTAB
  · simp only [dif_pos b,Decode.decodeStringTable,StringTable.mk.injEq,SectionContent.strtab.injEq]
    exact block
  simp only [dif_neg b]
  by_cases c : s.type = Layout.ShType.SHT_DYNSYM
  · simp only [dif_pos c,SectionContent.dynsym.injEq]
    apply Array.ext
    · simp
    · intro i hi _
      have bound : i < s.size.val / 24 := by simpa [Decode.decodeDynsym_size,Layout.symEntrySize] using hi
      rw [Decode.decodeDynsym_getElem,Decode.decodeDynsym_getElem]
      apply within_read (payloadSpan s) mem lic _ 24
      · dsimp [payloadSpan,Layout.symEntrySize]; omega
      · dsimp [payloadSpan,Layout.symEntrySize]; omega
      · exact fun buf h => decodeSym_eq_slice buf _ h
  simp only [dif_neg c]
  by_cases e : s.type = Layout.ShType.SHT_GNU_VERSYM
  · simp only [dif_pos e,SectionContent.versym.injEq,Decode.decodeVersym]
    apply Array.ext
    · simp
    · intro i hi _
      have bound : i < s.size.val / 2 := by simpa using hi
      rw [Decode.buildArray_getElem,Decode.buildArray_getElem]
      apply within_read (payloadSpan s) mem lic _ 2
      · dsimp [payloadSpan]; omega
      · dsimp [payloadSpan]; omega
      · intro buf h; exact readU16_extract_eq buf _ 2 0 (by decide) h
  simp only [dif_neg e,SectionContent.raw.injEq]
  exact ⟨trivial,block⟩

def phSpan (h : ElfHeader) : Span := ⟨h.phoff.val,h.phnum.toNat*56⟩

theorem samePhdrs (h : ElfHeader) (lic : Licensed src ws frame) (mem : phSpan h ∈ frame) :
    Decode.decodePhdrs (emit src ws) h.phoff.val h.phnum.toNat = Decode.decodePhdrs src h.phoff.val h.phnum.toNat := by
  apply Array.ext
  · simp
  · intro i hi _
    have bound : i < h.phnum.toNat := by simpa using hi
    rw [Decode.decodePhdrs_getElem,Decode.decodePhdrs_getElem]
    apply within_read (phSpan h) mem lic _ 56
    · dsimp [phSpan,Layout.phdrSize]; omega
    · dsimp [phSpan,Layout.phdrSize]; omega
    · exact fun buf fit => decodePhdr_eq_slice buf _ fit

end Patchelf.Research.NativeExtents
