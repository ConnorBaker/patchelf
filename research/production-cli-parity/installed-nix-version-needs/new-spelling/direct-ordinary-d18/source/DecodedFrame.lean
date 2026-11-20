import Patchelf.Elf.ByteRoundtrip

namespace Patchelf.Research.ProductionInsertion
open Elf Elf.Layout

private theorem readByteWindow (bs : ByteArray) (off n i : Nat) (hi : i < n) :
    Reader.readU8 bs (off+i) = Reader.readU8 (bs.extract off (off+n)) i := by
  unfold Reader.readU8
  split <;> rename_i h <;> split <;> rename_i h'
  · rw [ByteArray.getElem_extract]
  · simp only [ByteArray.size_extract] at h'; omega
  · simp only [ByteArray.size_extract] at h'; omega
  · rfl

private theorem typedWindow (a b : ByteArray) (x y n : Nat)
    (same : a.extract x (x+n) = b.extract y (y+n)) :
    Decode.decodeDynamic a x (n/16) = Decode.decodeDynamic b y (n/16) ∧
    Decode.decodeDynsym a x (n/24) = Decode.decodeDynsym b y (n/24) ∧
    Decode.decodeVersym a x (n/2) = Decode.decodeVersym b y (n/2) := by
  have byte (i : Nat) (hi : i < n) : Reader.readU8 a (x+i) = Reader.readU8 b (y+i) := by
    rw [readByteWindow a x n i hi, same, ← readByteWindow b y n i hi]
  constructor
  · apply decodeDynamic_congr
    intro i hi
    simp only [Decode.decodeDynEntry, Reader.readU64, Reader.readU32, Layout.dynEntrySize,
      Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
    simp (disch := omega) only [byte]
  constructor
  · apply Array.ext
    · simp only [Decode.decodeDynsym_size]
    · intro i ha hb
      rw [Decode.decodeDynsym_size] at ha
      simp only [Decode.decodeDynsym_getElem, Decode.decodeSym, Reader.readU64, Reader.readU32,
        Reader.readU16, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
      simp (disch := omega) only [byte]
  · unfold Decode.decodeVersym
    apply Array.ext
    · simp only [Decode.buildArray_size]
    · intro i ha hb
      rw [Decode.buildArray_size] at ha
      simp only [Decode.buildArray_getElem, Reader.readU16, Nat.add_assoc]
      simp (disch := omega) only [byte]

/-- The actual section decoder depends only on its kind, declared size and
    clipped file bytes. NOBITS never reads the buffer. File offsets may differ
    and either file may end inside the declared extent. -/
theorem decodeSectionContent_frame (a b : ByteArray) (p q : SectionHeader)
    (kind : p.type = q.type) (size : p.size = q.size)
    (bytes : p.type ≠ ShType.SHT_NOBITS →
      Reader.readBytes a p.offset.val p.size.val = Reader.readBytes b q.offset.val q.size.val) :
    decodeSectionContent a p = decodeSectionContent b q := by
  by_cases nb : p.type = ShType.SHT_NOBITS
  · simp [decodeSectionContent, nb, ← kind, ← size]
  have h := bytes nb
  rw [← size] at h
  obtain ⟨dyn, sym, ver⟩ := typedWindow a b p.offset.val q.offset.val p.size.val h
  unfold decodeSectionContent
  simp only [← kind, ← size, nb, dite_false, Decode.decodeStringTable, h,
    Layout.dynEntrySize, Layout.symEntrySize, dyn, sym, ver]

end Patchelf.Research.ProductionInsertion
