import Patchelf.Elf.ResolutionCache
import Patchelf.Elf.ByteLevel
open Patchelf.Elf Patchelf.Elf.Encoder Patchelf.Elf.Reader Patchelf.Elf.Writer Patchelf.Elf.ClassView
namespace Patchelf.Elf.ResolutionCache

theorem declaredAfter (row : ByteArray) (cache count : Nat)
    (flag : readU64 row 8 &&& 0x40 != 0) (notRel : readU32 row 4 ≠ 9) (notRela : readU32 row 4 ≠ 4)
    (above : cache < (readU32 row 44).toNat) (owns : (readU32 row 44).toNat < count) :
    erasedSectionRow row cache count =
      .ok (splice row 40 (writeU32 (sectionAfterErase cache (readU32 row 40))),
           some (writeU32 ((readU32 row 44)-1))) := by
  simp [erasedSectionRow,sectionAfterErase,flag,notRel,notRela,Nat.ne_of_gt above,above,Nat.not_le_of_gt owns] <;> rfl

theorem erasedTarget (row : ByteArray) (count : Nat)
    (flag : readU64 row 8 &&& 0x40 != 0) (present : readU32 row 44 ≠ 0) :
    (erasedSectionRow row (readU32 row 44).toNat count).isOk = false := by
  simp [erasedSectionRow,flag,present] <;> rfl

/-- This input resource admits every same-sized intermediate. No equality about
a future table read or future validation result enters the source hypothesis. -/
theorem usefulWords (original : StoredNeeded.Licensed src words []) (width : base.size = src.size) :
    installInfoLinks src base words [] = .ok (StoredNeeded.emit base words) ∧
    ∀ w ∈ words, w.1.bytes (StoredNeeded.emit base words) = w.2 := by
  have usable : StoredNeeded.Licensed base words [] := by
    refine ⟨?_,by simp⟩
    intro w hw
    simpa only [width] using original.1 w hw
  constructor
  · simp [installInfoLinks,original,usable] <;> rfl
  · intro w hw
    exact StoredNeeded.emit_word usable hw

theorem emittedReference (licensed : StoredNeeded.Licensed src ws [])
    (noOpaque : infoPayloads e ws = []) (width : base.size = src.size)
    (word : (cell,writeU32 (sectionAfterErase cache old)) ∈ ws) :
    ∃ out, installInfoLinks src base ws (infoPayloads e ws) = .ok out ∧
      readU32 (cell.bytes out) 0 = sectionAfterErase cache old := by
  obtain ⟨done,fields⟩ := usefulWords licensed width
  refine ⟨_,noOpaque ▸ done,?_⟩
  rw [fields _ word,readU32_writeU32]

theorem survives (old : UInt32) (cache : Nat) (h : cache < old.toNat) :
    (sectionAfterErase cache old).toNat + 1 = old.toNat := by
  have pos : (1:UInt32) ≤ old := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ old.toNat; omega)
  simp [sectionAfterErase,Nat.ne_of_gt h,h,UInt32.toNat_sub_of_le old 1 pos]
  omega
/-- A retained independent span covered by one reference cell has its original
bytes in the result. This also allows coincidence at unchanged sub-word bytes. -/
theorem coveredPayload (original : StoredNeeded.Licensed src words reads)
    (intermediate : StoredNeeded.Licensed base words reads)
    (hw : (cell,bytes) ∈ words) (hr : area ∈ reads)
    (start : cell.pos ≤ area.pos) (stop : area.pos+area.len ≤ cell.pos+cell.len) :
    area.bytes (StoredNeeded.emit base words) = area.bytes src := by
  have crop (bs : ByteArray) :
      (cell.bytes bs).extract (area.pos-cell.pos) (area.pos+area.len-cell.pos) = area.bytes bs := by
    simp only [Span.bytes,ByteArray.extract_extract]
    rw [show cell.pos + (area.pos - cell.pos) = area.pos by omega,
      show cell.pos + (area.pos + area.len - cell.pos) = area.pos + area.len by omega,
      Nat.min_eq_left stop]
  rw [← StoredNeeded.emit_read original hr, ← crop (StoredNeeded.emit src words),
    ← crop (StoredNeeded.emit base words), StoredNeeded.emit_word intermediate hw,
    StoredNeeded.emit_word original hw]
end Patchelf.Elf.ResolutionCache
