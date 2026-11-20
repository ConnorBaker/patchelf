import Patchelf.Elf.ResolutionCache
import Patchelf.Elf.ByteLevel

open Patchelf.Elf Patchelf.Elf.Reader Patchelf.Elf.Writer Patchelf.Elf.Encoder
namespace Patchelf.Elf.ResolutionCache

/-- Original declared rows select the field and the independent physical clients.
    All buffers with room for the selected surviving row admit the same field read. -/
theorem rowRead (src row : ByteArray) (e : ElfFile) (note start : Nat)
    (size : row.size = 64) (flag : readU64 row 8 &&& 0x40 != 0)
    (kind4 : readU32 row 4 ≠ 4) (kind9 : readU32 row 4 ≠ 9)
    (above : note < (readU32 row 44).toNat) (within : (readU32 row 44).toNat < e.sections.size)
    (nonzero : readU32 row 44 ≠ 0)
    (disjoint : infoReads e ⟨start+44,4⟩ true = [])
    (licensed : StoredNeeded.Licensed src [(⟨start+44,4⟩,writeU32 (readU32 row 44-1))]
                   (infoReads e ⟨start+44,4⟩ false)) :
    ∃ bytes, compactRow e src row note start = .ok (true,bytes) ∧
      ∀ buf : ByteArray, start+64 ≤ buf.size →
        readU32 (splice buf start bytes) (start+44) = readU32 row 44 - 1 := by
  unfold compactRow
  simp [flag,nonzero,above,Nat.ne_of_gt above,Nat.not_le_of_gt above,
    Nat.not_le_of_gt within,kind4,kind9,disjoint,licensed]
  try dsimp
  refine ⟨_,rfl,?_⟩
  intro buf fits
  have room : 44+(writeU32 (readU32 row 44-1)).size ≤ row.size := by simp [size]
  rw [readU32_splice_at_off_inside buf start _ (by simpa [size] using fits) _ (by omega)
    (by simp [size])]
  rw [show start+44-start=44 by omega]
  rw [readU32_splice_at_off_inside _ 44 _ (by simpa using room) 44 (by omega) (by simp)]
  exact readU32_writeU32 _

#print axioms rowRead
end Patchelf.Elf.ResolutionCache
