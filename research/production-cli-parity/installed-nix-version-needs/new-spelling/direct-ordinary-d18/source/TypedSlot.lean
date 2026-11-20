import RewriteRange
namespace Patchelf.Research.FittingSlot
open Patchelf.Elf Patchelf.Research.VerdefPath
theorem pool_wf (s : StringSection) (lo hi : Nat) (p : ByteArray)
    (ord : lo ≤ hi) (bound : hi < s.bytes.size) (fit : p.size ≤ hi-lo) :
    (⟨rewritePathRange s.bytes lo hi p⟩ : StringTable).WellFormed := by
  have sz := rewrite_size s.bytes p lo hi ord bound fit
  have orig := s.wf
  rcases orig with empty | ⟨pos,last⟩
  · change s.bytes.size = 0 at empty
    omega
  · right
    refine ⟨by simpa only [sz] using pos, ?_⟩
    change s.bytes[s.bytes.size-1] = 0 at last
    have endbyte := rewrite_byte s.bytes p lo hi (s.bytes.size-1) ord bound fit
    have raw : s.bytes[s.bytes.size-1]? = some 0 := by
      rw [getElem?_pos s.bytes _ (by omega), last]
    have nxt : (rewritePathRange s.bytes lo hi p)[s.bytes.size-1]? = some 0 := by
      rw [endbyte]
      split <;> rename_i h
      · rfl
      · rw [if_neg (by omega),if_neg (by omega),raw]
    rw [getElem?_pos _ _ (by omega),Option.some.injEq] at nxt
    simpa only [sz] using nxt

end Patchelf.Research.FittingSlot
