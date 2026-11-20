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

theorem actual_fitting (src : ByteArray) (template : ElfFile) (e : ValidElfFile)
    (mode : Bool) (p : ByteArray) (present : e.dynamic.isSome)
    (defs : Option (ClassView.SourceDefinitions src)) (lo hi : Nat)
    (slot : exclusivePath? src template e defs (some p) = some (lo,hi))
    (ord : lo ≤ hi) (bound : hi < e.dynstr.bytes.size) (fit : p.size ≤ hi-lo) :
    let b := rewritePathRange e.dynstr.bytes lo hi p
    ∃ (pool : StringSection) (grow : e.dynstr.size ≤ pool.size) (off : Fin pool.size),
      pool.bytes = b ∧ pool.size = e.dynstr.size ∧ off.val = lo ∧
      replacePathBytes src template e mode p present defs = setPathInPool e mode pool grow off := by
  let b := rewritePathRange e.dynstr.bytes lo hi p
  have wf := pool_wf e.dynstr lo hi p ord bound fit
  let pool : StringSection := ⟨b,wf⟩
  have sz : pool.size = e.dynstr.size := rewrite_size _ _ _ _ ord bound fit
  have grow : e.dynstr.size ≤ pool.size := Nat.le_of_eq sz.symm
  have here : lo < pool.size := by rw [sz]; exact Nat.lt_of_le_of_lt ord bound
  have nonempty : e.dynstr.size ≠ 0 := by change e.dynstr.bytes.size ≠ 0; omega
  refine ⟨pool,grow,⟨lo,here⟩,rfl,sz,rfl,?_⟩
  dsimp only [pool,b] at grow here ⊢
  simp only [replacePathBytes, dif_neg nonempty, slot, dif_pos wf, dif_pos grow, dif_pos here, if_pos fit]
  rfl

end Patchelf.Research.FittingSlot
