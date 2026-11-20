import Patchelf.Elf.Ops.ReplacePath
namespace Patchelf.Research.VerdefPath
open Elf

private def paint (b : ByteArray) (lo n : Nat) :=
  (List.range' lo n).foldl (fun out i => out.set! i 88) b

private theorem set_size (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).size = b.size := by
  cases b; simp [ByteArray.set!,ByteArray.size]

private theorem paint_succ (b : ByteArray) (lo n : Nat) :
    paint b lo (n+1) = (paint b lo n).set! (lo+n) 88 := by
  simp only [paint,List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem paint_size (b : ByteArray) (lo n : Nat) : (paint b lo n).size = b.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [paint_succ,set_size,ih]

private theorem set_read (b : ByteArray) (i j : Nat) (x : UInt8) (bound : i < b.size) :
    (b.set! i x)[j]? = if i = j then some x else b[j]? := by
  cases b with
  | mk data =>
    change (data.set! i x)[j]? = if i = j then some x else data[j]?
    simp [Array.getElem?_setIfInBounds,show i < data.size from bound]

private theorem paint_read (b : ByteArray) (lo n j : Nat) (fits : lo+n ≤ b.size) :
    (paint b lo n)[j]? = if lo ≤ j ∧ j < lo+n then some 88 else b[j]? := by
  induction n with
  | zero => simp [paint]; omega
  | succ n ih =>
    rw [paint_succ,set_read _ _ _ _ (by rw [paint_size]; omega),ih (by omega)]
    by_cases eq : lo+n=j
    · subst j; simp
    · rw [if_neg eq]
      have same : (lo ≤ j ∧ j < lo+n) ↔ (lo ≤ j ∧ j < lo+(n+1)) := by omega
      simp only [same]

private theorem copy_eq (b fresh : ByteArray) (lo : Nat) :
    fresh.copySlice 0 b lo fresh.size = b.extract 0 lo ++ fresh ++ b.extract (lo+fresh.size) b.size := by
  simp [ByteArray.copySlice_eq_append]

private theorem copy_size (b fresh : ByteArray) (lo : Nat) (fits : lo+fresh.size ≤ b.size) :
    (fresh.copySlice 0 b lo fresh.size).size = b.size := by
  rw [copy_eq]
  simp only [ByteArray.size_append,ByteArray.size_extract]
  omega

private theorem copy_read (b fresh : ByteArray) (lo j : Nat) (fits : lo+fresh.size ≤ b.size) :
    (fresh.copySlice 0 b lo fresh.size)[j]? =
      if lo ≤ j ∧ j < lo+fresh.size then fresh[j-lo]? else b[j]? := by
  have left : (b.extract 0 lo).size = lo := by simp; omega
  have added : (b.extract 0 lo ++ fresh).size = lo+fresh.size := by simp only [ByteArray.size_append,left]
  by_cases here : j < b.size
  · have dest : j < (fresh.copySlice 0 b lo fresh.size).size := by rw [copy_size _ _ _ fits]; exact here
    rw [getElem?_pos (fresh.copySlice 0 b lo fresh.size) j dest]
    by_cases mid : lo ≤ j ∧ j < lo+fresh.size
    · rw [if_pos mid,getElem?_pos fresh (j-lo) (by omega)]
      congr 1
      simp only [copy_eq]
      rw [ByteArray.getElem_append_left (by omega),ByteArray.getElem_append_right (by omega)]
      simp only [left]
    · rw [if_neg mid,getElem?_pos b j here]
      congr 1
      simp only [copy_eq]
      by_cases low : j < lo
      · rw [ByteArray.getElem_append_left (by omega),ByteArray.getElem_append_left (by omega)]
        simp [ByteArray.getElem_extract]
      · rw [ByteArray.getElem_append_right (by omega),ByteArray.getElem_extract]
        congr 1
        omega
  · rw [getElem?_neg (fresh.copySlice 0 b lo fresh.size) j (by rw [copy_size _ _ _ fits]; exact here), if_neg (by omega), getElem?_neg b j here]
private theorem rewrite_eq (b fresh : ByteArray) (lo hi : Nat) (fit : fresh.size ≤ hi-lo) :
    rewritePathRange b lo hi fresh =
      (fresh.copySlice 0 (paint b lo (hi-lo)) lo fresh.size).set! (lo+fresh.size) 0 := by
  simp only [rewritePathRange, Std.Legacy.Range.forIn_eq_forIn_range']
  simp [paint, Std.Legacy.Range.size, fit]

/-- Fitting replacements retain file size, including the final NUL write. -/
theorem rewrite_size (b fresh : ByteArray) (lo hi : Nat) (ordered : lo ≤ hi)
    (bound : hi < b.size) (fit : fresh.size ≤ hi-lo) :
    (rewritePathRange b lo hi fresh).size = b.size := by
  rw [rewrite_eq _ _ _ _ fit,set_size,copy_size _ _ _ (by rw [paint_size]; omega),paint_size]

/-- Exact support of the production scrub, fresh copy and terminating-NUL write. -/
theorem rewrite_byte (b fresh : ByteArray) (lo hi j : Nat) (ordered : lo ≤ hi)
    (bound : hi < b.size) (fit : fresh.size ≤ hi-lo) :
    (rewritePathRange b lo hi fresh)[j]? =
      if lo+fresh.size = j then some 0
      else if lo ≤ j ∧ j < lo+fresh.size then fresh[j-lo]?
      else if lo ≤ j ∧ j < hi then some 88 else b[j]? := by
  rw [rewrite_eq _ _ _ _ fit,set_read _ _ _ _ (by rw [copy_size _ _ _ (by rw [paint_size]; omega),paint_size]; omega),
    copy_read _ _ _ _ (by rw [paint_size]; omega),paint_read _ _ _ _ (by omega)]
  have endeq : lo+(hi-lo)=hi := by omega
  rw [endeq]

theorem rewrite_fresh (b fresh : ByteArray) (lo hi k : Nat) (ordered : lo ≤ hi)
    (bound : hi < b.size) (fit : fresh.size ≤ hi-lo) (index : k < fresh.size) :
    (rewritePathRange b lo hi fresh)[lo+k]? = fresh[k]? := by
  rw [rewrite_byte _ _ _ _ _ ordered bound fit,if_neg (by omega),if_pos (by omega)]
  congr 1
  omega

theorem rewrite_nul (b fresh : ByteArray) (lo hi : Nat) (ordered : lo ≤ hi)
    (bound : hi < b.size) (fit : fresh.size ≤ hi-lo) :
    (rewritePathRange b lo hi fresh)[lo+fresh.size]? = some 0 := by
  rw [rewrite_byte _ _ _ _ _ ordered bound fit,if_pos rfl]

theorem rewrite_scrubbed (b fresh : ByteArray) (lo hi j : Nat) (ordered : lo ≤ hi)
    (bound : hi < b.size) (fit : fresh.size ≤ hi-lo)
    (tail : lo+fresh.size < j) (beforeEnd : j < hi) :
    (rewritePathRange b lo hi fresh)[j]? = some 88 := by
  rw [rewrite_byte _ _ _ _ _ ordered bound fit,if_neg (by omega),if_neg (by omega),if_pos (by omega)]

theorem rewrite_outside (b fresh : ByteArray) (lo hi j : Nat) (ordered : lo ≤ hi)
    (bound : hi < b.size) (fit : fresh.size ≤ hi-lo) (away : j < lo ∨ hi < j) :
    (rewritePathRange b lo hi fresh)[j]? = b[j]? := by
  rw [rewrite_byte _ _ _ _ _ ordered bound fit,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

/-- A strict fit leaves the old range's final byte intact. -/
theorem rewrite_old_end (b fresh : ByteArray) (lo hi : Nat) (ordered : lo ≤ hi)
    (bound : hi < b.size) (fit : fresh.size < hi-lo) :
    (rewritePathRange b lo hi fresh)[hi]? = b[hi]? := by
  rw [rewrite_byte _ _ _ _ _ ordered bound (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

/-- At the newly inserted NUL, any nonzero old occurrence byte is destroyed. -/
theorem rewrite_changed_occurrence (b fresh : ByteArray) (lo hi : Nat) (ordered : lo ≤ hi)
    (bound : hi < b.size) (fit : fresh.size ≤ hi-lo)
    (oldNonzero : b[lo+fresh.size]? ≠ some 0) :
    (rewritePathRange b lo hi fresh)[lo+fresh.size]? ≠ b[lo+fresh.size]? := by
  rw [rewrite_nul _ _ _ _ ordered bound fit]
  exact Ne.symm oldNonzero

end Patchelf.Research.VerdefPath

