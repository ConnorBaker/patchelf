import RunMeaning
open Patchelf Elf ClassView StoredNeeded
namespace Pointwise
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


private theorem overdraft (buf : ByteArray) (n : Nat) :
    rewritePathRange buf 0 n ⟨Array.replicate (n+1) 0⟩=paint buf 0 n := by
  simp only [rewritePathRange,Std.Legacy.Range.forIn_eq_forIn_range']
  simp [paint,Std.Legacy.Range.size,ByteArray.size,show ¬ n+1≤n by omega]

theorem close_assigned (bs : ByteArray) (lo hi : Nat) (h : lo≤hi) (fin : hi≤bs.size) (ws : Words) (x : Nat) :
    assigned (close (SourceReads.actual bs) lo hi::ws) x =
      if lo≤x ∧ x<hi then some 88 else assigned ws x := by
  let area := Span.mk lo (hi-lo)
  have sz : (area.bytes bs).size=hi-lo := by simp [area,Span.bytes];omega
  have fx : 0+(hi-lo)≤(area.bytes bs).size := by omega
  simp only [assigned,List.findSome?_cons,close,SourceReads.actual]
  rw [overdraft]
  by_cases low : lo≤x
  · rw [if_pos low,paint_read (area.bytes bs) _ _ _ fx]
    by_cases high : x<hi
    · simp [show x-lo<hi-lo by omega,low,high]
    · simp [show ¬x-lo<hi-lo by omega,getElem?_neg (area.bytes bs) (x-lo) (by omega),low,high]
  · simp [low]
def Good (n : Nat) (w : Span × ByteArray) :=
  w.1.pos+w.1.len≤n ∧ w.1.len=w.2.size ∧ ∀ i : Fin w.2.size, w.2[i.val]=88

theorem shape (bs : ByteArray) {lo hi : Nat} (l : lo≤bs.size) (h : hi≤bs.size) :
    Good bs.size (close (SourceReads.actual bs) lo hi) := by
  let b := (Span.mk lo (hi-lo)).bytes bs
  have sz : b.size=hi-lo := by simp [b,Span.bytes];omega
  unfold Good close
  simp only [SourceReads.actual,overdraft,paint_size]
  refine ⟨by omega,sz.symm,?_⟩
  intro i
  have obs := paint_read b 0 (hi-lo) i.val (by omega)
  have fit := i.isLt
  simp only [overdraft,paint_size] at fit
  change i.val<b.size at fit
  have inside : i.val<hi-lo := by omega
  have painted : i.val<(paint b 0 (hi-lo)).size := by rw [paint_size]; exact fit
  simpa only [getElem?_pos (paint b 0 (hi-lo)) i.val painted,Nat.zero_le,Nat.zero_add,inside,and_self,ite_true,Option.some.injEq] using obs
end Pointwise
