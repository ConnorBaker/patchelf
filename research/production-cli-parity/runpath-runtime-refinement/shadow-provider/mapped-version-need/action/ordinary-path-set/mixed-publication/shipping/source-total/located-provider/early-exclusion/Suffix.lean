module
public import Patchelf.Elf.MixedPathSpelling
import all Std.Data.ByteSlice
public section
open Patchelf.Elf
/-- Two overlapping byte intervals each holding a complete C-string finish at the
same NUL. Their last min(lengths) bytes therefore agree. The longer interval
may begin before the path write and consume pre-existing bytes. -/
theorem shared_suffix (read : Nat → UInt8) (path goal : ByteArray) (p g : Nat)
    (pp : ∀ j (h : j < path.size), read (p+j) = path[j] ∧ read (p+j) ≠ 0)
    (gp : ∀ j (h : j < goal.size), read (g+j) = goal[j] ∧ read (g+j) ≠ 0)
    (pz : read (p+path.size) = 0) (gz : read (g+goal.size) = 0)
    (overlap : g ≤ p+path.size ∧ p ≤ g+goal.size) :
    p+path.size = g+goal.size ∧ ∀ i (h : i < min path.size goal.size),
      path[path.size-min path.size goal.size+i]'(by omega) =
      goal[goal.size-min path.size goal.size+i]'(by omega) := by
  have ends : p+path.size = g+goal.size := by
    apply Classical.byContradiction
    intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · let j := p+path.size-g
      have bound : j < goal.size := by dsimp [j]; omega
      exact (gp j bound).2 (by rw [show g+j=p+path.size by dsimp [j]; omega]; exact pz)
    · let j := g+goal.size-p
      have bound : j < path.size := by dsimp [j]; omega
      exact (pp j bound).2 (by rw [show p+j=g+goal.size by dsimp [j]; omega]; exact gz)
  refine ⟨ends,fun i h => ?_⟩
  rw [←(pp _ (by omega)).1,←(gp _ (by omega)).1]
  congr 1
  omega
open Patchelf.Elf.NeededReplacement
private theorem suffixBytes (b : ByteArray) (n : Nat) :
    (b.toByteSlice (b.size-n)).toByteArray = b.extract (b.size-n) b.size := by
  simp [ByteArray.toByteSlice, ByteSlice.toByteArray,ByteSlice.size,ByteSlice.start,
    ByteSlice.stop,ByteSlice.byteArray]
theorem maySpell_of_overlapping_reads (read : Nat → UInt8) (src path goal : ByteArray) (p g : Nat)
    (pp : ∀ j (h : j < path.size), read (p+j) = path[j] ∧ read (p+j) ≠ 0)
    (gp : ∀ j (h : j < goal.size), read (g+j) = goal[j] ∧ read (g+j) ≠ 0)
    (pz : read (p+path.size) = 0) (gz : read (g+goal.size) = 0)
    (overlap : g ≤ p+path.size ∧ p ≤ g+goal.size) (w a b : ClassView.Span) :
    maySpell src path goal w a b = true := by
  let n := min path.size goal.size
  have ⟨_,agree⟩ := shared_suffix read path goal p g pp gp pz gz overlap
  have arrays : path.extract (path.size-n) path.size = goal.extract (goal.size-n) goal.size := by
    apply ByteArray.ext_getElem
    · simp [n,ByteArray.size_extract]; omega
    · intro i hi hi'
      rw [ByteArray.getElem_extract,ByteArray.getElem_extract]
      apply agree
      simp [n,ByteArray.size_extract] at hi
      omega
  have same : (path.toByteSlice (path.size-n) == goal.toByteSlice (goal.size-n)) = true := by
    change ((_ : ByteSlice).toByteArray == (_ : ByteSlice).toByteArray) = true
    rw [suffixBytes,suffixBytes,arrays]
    cases goal.extract (goal.size-n) goal.size with | mk arr => exact beq_self_eq_true arr
  dsimp [n] at same
  simp [maySpell,same]

theorem maySpell_of_existing (src path goal : ByteArray) (w a b : ClassView.Span) (i : Nat)
    (bound : i+(goal.push 0).toByteSlice.size ≤ w.len)
    (stored : (src.toByteSlice (w.pos+i) (w.pos+i+(goal.push 0).toByteSlice.size) ==
      (goal.push 0).toByteSlice) = true) : maySpell src path goal w a b = true := by
  let n := (goal.push 0).toByteSlice
  let pred := fun j => decide (j+n.size ≤ w.len) && src.toByteSlice (w.pos+j) (w.pos+j+n.size) == n
  have visit : ((0...w.len).iter.find? pred).isSome = true := by
    rw [← Std.Iter.find?_toList, Std.Rco.toList_iter, ← List.range_eq_toList_rco,
      List.find?_isSome]
    have pos : 0 < n.size := by simp [n,ByteSlice.size,ByteArray.toByteSlice,ByteSlice.start,ByteSlice.stop]
    exact ⟨i,List.mem_range.mpr (by change i+n.size ≤ w.len at bound; omega),Bool.and_eq_true_iff.mpr ⟨decide_eq_true bound,stored⟩⟩
  unfold maySpell
  dsimp only [Id.run]
  split <;> try rfl
  split <;> first | rfl | exact visit
