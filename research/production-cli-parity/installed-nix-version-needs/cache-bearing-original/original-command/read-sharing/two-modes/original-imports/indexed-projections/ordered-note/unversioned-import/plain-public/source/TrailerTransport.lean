import Patchelf.Elf.FileTrailer
import Patchelf.Elf.ClassDynamicRows
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Research.CacheTrailer

private theorem loop_fixed [Monad m] [LawfulMonad m] (xs : Array α) (b : β)
    (f : α → β → m (ForInStep β)) (fixed : ∀ x ∈ xs, f x b = pure (.yield b)) :
    forIn xs b f = pure b := by
  cases xs with
  | mk xs =>
    simp only [List.forIn_toArray]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mem_toArray,List.mem_cons] at fixed
      rw [List.forIn_cons,fixed x (Or.inl rfl)]
      simp only [pure_bind]
      exact ih (fun y hy => fixed y (Or.inr (by simpa only [List.mem_toArray] using hy)))

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem restore_tail (change : out ≠ input.body)
    (parsed : parse out = .ok target)
    (bounded : (FileTrailer.ownership out target.elf).stop ≤ out.size)
    (holes : ∀ r ∈ input.holes.filter (FileTrailer.hasData src),
      (FileTrailer.ownership out target.elf).ranges.any
        (fun span => r.start < span.stop && span.start < r.stop) = false ∧
      r.stop ≤ out.size ∧ src.extract r.start r.stop = out.extract r.start r.stop) :
    FileTrailer.restore src original input out = .ok (src.copySlice input.body.size out out.size (src.size-input.body.size)) := by
  unfold FileTrailer.restore
  split
  · rename_i same
    have eq : out = input.body := beq_iff_eq.mp same
    exact False.elim (change eq)
  · simp only [bind,pure,Except.bind,Except.pure]
    split
    · rename_i h
      have eq := (Bool.and_eq_true_iff.mp h).2
      have size : input.body.size = src.size := by simpa using eq
      simp [size, ByteArray.copySlice_eq_append]
    · simp only [parsed,Except.mapError]
      simp only [show ¬ (FileTrailer.ownership out target.elf).stop > out.size from by omega,↓reduceIte]
      rw [loop_fixed (b := MProd.mk (#[] : Array FileTrailer.Interval) out)]
      · rfl
      · intro r hr
        obtain ⟨free,fit,same⟩ := holes r hr
        simp [pure,Except.pure,free,fit,same]

end Patchelf.Research.CacheTrailer
