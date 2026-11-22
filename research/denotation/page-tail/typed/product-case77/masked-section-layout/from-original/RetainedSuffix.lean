import Patchelf.CLI.Flags
open Patchelf Elf CLI
namespace Moved
theorem fixedSuffix (src out : ByteArray) (e : ElfFile) :
    ((false || out.size == src.size) && keepsPathSuffix src e out) =
    (out.size == src.size && out.extract (FileTrailer.split src e).body.size out.size ==
      src.extract (FileTrailer.split src e).body.size src.size) := by
  simp only [Bool.false_or,keepsPathSuffix]
  by_cases eq : out.size=src.size
  · simp only [eq,beq_self_eq_true,Bool.true_and]
    generalize (FileTrailer.split src e).body.size = body
    by_cases h : body≤src.size
    · simp [Nat.sub_sub_self h]
    · have empty (b : ByteArray) (i : Nat) (h : b.size≤i) : b.extract i b.size={} := by
        apply ByteArray.ext_getElem
        · simp [ByteArray.size_extract];omega
        · intro i hi; simp [ByteArray.size_extract] at hi;omega
      have bound : src.size≤body := by omega
      rw [Nat.sub_eq_zero_of_le bound,Nat.sub_zero,←eq]
      simp only [Nat.zero_le,decide_true,Bool.true_and,empty out out.size (by omega),empty out body (by omega)]
  · simp only [beq_eq_false_iff_ne.mpr eq,Bool.false_and]
end Moved
