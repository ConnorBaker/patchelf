import Patchelf.Elf.Basic
namespace Patchelf.Research.ProductionInsertion
open Elf
/-- Retain any already terminated string, including a suffix or repeated
    reference, when the class writer places further bytes after the pool. -/
theorem retained_pool_read (pool tail : ByteArray) (idx : Nat) (s : ByteArray)
    (read : (StringTable.mk pool).lookup idx = some s) :
    (StringTable.mk (pool ++ tail)).lookup idx = some s := by
  have fit : idx < pool.size := by
    by_cases h : idx < pool.size
    · exact h
    · simp [StringTable.lookup, Nat.le_of_not_gt h] at read
  have raw : StringTable.findNullFrom pool idx idx = some s := by
    simpa only [StringTable.lookup,if_neg (Nat.not_le.mpr fit)] using read
  have newFit : idx < (pool ++ tail).size := by simp; omega
  rw [StringTable.lookup, if_neg (Nat.not_le.mpr newFit)]
  suffices ∀ i, StringTable.findNullFrom pool idx i = some s →
      StringTable.findNullFrom (pool ++ tail) idx i = some s from this idx raw
  intro i
  induction i using StringTable.findNullFrom.induct pool with
  | case1 j bound zero =>
    have larger : j < pool.size + tail.size := by omega
    rw [StringTable.findNullFrom.eq_def, StringTable.findNullFrom.eq_def (bs := pool ++ tail)]
    have empty : tail.extract (idx - pool.size) 0 = {} := ByteArray.extract_eq_empty_iff.mpr (by simp)
    simp [bound,larger,ByteArray.getElem_append_left bound,zero,ByteArray.extract_append,
      Nat.sub_eq_zero_of_le (Nat.le_of_lt bound),empty]
  | case2 j bound nz ih =>
    have larger : j < pool.size + tail.size := by omega
    rw [StringTable.findNullFrom.eq_def, StringTable.findNullFrom.eq_def (bs := pool ++ tail)]
    simpa [bound,larger,ByteArray.getElem_append_left bound,nz] using ih
  | case3 j outside =>
    rw [StringTable.findNullFrom.eq_def]
    simp [outside]

end Patchelf.Research.ProductionInsertion
