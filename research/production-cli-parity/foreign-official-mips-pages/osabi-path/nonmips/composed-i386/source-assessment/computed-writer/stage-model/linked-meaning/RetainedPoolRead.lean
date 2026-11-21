import Patchelf.Elf.Basic
namespace Patchelf.Research.ProductionInsertion
open Elf
/-- Same actual lookup/append law as RetainedPoolRead, using SDK slice laws. -/
theorem retained_pool_read (pool tail : ByteArray) (idx : Nat) (s : ByteArray)
    (read : (StringTable.mk pool).lookup idx = some s) :
    (StringTable.mk (pool ++ tail)).lookup idx = some s := by
  have step : ∀ i, StringTable.findNullFrom pool idx i = some s →
      StringTable.findNullFrom (pool ++ tail) idx i = some s := by
    intro i
    induction i using StringTable.findNullFrom.induct pool with
    | case1 j bound zero =>
      rw [StringTable.findNullFrom.eq_def, StringTable.findNullFrom.eq_def (bs := pool ++ tail)]
      have empty : tail.extract (idx-pool.size) 0 = {} := ByteArray.extract_eq_empty_iff.mpr (by simp)
      simp [bound,show j < pool.size + tail.size by omega,zero,
        ByteArray.getElem_append_left bound,ByteArray.extract_append,
        Nat.sub_eq_zero_of_le (Nat.le_of_lt bound),empty]
    | case2 j bound nz ih =>
      rw [StringTable.findNullFrom.eq_def, StringTable.findNullFrom.eq_def (bs := pool ++ tail)]
      simpa [bound,show j < pool.size + tail.size by omega,nz,
        ByteArray.getElem_append_left bound] using ih
    | case3 j outside =>
      rw [StringTable.findNullFrom.eq_def]
      simp [outside]
  unfold StringTable.lookup at read ⊢
  split at read
  · cases read
  · rename_i inside
    change ¬idx ≥ pool.size at inside
    rw [if_neg (by simp; omega)]
    exact step idx read
#print axioms retained_pool_read
end Patchelf.Research.ProductionInsertion
