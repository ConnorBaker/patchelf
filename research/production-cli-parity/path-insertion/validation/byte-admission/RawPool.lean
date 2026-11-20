import Patchelf.Elf.Ops.ReplacePath

namespace Patchelf.Research.ProductionInsertion
open Elf

theorem raw_appended_path (pool raw : ByteArray) (safe : StringTable.NoNullBytes raw) :
    (StringTable.mk (pool ++ raw.push 0)).lookup pool.size = some raw := by
  have size : (pool ++ raw.push 0).size = pool.size + raw.size + 1 := by
    simp [ByteArray.size_push, Nat.add_assoc]
  unfold StringTable.lookup
  rw [if_neg (by change ¬ (pool ++ raw.push 0).size ≤ pool.size; omega)]
  change StringTable.findNullFrom (pool ++ raw.push 0) pool.size pool.size = some raw
  rw [StringTable.findNullFrom_of_runway _ _ (pool.size + raw.size) ?_ ?_ _ (by omega) (by omega)]
  · congr 1
    rw [ByteArray.extract_append]
    rw [ByteArray.extract_eq_empty_iff.mpr (Nat.min_le_right ..), ByteArray.empty_append]
    have push : raw.push 0 = raw ++ ⟨#[0]⟩ := ByteArray.ext (by simp only [ByteArray.data_push, ByteArray.data_append, Array.push_eq_append])
    simp only [Nat.sub_self, Nat.add_sub_cancel_left,push]
    exact ByteArray.extract_append_eq_left rfl
  · refine ⟨by omega, ?_⟩
    rw [ByteArray.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    exact Array.getElem_push_eq
  · intro j lo hi
    refine ⟨by omega, ?_⟩
    rw [ByteArray.getElem_append_right lo]
    have bound : j - pool.size < raw.size := by omega
    change (raw.data.push 0)[j - pool.size]'(by simpa only [Array.size_push, Nat.lt_succ_iff] using (Nat.le_of_lt bound)) ≠ 0
    rw [Array.getElem_push_lt bound]
    exact safe ⟨_,bound⟩

theorem raw_append_size (st : StringTable) (raw : ByteArray) :
    (st.appendPathBytes raw).toTable.bytes.size = st.bytes.size + raw.size + 1 := by
  simp [StringTable.appendPathBytes,ByteArray.size_push]

theorem raw_append_wellFormed (st : StringTable) (raw : ByteArray) :
    (st.appendPathBytes raw).toTable.WellFormed := (st.appendPathBytes raw).wf

end Patchelf.Research.ProductionInsertion
