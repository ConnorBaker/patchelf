import Patchelf.Elf.Basic
namespace Patchelf.Elf.StringTable

/-- The byte scan and core's first-index projection have the same visible prefix. -/
theorem getD_eq_findIdx (raw : ByteArray) :
    (findNullFrom raw 0 0).getD raw = raw.extract 0 (raw.data.findIdx (· == 0)) := by
  let z := raw.data.findIdx (· == 0)
  have cap : z ≤ raw.size := Array.findIdx_le_size
  have prior (i : Nat) (hi : i < z) : raw[i]'(by omega) ≠ 0 := by
    simpa using (Array.not_of_lt_findIdx hi)
  by_cases h : z < raw.size
  · have zero : raw[z] = 0 := by simpa using (Array.findIdx_getElem (w := h) (p := (· == 0)))
    rw [findNullFrom_of_runway raw 0 z ⟨h,zero⟩ (fun i _ hi => ⟨by omega,prior i hi⟩) 0 (by omega) (by omega)]
    rfl
  · have full : z = raw.size := by omega
    let rec miss (i : Nat) : findNullFrom raw 0 i = none := by
      rw [findNullFrom.eq_def]
      split
      · rename_i live
        rw [if_neg (prior i (by omega))]
        exact miss (i+1)
      · rfl
    termination_by raw.size-i
    change _ = raw.extract 0 z
    rw [miss, full, ByteArray.extract_zero_size]
    rfl
end Patchelf.Elf.StringTable
