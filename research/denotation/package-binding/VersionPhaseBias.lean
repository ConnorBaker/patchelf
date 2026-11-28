import Editor.Dynamic
import Batteries.Tactic.OpenPrivate

open private biasByte from Editor.Dynamic

/-- Every byte the ordinary version chooser accepts has the stated value at each
    admitted page-aligned bias, before removal of the requester's high version bit. -/
theorem bindingByte_at_bias (addend byte bias : Nat) (value : UInt8)
    (observed : biasByte addend byte = some value) (small : bias < 2^48)
    (aligned : 4096 ∣ bias) : ((addend+bias)/256^byte).toUInt8 = value := by
  by_cases same : addend/256^byte = (addend+(2^48-1))/256^byte ∨ byte = 0
  · have eq : (addend/256^byte).toUInt8 = value := by
      simpa [biasByte,guard,same,bind,Option.bind,pure] using observed
    rw [← eq]
    rcases same with bound | rfl
    · congr 1
      apply Nat.le_antisymm
      · rw [bound]
        exact Nat.div_le_div_right (by omega)
      · apply Nat.div_le_div_right
        omega
    · simp only [Nat.pow_zero,Nat.div_one]
      have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (show 256 ∣ 4096 by decide) aligned)
      rw [Nat.toUInt8_eq,Nat.toUInt8_eq,← UInt8.ofNat_mod_size, Nat.add_mod]
      simpa only [show 2^8 = 256 by decide,zero,Nat.add_zero,Nat.mod_mod] using
        (UInt8.ofNat_mod_size (x := addend))
  · simp [biasByte,guard,same,bind,Option.bind,pure] at observed
