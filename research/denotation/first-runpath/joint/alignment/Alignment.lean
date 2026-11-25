import Init.Data.Nat.Gcd
import Init.Data.Nat.Dvd

/-- When the old base satisfies its declared alignment, the new base retains exactly the
    divisors of that alignment which divide the width of the prepended cell. -/
theorem prepend_alignment {advertised oldBase width k : Nat}
    (aligned : advertised ∣ oldBase) (room : width ≤ oldBase) :
    k ∣ advertised.gcd (oldBase - width) ↔ k ∣ advertised ∧ k ∣ width := by
  rw [Nat.dvd_gcd_iff]
  exact and_congr_right fun hk => Nat.dvd_sub_iff_right room (Nat.dvd_trans hk aligned)
