import Editor.Header
import Mathlib.Data.Nat.Digits.Lemmas
open Editor.Header

theorem as_digits (ds : List UInt8) : digitValue ds = Nat.ofDigits 256 (ds.map UInt8.toNat) := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    change x.toNat + 256 * digitValue xs = x.toNat + 256 * Nat.ofDigits 256 (xs.map UInt8.toNat)
    rw [ih]

theorem fixed_digits (w n : Nat) :
    (octets w n).map UInt8.toNat = Nat.digitsAppend 256 w (n % 256^w) := by
  rw [← digitValue_octets, as_digits]
  symm
  apply (Nat.setInvOn_digitsAppend_ofDigits (b := 256) (by decide) w).1
  constructor
  · simp [octets_length]
  · intro x hx
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    exact d.toNat_lt

theorem reencode_octets (ds : List UInt8) :
    (octets ds.length (digitValue ds)).map UInt8.toNat = ds.map UInt8.toNat := by
  rw [fixed_digits,as_digits]
  have hx : ∀ x ∈ ds.map UInt8.toNat, x < 256 := by
    intro x hx
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    exact d.toNat_lt
  rw [Nat.mod_eq_of_lt (by simpa using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 256) hx)]
  exact (Nat.setInvOn_digitsAppend_ofDigits (b := 256) (by decide) ds.length).1 ⟨by simp,hx⟩
