import Patchelf.Elf.MipsRuntime
open Patchelf.Elf ClassView
namespace CacheMode
theorem machine_byte (h : linuxMips32 src = true) : src[18]? ≠ some 62 := by
  simp only [linuxMips32,Bool.and_eq_true,beq_iff_eq] at h
  have machine := h.2
  intro value
  cases order : (src[5]? == some 2) <;> rw [order] at machine
  · change (Format.mk false false).read src 18 2 = 8 at machine
    simp only [Format.read,Std.Legacy.Range.forIn_eq_forIn_range'] at machine
    change (0 * 256 + (src[19]?.getD 0).toNat) * 256 + (src[18]?.getD 0).toNat = 8 at machine
    rw [value] at machine
    change _ * 256 + 62 = 8 at machine
    omega
  · change (Format.mk false true).read src 18 2 = 8 at machine
    simp only [Format.read,Std.Legacy.Range.forIn_eq_forIn_range'] at machine
    change (0 * 256 + (src[18]?.getD 0).toNat) * 256 + (src[19]?.getD 0).toNat = 8 at machine
    rw [value] at machine
    change 62 * 256 + _ = 8 at machine
    omega
end CacheMode
