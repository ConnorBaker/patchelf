import Patchelf.Elf.ClassView
import Mathlib.Data.List.Basic
namespace Patchelf.Elf.ClassView
theorem readAt (fmt : Format) (a b : ByteArray) (pa pb n : Nat)
    (same : ∀ i < n, a[pa+i]? = b[pb+i]?) : fmt.read a pa n = fmt.read b pb n := by
  simp only [Format.read]
  simp
  apply List.foldl_ext
  intro r i hi
  have lt : i < n := by simpa using hi
  have j : fmt.digit n (n-1-i) < n := by simp only [Format.digit]; split <;> omega
  rw [same _ j]
#print axioms readAt
end Patchelf.Elf.ClassView
