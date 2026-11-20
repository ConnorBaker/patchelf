import Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView
private theorem foldCongruent {xs : List α} {f g : β → α → β} (b : β)
    (h : ∀ k i, i ∈ xs → f k i = g k i) : xs.foldl f b = xs.foldl g b := by
  rw [← List.foldl_attach (f := f), ← List.foldl_attach (f := g)]
  apply congrArg (fun op => xs.attach.foldl op b)
  funext k i
  exact h k i.val i.property

theorem readAt (fmt : Format) (a b : ByteArray) (pa pb n : Nat)
    (same : ∀ i < n, a[pa+i]? = b[pb+i]?) : fmt.read a pa n = fmt.read b pb n := by
  simp only [Format.read]
  simp
  apply foldCongruent
  intro r i hi
  have lt : i < n := by simpa using hi
  have j : fmt.digit n (n-1-i) < n := by simp only [Format.digit]; split <;> omega
  rw [same _ j]

#print axioms readAt
end Patchelf.Elf.ClassView
