import NoteMemoryView
namespace Patchelf.Elf.ClassView
open DormantFrame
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

theorem readExtract (fmt : Format) (b : ByteArray) (base size off len : Nat) (inside : off + len ≤ size) :
    fmt.read b (base + off) len = fmt.read (b.extract base (base + size)) off len := by
  apply readAt
  intro i hi
  rw [extract_at _ _ _ _ (by omega),Nat.add_assoc]
#print axioms readExtract
end Patchelf.Elf.ClassView
