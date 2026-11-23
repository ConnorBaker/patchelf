import Editor.Header
namespace Editor.Header

def prefixMapping (old new : Array Entry) (δ floor : Nat) :
  Option (PLift (∀ q, 0 < q → q ∣ δ → ∀ va, floor ≤ va → ∀ flags pos len,
    filePagesWith new q flags (pos+δ) va len = filePagesWith old q flags pos va len)) := do
  if sizes : old.size = new.size then
    let a := fun i : Fin old.size => old[i]
    let b := fun i : Fin old.size => new[i.val]'(sizes ▸ i.isLt)
    letI (i : Fin old.size) : Decidable (Translates δ floor (a i) (b i)) := by unfold Translates; infer_instance
    if rows : ∀ i, Translates δ floor (a i) (b i) then return ⟨by
      intro q hp per va above flags pos len
      have law := filePagesWith_translate (Array.finRange old.size) a b rows hp per above flags pos len
      have h₁ : (Array.finRange old.size).map a = old := by ext i h k <;> simp [Array.finRange,a]
      have h₂ : (Array.finRange old.size).map b = new := by ext i h k <;> simp [Array.finRange,b,sizes]
      rwa [h₁,h₂] at law⟩
    else none
  else none

end Editor.Header
