import First

namespace ElfDenotation.FiniteNeed

theorem first_direct (probe : C → Probe F) (cs : List C) (v : Except F Nat) :
    walk probe cs = reply v ↔ First probe cs (stopping v) := by
  induction cs with
  | nil => cases v <;> simp [walk,reply,First]
  | cons c cs ih =>
    have cons : First probe (c::cs) (stopping v) ↔
        probe c = stopping v ∨ (probe c = .continue ∧ First probe cs (stopping v)) := by
      constructor
      · rintro ⟨(_ | ⟨h,t⟩),x,l,eq,stop,skip⟩
        · cases eq; exact Or.inl stop
        · cases eq; exact Or.inr ⟨skip _ (by simp),t,x,l,rfl,stop,fun a ha => skip _ (by simp [ha])⟩
      · rintro (hc | ⟨hc,p,x,l,eq,stop,skip⟩)
        · exact ⟨[],c,cs,rfl,hc,by simp⟩
        · exact ⟨c::p,x,l,by simp [eq],stop,by simpa using And.intro hc skip⟩
    rw [cons]
    cases h : probe c <;> cases v <;> simp [walk,h,reply,stopping] at ih ⊢ <;> exact ih

end ElfDenotation.FiniteNeed
