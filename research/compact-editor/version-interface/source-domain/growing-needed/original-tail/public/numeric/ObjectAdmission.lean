import ObjectFrame
open Editor Header Dynamic Acquisition FileReading
open private Image Image.objectValues Image.dynamicObjects from Editor.Dynamic
open private held from WheelOperands
namespace Wheel

private theorem witnessed {read : Except String α} {x : α} (ok : read = .ok x) :
    ∃ t, (witness read).toOption = some t := by
  subst read
  exact ⟨⟨x,rfl⟩,rfl⟩

theorem objectFrameHeld {src ws old fresh result}
    (admitted : objectFrame src ws old fresh = some result) :
    ∃ t, held src ws (Image.objectValues fresh) = some t ∧ t.val = result.val := by
  let q := Image.objectValues fresh
  have fixed : Fit.Local.permits q.run src ws = true := by
    by_cases yes : Fit.Local.permits q.run src ws = true
    · exact yes
    have no : Fit.Local.permits q.run src ws = false := Bool.eq_false_iff.mpr yes
    dsimp only [q] at no
    simp [objectFrame,verified,no] at admitted
  have original : eval src q = .ok result.val :=
    (Fit.Local.same _ _ _ fixed).symm.trans result.property.2
  have someRead : ∃ t, held src ws q = some t := by
    obtain ⟨w,hw⟩ := witnessed original
    simp [held,hw,verified,fixed]
  obtain ⟨t,ht⟩ := someRead
  exact ⟨t,ht,Except.ok.inj (t.property.1.symm.trans original)⟩

end Wheel
