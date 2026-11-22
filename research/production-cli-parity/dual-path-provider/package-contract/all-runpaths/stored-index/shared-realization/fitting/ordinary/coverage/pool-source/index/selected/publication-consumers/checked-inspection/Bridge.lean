import Once
import Attach
open Patchelf Patchelf.Elf ClassView MappedPathSet
namespace InspectOnce

private theorem electedAs (src s t text force b empty) :
    Certified.elected src s t text force b empty = checkElected src s t text force b empty := by
  simp only [Certified.elected,Certified.accepted,checkElected,bind_assoc]

theorem sameRights (src s t text force b empty) :
    checkElected src s t text force b empty = .ok b ↔ Certified.accepted src s t text force b empty = .ok () := by
  rw [← electedAs]
  unfold Certified.elected
  cases h : Certified.accepted src s t text force b empty with
  | error _ => simp [bind,Except.bind]
  | ok u => cases u; exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem observed (x : Checked src s text force empty) : ∃ t, pathNameSource x.val = .ok (some t) ∧
    Certified.accepted src s t text force x.val empty = .ok () := by
  obtain ⟨t,r,k⟩ := x.property
  exact ⟨t,r,(sameRights ..).mp k⟩

#print axioms sameRights
#print axioms observed
end InspectOnce
