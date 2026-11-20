import FirstChooser
open Patchelf Patchelf.Elf ClassView
namespace OrdinaryFitting
open StoredRunpath
/-- Seeing an existing path rules out both pathless stored insertion arms. -/
theorem populated (v : View) (r : Read) {trace : List Span}
    (source : read b = .ok (r,trace))
    (present : r.rows.any (fun row => row.1 == 15 || row.1 == 29) = true)
    (bad : capacityPlan b = .error why) :
    setWithCapacity v b text = .error why := by
  have blocked : StoredRunpath.prepare v b text = .error "expected an absent path" := by
    unfold StoredRunpath.prepare
    rw [source]
    simp [present,need,bind,Except.bind]
  unfold setWithCapacity StoredRunpath.set
  rw [blocked]
  simp [capacitySource,bad,bind,Except.bind]
#print axioms populated
end OrdinaryFitting
