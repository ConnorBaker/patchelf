import Patchelf.Elf.StoredRunpathRemoval
open Patchelf.Elf.ClassView
namespace CoordinateReview

theorem same (rows : Array (Nat × Nat)) (tag : Nat) (role missing : String) :
    dynamicValue rows tag role missing =
      (StoredRunpath.uniqueValue rows.toList tag).mapError (fun _ => s!"expected one {role}") := by
  unfold dynamicValue StoredRunpath.uniqueValue rowValue
  generalize rows.toList.filter (fun r => r.1 == tag) = xs
  rcases xs with _ | ⟨_,xs⟩
  · rfl
  · cases xs <;> rfl

theorem retained (rows : Array (Nat × Nat)) (tag : Nat) (role missing : String)
    (a : tag ≠ 15) (b : tag ≠ 29) :
    dynamicValue (rows.filter DynamicRows.retained) tag role missing = dynamicValue rows tag role missing := by
  unfold dynamicValue
  rw [Array.toList_filter]
  apply rowValue_filter
  intro r hr
  simp [DynamicRows.retained,hr,a,b]
end CoordinateReview
#print axioms CoordinateReview.retained
