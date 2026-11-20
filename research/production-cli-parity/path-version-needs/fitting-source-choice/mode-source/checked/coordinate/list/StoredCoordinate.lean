import Patchelf.Elf.StoredRunpathRemoval
open Patchelf.Elf.ClassView
namespace CoordinateReview

theorem storedCoordinate (rows : Array (Nat × Nat)) (tag : Nat) (role missing : String) :
    dynamicValue rows tag role missing =
      (StoredRunpath.uniqueValue rows.toList tag).mapError (fun _ => s!"expected one {role}") := by
  unfold dynamicValue StoredRunpath.uniqueValue
  rw [← Array.toList_filter]
  generalize rows.filter (fun row => row.1 == tag) = xs
  rcases xs with ⟨xs⟩
  rcases xs with _ | ⟨⟨_,_⟩,rest⟩
  · rfl
  · cases rest <;> rfl

theorem retainedCoordinate (rows : Array (Nat × Nat)) (tag : Nat) (role missing : String)
    (a : tag ≠ 15) (b : tag ≠ 29) :
    dynamicValue (rows.filter DynamicRows.retained) tag role missing =
    dynamicValue rows tag role missing := by
  rw [storedCoordinate,storedCoordinate,Array.toList_filter,StoredRunpath.uniqueValue_filter_paths a b]
end CoordinateReview
#print axioms CoordinateReview.retainedCoordinate
