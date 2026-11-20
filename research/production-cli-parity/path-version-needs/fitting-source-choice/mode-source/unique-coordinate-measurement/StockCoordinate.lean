import CoordinateComparison
import Patchelf.Elf.StoredRunpathReader
open Patchelf.Elf.ClassView
namespace CoordinateReview
theorem listCoordinate (rows : Array (Nat × Nat)) (tag : Nat) (role missing : String) :
    CoordinateComparison.after rows tag role missing =
      (StoredRunpath.uniqueValue rows.toList tag).mapError (fun _ => s!"expected one {role}") := by
  unfold CoordinateComparison.after StoredRunpath.uniqueValue
  rw [← Array.toList_filter]
  generalize rows.filter (fun row => row.1 == tag) = xs
  rcases xs with ⟨xs⟩
  cases xs with
  | nil => rfl
  | cons a rest =>
    rcases a with ⟨k,v⟩
    cases rest with
    | nil => rfl
    | cons b bs => rfl
theorem miss_irrelevant (rows : Array (Nat × Nat)) (tag : Nat) (role m₁ m₂ : String) :
    CoordinateComparison.before rows tag role m₁ = CoordinateComparison.before rows tag role m₂ := by
  rw [CoordinateComparison.equal, CoordinateComparison.equal]
  rfl
theorem old_not_sentinel (rows : Array (Nat × Nat)) (tag : Nat) (role missing : String)
    (h : missing ≠ s!"expected one {role}") :
    CoordinateComparison.before rows tag role missing ≠ .error missing := by
  rw [CoordinateComparison.equal,listCoordinate]
  cases StoredRunpath.uniqueValue rows.toList tag <;> simp_all [Except.mapError, ne_comm]
#print axioms listCoordinate
#print axioms old_not_sentinel
end CoordinateReview
