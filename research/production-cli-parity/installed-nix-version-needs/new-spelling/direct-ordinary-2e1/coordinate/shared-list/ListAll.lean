import CoordinateComparison
open Patchelf.Elf.ClassView
namespace CoordinateComparison
theorem original_list (rows : Array (Nat × Nat)) (tag : Nat) (role missing : String) :
    before rows tag role missing = dynamicValue rows tag role missing := by
  rw [equal]
  unfold after dynamicValue rowValue
  rw [← Array.toList_filter]
  generalize rows.filter (fun row => row.1 == tag) = hits
  rcases hits with ⟨rs⟩
  rcases rs with _ | ⟨⟨_,_⟩,xs⟩
  · rfl
  · cases xs <;> rfl
end CoordinateComparison
#print axioms CoordinateComparison.original_list
