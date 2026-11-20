import PlanName
open Patchelf.Elf ClassView
namespace VersionSupport.PlanName
/-- A single original path edit cannot change the ordered full numeric values of
any projection whose predicate ignores both path tags. -/
theorem numeric (pred : Nat × Nat → Bool)
    (ignore : ∀ t i, pathTag t = true → pred (t,i) = false)
    (a : pathTag left = true) (b : pathTag right = true) :
    (rows pre post left old).filter pred = (rows pre post right newIndex).filter pred := by
  apply Array.toList_inj.mp
  simp [rows,List.filter_append,ignore _ _ a,ignore _ _ b]

theorem pathFrames (a : pathTag left = true) (b : pathTag right = true) :
    let f := fun (rs : Array (Nat × Nat)) =>
      (rs.filter (·.1 == 0x6ffffffe), rs.filter (fun r => !pathTag r.1),
       rs.filter (fun r => r.1 == 6 || r.1 == 0x6ffffff0),rs.filter (·.1 == 0x6ffffffc))
    f (rows pre post left old) = f (rows pre post right newIndex) := by
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals apply numeric _ _ a b
  all_goals intro t i path; rcases isPath path with rfl|rfl <;> rfl
end VersionSupport.PlanName
#print axioms VersionSupport.PlanName.pathFrames
