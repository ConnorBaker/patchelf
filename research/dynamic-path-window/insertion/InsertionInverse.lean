import DirectSpecification

namespace ElfDenotation.InsertionInverse
open DirectSpecification RequestedEffects LocalRoles RoleCore

private theorem absentCore (isPath : α → Bool) (v : Option α) (xs : List α)
    (h : (xs.all fun x => !isPath x) = true) :
    pathActionCore isPath (fun x _ => x) v xs = (false,xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [pathActionCore, h.1, ih h.2]

/-- Setting and removing a path restores every ordered entry when the source has no path. -/
theorem remove_insert (mode : PathMode) (path : Text) (xs : List EntryMeaning)
    (absent : (xs.all fun e => !(e.tag == 15 || e.tag == 29)) = true) :
    pathMeaning none (pathMeaning (some (mode,path)) xs) = xs := by
  cases mode <;>
    simp [pathMeaning,pathAction,absentCore _ _ xs absent,PathMode.tag,pathActionCore]
end ElfDenotation.InsertionInverse
