import CheckedGapInsertion

namespace ElfDenotation.PathOrderProjection
open DirectSpecification RequestedEffects LocalRoles RoleCore

def isPath (e : EntryMeaning) := e.tag == 15 || e.tag == 29

/-- Each list retains order, multiplicity, path mode/text and the source-normalized scalars. -/
def observe (entries : List EntryMeaning) :=
  (entries.filter isPath, entries.filter (fun e => !isPath e))

def pathEntry (mode : PathMode) (text : Text) : EntryMeaning := ⟨mode.tag, some text, 0⟩

/-- The current ordered specification fixes a concrete front position on a pathless source. -/
theorem prepend_on_pathless (mode : PathMode) (text : Text) (xs : List EntryMeaning)
    (absent : ∀ e ∈ xs, isPath e = false) :
    pathMeaning (some (mode,text)) xs = pathEntry mode text :: xs := by
  have core : pathActionCore isPath (fun e _ => e) (some (pathEntry mode text)) xs = (false,xs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [pathActionCore, absent x (by simp), ih (fun y hy => absent y (by simp [hy]))]
  change pathAction isPath (fun e _ => e) (some (pathEntry mode text)) xs = _
  unfold pathAction
  rw [core]
  rfl

/-- Restoring the sole path in any original position answers the same two questions. -/
theorem restore_position (mode : PathMode) (text : Text) (left right : List EntryMeaning)
    (absent : ∀ e ∈ left ++ right, isPath e = false) :
    observe (pathMeaning (some (mode,text)) (left ++ right)) =
      observe (left ++ pathEntry mode text :: right) := by
  rw [prepend_on_pathless mode text _ absent]
  have empty : left.filter isPath = [] := List.filter_eq_nil_iff.mpr fun e he =>
    by simp [absent e (by simp [he])]
  cases mode <;> simp [observe, List.filter_append, empty, isPath, pathEntry, PathMode.tag]

/-- At the actual public caller, the full ordered Effect entails the position-free answer. -/
theorem checked_projection (effect : CheckedGapInsertion.Effect before after (some (mode,text)) watch)
    (split : CheckedGapInsertion.entries before.image = left ++ right)
    (absent : ∀ e ∈ left ++ right, isPath e = false) :
    observe (CheckedGapInsertion.entries after.image) =
      observe (left ++ pathEntry mode text :: right) := by
  rw [effect.ordered, split, restore_position mode text left right absent]

/-- A Solaris LAZYLOAD flag immediately preceding a NEEDED entry. -/
def hasLazyDependency (xs : List EntryMeaning) : Bool :=
  (xs.zip xs.tail).any fun (a,b) => a.tag == 0x6ffffdfd && a.scalar % 2 == 1 && b.tag == 1

/-- Inserting between a positional flag and its dependency changes its immediate successor. -/
theorem adjacent_flag_distinguishes :
    let flag : EntryMeaning := ⟨0x6ffffdfd,none,1⟩
    let dep : EntryMeaning := ⟨1,some ⟨[65],by decide⟩,0⟩
    let path := pathEntry .runpath ⟨[],by simp⟩
    observe [path,flag,dep] = observe [flag,path,dep] ∧
    hasLazyDependency [path,flag,dep] = true ∧ hasLazyDependency [flag,path,dep] = false := by
  decide

end ElfDenotation.PathOrderProjection
