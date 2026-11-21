import Patchelf.Elf.OrderedAdd
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded OrderedAdd
namespace TemporaryDependency
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem replace (old name : ByteArray) (xs : List ByteArray) :
    (DependencyEdit.request [] [] [(old,name)]).apply xs =
      xs.map (rename [(old,name)]) := by
  simp [DependencyEdit.apply,DependencyEdit.request,addedDynamicStrings,prependNeededStrings,nameSet,List.filterMap_eq_map']

theorem remove_replace (old name : ByteArray) (xs : List ByteArray) :
    (DependencyEdit.request [] [name] [(old,name)]).apply (name::xs) =
      (xs.filter (fun x => x != name)).map (rename [(old,name)]) := by
  simp [DependencyEdit.apply,DependencyEdit.request,addedDynamicStrings,prependNeededStrings,nameSet]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = name
    · subst x; simpa using ih
    · simp [h,ih]

theorem exact_iff (old name : ByteArray) (xs : List ByteArray) :
    (DependencyEdit.request [] [name] [(old,name)]).apply (name::xs) =
      (DependencyEdit.request [] [] [(old,name)]).apply xs ↔ name ∉ xs := by
  rw [remove_replace,replace]
  constructor
  · intro h
    have lengths := congrArg List.length h
    simp only [List.length_map] at lengths
    have all := List.length_filter_eq_length_iff.mp lengths
    intro member
    have bad := all name member
    simp at bad
  · intro absent
    have eq : xs.filter (fun x => x != name) = xs := by
      apply List.filter_eq_self.mpr
      intro x member
      simp only [bne_iff_ne]
      intro e; subst x; exact absent member
    rw [eq]

/-- Removing only the known temporary head preserves pre-existing occurrences. -/
theorem drop_head (old name : ByteArray) (xs : List ByteArray) :
    (DependencyEdit.request [] [] [(old,name)]).apply ((name::xs).drop 1) =
      (DependencyEdit.request [] [] [(old,name)]).apply xs := rfl

/-- Actual singleton ADD observes the counted request through its first NUL. -/
theorem singleton_add (name : ByteArray) (xs : List ByteArray) :
    (DependencyEdit.request [name] [] []).apply xs =
      ((StringTable.findNullFrom name 0 0).getD name)::xs := by
  simp [DependencyEdit.apply,DependencyEdit.request,addedDynamicStrings,
    prependNeededStrings,nameSet,rename,List.eraseDups_cons]

/-- The NUL-free case needs absence in every original reader, not just the linked reader. -/
theorem counted_exact_iff (old name : ByteArray) (xs : List ByteArray)
    (counted : (StringTable.findNullFrom name 0 0).getD name = name) :
    (DependencyEdit.request [] [name] [(old,name)]).apply
      ((DependencyEdit.request [name] [] []).apply xs) =
        (DependencyEdit.request [] [] [(old,name)]).apply xs ↔ name ∉ xs := by
  rw [singleton_add,counted,exact_iff]

theorem readers_exact_iff (old name : ByteArray) (readers : List (List ByteArray)) :
    (∀ xs ∈ readers,
      (DependencyEdit.request [] [name] [(old,name)]).apply (name::xs) =
      (DependencyEdit.request [] [] [(old,name)]).apply xs) ↔
        ∀ xs ∈ readers, name ∉ xs := by
  simp only [exact_iff]

/-- A mismatched counted spelling is already wrong on an empty original reader. -/
theorem empty_iff (old name temporary : ByteArray) :
    (DependencyEdit.request [] [name] [(old,name)]).apply [temporary] =
      (DependencyEdit.request [] [] [(old,name)]).apply [] ↔ temporary = name := by
  simp [DependencyEdit.apply,DependencyEdit.request,addedDynamicStrings,
    prependNeededStrings,nameSet]

/-- No choice of old/new makes erase-by-name a universally valid temporary-head erasure. -/
theorem not_universal (old name : ByteArray) :
    ¬ ∀ xs, (DependencyEdit.request [] [name] [(old,name)]).apply (name::xs) =
      (DependencyEdit.request [] [] [(old,name)]).apply xs := by
  intro all
  have impossible := (exact_iff old name [name]).mp (all [name])
  simp at impossible
end TemporaryDependency
