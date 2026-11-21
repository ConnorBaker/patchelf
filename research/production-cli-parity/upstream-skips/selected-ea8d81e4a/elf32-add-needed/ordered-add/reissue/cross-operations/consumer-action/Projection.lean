import Patchelf.Elf.OrderedAdd
import Patchelf.Elf.MixedPathSpelling

open Patchelf Elf ClassView StoredNeeded NeededReplacement OrderedAdd
namespace DependencyProjection

/-- A projection of ordered tagged observations, independently instantiated in each role. -/
def needed {α : Type} (rows : Array (Nat × α)) : List α :=
  rows.toList.filterMap fun (tag,n) => if tag = 1 then some n else none

theorem add (added : List ByteArray) (rows : Array (Nat × ByteArray)) :
    needed (addedDynamicStrings added rows) =
      (DependencyEdit.request added [] []).apply (needed rows) := by
  simp [needed, addedDynamicStrings, prependNeededStrings, DependencyEdit.request,
    DependencyEdit.apply, rename, List.filterMap_append, List.filterMap_map, Function.comp_def]

theorem remove (drop : List ByteArray) (paths : Bool) (rows : Array (Nat × ByteArray)) :
    needed (keptDynamicStrings drop paths rows) =
      (DependencyEdit.request [] drop []).apply (needed rows) := by
  rcases rows with ⟨xs⟩
  induction xs with
  | nil => simp [needed, keptDynamicStrings, DependencyEdit.request, DependencyEdit.apply, addedDynamicStrings, prependNeededStrings, nameSet]
  | cons h xs ih =>
    rcases h with ⟨tag,n⟩
    by_cases t : tag = 1 <;> cases d : drop.contains n <;>
      simp_all [needed, keptDynamicStrings, DependencyEdit.request, DependencyEdit.apply, addedDynamicStrings, prependNeededStrings, nameSet, rename,
        List.filter_cons, List.filterMap_filterMap] <;> split <;> simp_all

theorem replace (ps : List Names) (rows : Array (Nat × Option ByteArray)) :
    needed (renameProviderRefs ps rows) = (needed rows).map (Option.map (rename ps)) := by
  rcases rows with ⟨xs⟩
  induction xs with
  | nil => simp [needed,renameProviderRefs]
  | cons h xs ih =>
    rcases h with ⟨tag,n⟩
    by_cases t : tag = 1 <;> simp_all [needed, renameProviderRefs]

/-- The NEEDED projection forgets the position of other string consumers. -/
example (n p : ByteArray) :
    needed #[(1,n),(29,p)] = needed #[(29,p),(1,n)] ∧
      #[(1,n),(29,p)] ≠ #[(29,p),(1,n)] := by
  constructor
  · simp [needed]
  · intro h
    have := congrArg (fun xs : Array (Nat × ByteArray) => xs[0]?.map Prod.fst) h
    change some (1 : Nat) = some 29 at this
    contradiction

end DependencyProjection
