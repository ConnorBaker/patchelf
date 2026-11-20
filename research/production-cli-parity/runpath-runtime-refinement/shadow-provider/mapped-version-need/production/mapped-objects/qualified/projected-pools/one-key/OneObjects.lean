import SourceOne
import PublicObjects

namespace VersionWord.Joint
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements

theorem oneKey_objects (ready : OneKey src old text) (page : Nat) :
    ∃ out, foreignReplaceWithSpelling src [(old,text)] page = .ok out ∧
      observedObjects src = observedObjects out := by
  obtain ⟨r, _, elected, _, all⟩ := ready
  obtain ⟨out, run, checked, _, _⟩ := all page
  exact ⟨out,run,(observed_of_elect elected).trans (objects_of_check checked).symm⟩

end VersionWord.Joint
#print axioms VersionWord.Joint.oneKey_objects
