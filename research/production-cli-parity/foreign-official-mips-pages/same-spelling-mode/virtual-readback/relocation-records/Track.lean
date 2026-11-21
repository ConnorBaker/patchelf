import Relocations
import TagCoordinates
import ProgramBacking
open Patchelf Elf ClassView StoredNeeded
namespace ModeRelocations
open DirectRelocations
theorem coords (rs : Rows) (mode : tag=15 ∨ tag=29) (k : Nat) (hk : k ∈ tags) :
    coord rs k = coord (rs.map (ModeSource.tagOnly tag)) k := by
  have other : k ≠ 15 ∧ k ≠ 29 := by
    constructor <;> intro z <;> subst k <;> simp [tags] at hk
  have no : pathTag k = false := by simp [pathTag,other.1,other.2]
  unfold coord
  rw [ModeVersions.selected rs mode no]

end ModeRelocations
