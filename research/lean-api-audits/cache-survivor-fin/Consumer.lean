import FinTrial
import ValidityTransfer
open Patchelf Patchelf.Elf
namespace FinTrial
/-- The actual SourceRows local index construction, factored only for comparison. -/
def original (removed size count : Nat) (drop : removed<size) (shape : count=size-1)
    (j : Fin count) : Fin size :=
  ⟨CacheRoles.originalIndex removed j.val, CacheRoles.original_bound drop (by rw [←shape]; exact j.isLt)⟩

def viaFin (removed size count : Nat) (drop : removed<size) (shape : count=size-1)
    (j : Fin count) : Fin size :=
  Fin.cast (by omega : size-1+1=size)
    (succAbove (n:=size-1) ⟨removed,by omega⟩ ⟨j.val,by rw [←shape];exact j.isLt⟩)

theorem sameIndex (j : Fin count) : viaFin removed size count drop shape j =
    original removed size count drop shape j := by
  apply Fin.ext
  exact value _ _

/-- Same actual source section and error-free bounded access, not just equal ordinals. -/
theorem sameSection (old : ElfFile) (drop : removed<old.sections.size)
    (shape : count=old.sections.size-1) (j : Fin count) :
    old.sections[viaFin removed old.sections.size count drop shape j] =
    old.sections[original removed old.sections.size count drop shape j] := by
  simp only [sameIndex]

#print axioms sameSection
end FinTrial
