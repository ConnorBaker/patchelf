import Mathlib.Data.Fin.SuccPred
import Consumer
namespace FinTrial
example (p : Fin (n+1)) (i : Fin n) : Fin.succAbove p i = succAbove p i := rfl

theorem actualMathlibConsumer (old : Patchelf.Elf.ElfFile) (drop : removed<old.sections.size)
    (shape : count=old.sections.size-1) (j : Fin count) :
    old.sections[Fin.cast (by omega : old.sections.size-1+1=old.sections.size)
      (Fin.succAbove (n:=old.sections.size-1) ⟨removed,by omega⟩ ⟨j.val,by omega⟩)] =
    old.sections[original removed old.sections.size count drop shape j] := by
  exact sameSection old drop shape j
#print axioms actualMathlibConsumer
end FinTrial
