import FactorAction
import Mathlib.Logic.Equiv.Basic

namespace Patchelf.Elf.MappedRequirements
open StoredNeeded

deriving instance ReflBEq, LawfulBEq for ByteArray

theorem rename_eq_equiv_swap (a b : ByteArray) : rename [(a,b),(b,a)] = ⇑(Equiv.swap a b) := by
  funext x
  rw [Equiv.swap_apply_def]
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [rename,List.lookup_cons] <;> grind

theorem value_swap_mathlib (a b : ByteArray) (v : Value) :
    applyRename [(a,b),(b,a)] (applyRename [(a,b),(b,a)] v) = v := by
  rw [applyRename,rename_eq_equiv_swap,← mapNames_comp,
    show (⇑(Equiv.swap a b) ∘ ⇑(Equiv.swap a b)) = id from funext (Equiv.swap_apply_self a b),mapNames_id]

end Patchelf.Elf.MappedRequirements
#print axioms Patchelf.Elf.MappedRequirements.rename_eq_equiv_swap
#print axioms Patchelf.Elf.MappedRequirements.value_swap_mathlib
