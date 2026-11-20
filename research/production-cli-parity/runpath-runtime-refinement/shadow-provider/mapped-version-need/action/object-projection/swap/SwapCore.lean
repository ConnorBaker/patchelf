import FactorAction

namespace Patchelf.Elf.MappedRequirements
open StoredNeeded

deriving instance ReflBEq, LawfulBEq for ByteArray

theorem swap_name (a b x : ByteArray) :
    rename [(a,b),(b,a)] x = if x = a then b else if x = b then a else x := by
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [rename,List.lookup_cons] <;> grind

theorem swap_twice (a b : ByteArray) :
    rename [(a,b),(b,a)] ∘ rename [(a,b),(b,a)] = id := by
  funext x
  by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [Function.comp_apply,swap_name]

theorem value_swap_twice (a b : ByteArray) (v : Value) :
    applyRename [(a,b),(b,a)] (applyRename [(a,b),(b,a)] v) = v := by
  rw [applyRename, ← mapNames_comp, swap_twice, mapNames_id]

end Patchelf.Elf.MappedRequirements
