import Mathlib.Logic.Equiv.Fin.Basic
import MathlibTrial
namespace FinTrial
example (p : Fin (n+1)) (i : Fin n) : (finSuccAboveEquiv p i).val = p.succAbove i := rfl
example (p : Fin (n+1)) (i : Fin n) : (finSuccAboveEquiv p).symm (finSuccAboveEquiv p i) = i :=
  (finSuccAboveEquiv p).symm_apply_apply i
end FinTrial
#eval ((finSuccAboveEquiv (1 : Fin 3)) (1 : Fin 2)).val.val
#eval ((finSuccAboveEquiv (1 : Fin 3)).symm ⟨(2 : Fin 3),by decide⟩).val
