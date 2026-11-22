import PriorBodies
open Patchelf Elf ClassView MappedPathSet CLI
namespace SharedRole
private theorem forM_yield (xs : List α) (step : α → Except String PUnit) :
    xs.forM step = forIn xs () (fun x _ => do step x; pure (.yield ())) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    change (step x >>= fun _ => xs.forM step) = _
    cases h : step x with
    | error e => rfl
    | ok u => exact ih
theorem sameForce (b : ByteArray) (s : PathNameSource) :
    definedPoolReads b s=priorDefinedPoolReads b s := by
  unfold definedPoolReads priorDefinedPoolReads
  simp only [forM_yield,DefinitionArea.checkRole,bind_assoc,pure_bind]
end SharedRole
