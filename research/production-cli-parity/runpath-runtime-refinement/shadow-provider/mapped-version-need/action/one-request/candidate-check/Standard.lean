import Patchelf.Elf.MappedRequirements
open Patchelf.Elf
def standard (r : Except String α) : Except String {a // r = .ok a} :=
  (MonadAttach.attach (m := ExceptT String Id) (ExceptT.mk r)).run
example (r : Except String α) : standard r = StoredNeeded.marked r := by cases r <;> rfl
namespace Patchelf.Elf.MappedRequirements
def standardRepair (src dst : ByteArray) (g : Goal pairs)
    (next : (bytes : ByteArray) → (verify : Unit → Except String Unit) →
      (verify () = checkGoal (some g) bytes) → Except String α) : Except String α := do
  let result ← prepareRepair src dst g.source pairs
  match standard (checkGoal (some g) result) with
  | .ok ⟨(),h⟩ => next result (fun _ => .ok ()) h.symm
  | .error _ =>
    let fixed ← MappedVersym.restore (g.source.roles.map (·.symbols.table?)) result
    next fixed (fun _ => checkGoal (some g) fixed) rfl

theorem standardRepair_eq (src dst : ByteArray) (g : Goal pairs)
    (next : (bytes : ByteArray) → (verify : Unit → Except String Unit) →
      (verify () = checkGoal (some g) bytes) → Except String α) :
    standardRepair src dst g next = repairWith src dst g next := by
  unfold standardRepair repairWith
  apply congrArg (prepareRepair src dst g.source pairs >>= ·)
  funext bytes
  rw [show standard (checkGoal (some g) bytes) = StoredNeeded.marked (checkGoal (some g) bytes) from
    by generalize checkGoal (some g) bytes = r; cases r <;> rfl]
  rfl

#print axioms standardRepair_eq
end Patchelf.Elf.MappedRequirements
