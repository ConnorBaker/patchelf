import RoleAcquisition
open Patchelf.Elf ClassView
namespace CacheRoles
/-- Execute source resource callbacks, deriving the actual reader's ordered loop. -/
def sourceLoop (step : α → β → Except String (ForInStep β))
    (resource : (x : α) → (state : β) → Except String {next // step x state = .ok (.yield next)})
    (xs : List α) (state : β) : Except String {last // forIn xs state step = .ok last} := do
  match xs with
  | [] => return ⟨state,rfl⟩
  | x::xs =>
    let ⟨next,read⟩ ← resource x state
    let ⟨last,rest⟩ ← sourceLoop step resource xs next
    return ⟨last,by simpa only [List.forIn_cons,read,bind,Except.bind] using rest⟩
end CacheRoles
#print axioms CacheRoles.sourceLoop
