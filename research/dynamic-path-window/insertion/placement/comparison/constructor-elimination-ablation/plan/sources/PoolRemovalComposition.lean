import StoredRemovalPlan
import FreshRemovalPlan
import RehomeRemovalDispatch
namespace ElfDenotation.AppendedRemoval
open Growth LocalRoles RoleCore SymbolRunpathChoice
open SingleSourceNewText

theorem current_plan (_success : SymbolRunpathChoice.set src text = .ok result) :
    Nonempty (CommonRemoval.Plan result.target) := result.removable

theorem compose (useful : SymbolRunpathChoice.Useful src text) :
    ∃ set, RehomeChoice.set src text = .ok set ∧ ∃ del, StableRemoval.remove set.target = .ok del ∧
      SymbolRunpathChoice.observe del.target = SymbolRunpathChoice.observe src := by
  have ok := SymbolRunpathChoice.accepts_iff.mpr useful
  cases run : SymbolRunpathChoice.set src text with
  | error _ => simp [run,Except.isOk,Except.toBool] at ok
  | ok r =>
    let set : RehomeChoice.Result src text := ⟨r.target,.pool r.policy,r.effect⟩
    exact ⟨set,by simp [RehomeChoice.set,RehomeChoice.setWith,run,set],RehomeRemoval.after_set set (current_plan run)⟩
end ElfDenotation.AppendedRemoval
