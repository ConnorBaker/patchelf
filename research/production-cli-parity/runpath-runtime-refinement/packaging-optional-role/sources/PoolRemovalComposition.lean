import StoredRemovalPlan
import FreshRemovalPlan
import RehomeRemovalDispatch
namespace ElfDenotation.AppendedRemoval
open Growth LocalRoles RoleCore SymbolRunpathChoice
open SingleSourceNewText

theorem stored_result_details (c : Context src) (hit : SymbolRunpathChoice.stored c text = .ok result) :
    ∃ selected : CommonRemoval.Plan result.target, CommonRemoval.qualify result.target = .ok selected ∧ selected.writes = [(slot c.runtime,8)] := by
  unfold SymbolRunpathChoice.stored at hit
  cases attached : MonadAttach.attach (PoolSlot.prepare src text) with
  | error _ => simp only [attached,Bind.bind,Except.bind] at hit; contradiction
  | ok ap =>
    obtain ⟨p,prepared⟩ := ap
    simp only [attached,Bind.bind,Except.bind] at hit
    split at hit
    · rename_i clear
      simp only [Pure.pure,Except.pure] at hit
      rw [←congrArg SymbolRunpathChoice.Result.target (Except.ok.inj hit)]
      exact stored_plan_details c p clear
    · contradiction

theorem fresh_result_details (c : Context src) (hit : SymbolRunpathChoice.fresh c text = .ok result) :
    ∃ selected : CommonRemoval.Plan result.target, CommonRemoval.qualify result.target = .ok selected ∧ selected.writes = [(slot c.runtime,8)] := by
  unfold SymbolRunpathChoice.fresh at hit
  cases attached : MonadAttach.attach (SingleSourceNewText.run src text) with
  | error _ => simp only [attached,Bind.bind,Except.bind] at hit; contradiction
  | ok ax =>
    obtain ⟨x,ran⟩ := ax
    simp only [attached,Bind.bind,Except.bind] at hit
    split at hit
    · rename_i clear
      simp only [Pure.pure,Except.pure] at hit
      rw [←congrArg SymbolRunpathChoice.Result.target (Except.ok.inj hit)]
      obtain ⟨_,_,_,_,_,_,head,ps,de,sel,g⟩ := x.admitted
      obtain rfl := Except.ok.inj (ran.symm.trans (run_realize head ps de sel g))
      exact fresh_plan_details c head ps de sel g clear
    · contradiction

theorem stored_result (c : Context src) (hit : SymbolRunpathChoice.stored c text = .ok result) :
    Nonempty (CommonRemoval.Plan result.target) := by
  obtain ⟨p,_,_⟩ := stored_result_details c hit
  exact ⟨p⟩

theorem fresh_result (c : Context src) (hit : SymbolRunpathChoice.fresh c text = .ok result) :
    Nonempty (CommonRemoval.Plan result.target) := by
  obtain ⟨p,_,_⟩ := fresh_result_details c hit
  exact ⟨p⟩

theorem current_plan (success : SymbolRunpathChoice.set src text = .ok result) :
    Nonempty (CommonRemoval.Plan result.target) := by
  unfold SymbolRunpathChoice.set at success
  cases cap : capture src with
  | error _ => simp [cap,Bind.bind,Except.bind] at success
  | ok c =>
    simp only [cap,Bind.bind,Except.bind] at success
    cases stored : SymbolRunpathChoice.stored c text with
    | error _ => exact fresh_result c (by simpa only [stored] using success)
    | ok r =>
      simp only [stored,Pure.pure,Except.pure,Except.ok.injEq] at success
      exact success ▸ stored_result c stored

theorem compose (useful : SymbolRunpathChoice.Useful src text) :
    ∃ set, RehomeChoice.set src text = .ok set ∧ ∃ del, StableRemoval.remove set.target = .ok del ∧
      SymbolRunpathChoice.observe del.target = SymbolRunpathChoice.observe src := by
  have ok := SymbolRunpathChoice.accepts_iff.mpr useful
  cases run : SymbolRunpathChoice.set src text with
  | error _ => simp [run,Except.isOk,Except.toBool] at ok
  | ok r =>
    let set : RehomeChoice.Result src text := ⟨r.target,.pool r.policy,r.effect⟩
    exact ⟨set,by simp [RehomeChoice.set,RehomeChoice.setFor,RehomeChoice.setWithFor,run,set],RehomeRemoval.after_set set (current_plan run)⟩
end ElfDenotation.AppendedRemoval
