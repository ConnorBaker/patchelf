import StoredRemovalPlan
namespace ElfDenotation.StoredBaseline
open Growth LocalRoles RoleCore SymbolRunpathChoice

structure Result (src : Buffer) (text : Text) where
  set : SymbolRunpathChoice.Result src text
  removed : StableRemoval.Result set.target
def run (src : Buffer) (text : Text) : Except String (Result src text) := do
  let c ← SymbolRunpathChoice.capture src
  let set ← SymbolRunpathChoice.stored c text
  return ⟨set,← StableRemoval.remove set.target⟩


theorem stored_result (c : Context src) (hit : SymbolRunpathChoice.stored c text = .ok result) :
    Nonempty (CommonRemoval.Plan result.target) := by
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
      exact AppendedRemoval.stored_plan c p clear
    · contradiction

def Useful (src : Buffer) (text : Text) : Prop := ∃ c : Context src, StoredReady c text

theorem run_useful (useful : Useful src text) : ∃ r, run src text=.ok r ∧
    SymbolRunpathChoice.observe r.removed.target=SymbolRunpathChoice.observe src := by
  obtain ⟨c,⟨b,next,got,i,read,room,textRead⟩,clear⟩ := useful
  obtain ⟨p,prepared⟩ := PoolSlot.prepare_success read room i textRead
  have found : ∃ r, SymbolRunpathChoice.stored c text=.ok r := by
    simp only [SymbolRunpathChoice.stored,SharedLoadGeometry.attach_ok _ prepared,
      Bind.bind,Except.bind,clear,↓reduceDIte,Pure.pure,Except.pure]
    exact ⟨_,rfl⟩
  obtain ⟨set,hit⟩ := found
  obtain ⟨plan⟩ := stored_result c hit
  obtain ⟨del,removed,_⟩ := StableRemoval.useful (Or.inr ⟨plan⟩)
  refine ⟨⟨set,del⟩,by simp only [run,capture_source c,hit,removed,Bind.bind,Except.bind,Pure.pure,Except.pure],?_⟩
  obtain ⟨retained,names,before,after⟩ := set.effect
  obtain ⟨observed,read,erase⟩ := del.effect
  have values := Except.ok.inj (after.symm.trans read)
  rw [←values] at erase
  exact erase.trans before.symm
end ElfDenotation.StoredBaseline
