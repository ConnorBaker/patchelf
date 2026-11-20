import AppendedQueryClear
import PoolRemovalComposition
import RemoveQueryAdmission
import RelocationChoiceEffect
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice
set_option linter.concreteInstances false
variable [QueryPolicy]

theorem appended_removal_of_effect (p : Plan src) (c : Context src)
    (effect : SymbolRunpathChoice.Effect src dst text)
    (idx : Fin (256^8)) (read : readInput dst = .ok (append c.runtime idx))
    (frame : Framed src dst writes) (checked : clear p writes = true)
    (slotMem : (slot c.runtime,16) ∈ writes)
    (physical : CommonRemoval.Plan dst)
    (selected : CommonRemoval.qualify dst = .ok physical)
    (span : physical.writes = [(slot c.runtime,8)]) : RemovalSuccess dst := by
  have input := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  rw [input] at read
  obtain ⟨q,qi,qs,qm,qt,gm,gt⟩ := appended_plan p idx read checked frame
  have small : clear p physical.writes = true := by
    apply clear_subwrites p checked
    rw [span]
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨(slot c.runtime,16),slotMem,Nat.le_refl _,by omega⟩
  have qc : clear q physical.writes = true := by
    rw [plan_clear_data p q qi qs qm qt gm gt]
    exact small
  obtain ⟨others,names,_,present⟩ := effect
  exact remove_of_plans q physical selected present qc

theorem appended_removal (p : Plan src) (c : Context src)
    (result : SymbolRunpathChoice.Result src text)
    (idx : Fin (256^8)) (read : readInput result.target = .ok (append c.runtime idx))
    (frame : Framed src result.target writes) (checked : clear p writes = true)
    (slotMem : (slot c.runtime,16) ∈ writes)
    (physical : CommonRemoval.Plan result.target)
    (selected : CommonRemoval.qualify result.target = .ok physical)
    (span : physical.writes = [(slot c.runtime,8)]) : RemovalSuccess result.target :=
  appended_removal_of_effect p c result.effect idx read frame checked slotMem physical selected span

theorem stored_removal (p : Plan src) (c : Context src)
    (hit : SymbolRunpathChoice.stored c text = .ok result)
    (checked : clear p (storedRanges p) = true) : RemovalSuccess result.target := by
  obtain ⟨physical,selected,span⟩ := AppendedRemoval.stored_result_details c hit
  obtain ⟨idx,fr,read⟩ := stored_framed c hit
  have input := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  apply appended_removal p c result idx read fr _ (by simp [storedWrites]) physical selected span
  simpa only [input,storedRanges,storedWrites] using checked

theorem fresh_removal (p : Plan src) (c : Context src)
    (hit : SymbolRunpathChoice.fresh c text = .ok result)
    (checked : clear p (freshRanges p text) = true) : RemovalSuccess result.target := by
  obtain ⟨physical,selected,span⟩ := AppendedRemoval.fresh_result_details c hit
  obtain ⟨idx,pool,poolRead,fr,read⟩ := fresh_framed c hit
  have input := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  have poolRead' := poolRead
  rw [input] at poolRead'
  have coords := symbols_pool p.input pool p.symbolsRead poolRead'
  have ranges : freshRanges p text = freshWrites p.input pool text := by
    simp only [freshRanges,freshWrites,SingleSourceNewText.textPosition,SingleSourceNewText.poolIndex,
      coords.1,coords.2]
  rw [ranges] at checked
  apply appended_removal p c result idx read fr _ (by simp [freshWrites,storedWrites]) physical selected span
  simpa only [input] using checked

theorem setWith_removal (hit : setWith src text extra = .ok result) : RemovalSuccess result.target := by
  obtain ⟨p,c,h|h⟩ := selected_branch hit
  · exact stored_removal p c h.1 h.2.2
  · exact fresh_removal p c h.1 h.2.2
end ElfDenotation.RelocationNames
