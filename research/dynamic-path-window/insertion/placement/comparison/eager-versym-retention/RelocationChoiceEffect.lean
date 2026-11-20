import RelocationPlanFrame
import RelocationBranchFrame
import RelocationPoolCoordinates
namespace ElfDenotation.RelocationNames
-- The observation policy is intentionally an implicit module-wide parameter.
set_option linter.concreteInstances false
variable [QueryPolicy]
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice

theorem stored_retains (p : Plan src) (c : Context src)
    (hit : SymbolRunpathChoice.stored c text = .ok result)
    (checked : clear p (storedRanges p) = true) :
    observe result.target = observe src := by
  have same := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  obtain ⟨idx,fr,read⟩ := stored_framed c hit
  rw [same] at fr read
  have reads := plan_frame p idx read checked fr
  exact reads.2.trans reads.1.symm

theorem fresh_retains (p : Plan src) (c : Context src)
    (hit : SymbolRunpathChoice.fresh c text = .ok result)
    (checked : clear p (freshRanges p text) = true) :
    observe result.target = observe src := by
  have same := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  obtain ⟨idx,pool,poolRead,fr,read⟩ := fresh_framed c hit
  rw [same] at fr read poolRead
  have coords := symbols_pool p.input pool p.symbolsRead poolRead
  have ranges : freshRanges p text = freshWrites p.input pool text := by
    simp only [freshRanges,freshWrites,SingleSourceNewText.textPosition,SingleSourceNewText.poolIndex,
      coords.1,coords.2]
  rw [ranges] at checked
  have reads := plan_frame p idx read checked fr
  exact reads.2.trans reads.1.symm

theorem setWith_retains (hit : setWith src text extra = .ok result) :
    observe result.target = observe src := by
  obtain ⟨p,c,h|h⟩ := selected_branch hit
  · exact stored_retains p c h.1 h.2.2
  · exact fresh_retains p c h.1 h.2.2

theorem set_retains (hit : RelocationNames.set src text = .ok result) :
    observe result.target = observe src := setWith_retains hit
end ElfDenotation.RelocationNames
