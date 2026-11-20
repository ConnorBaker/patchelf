import AppendedRemovalAdmission
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice
set_option linter.concreteInstances false
variable [QueryPolicy]

theorem appended_geometry (p : Plan src) (idx : Fin (256^8))
    (targetInput : readInput dst = .ok (append p.input idx))
    (checked : clear p writes = true) (frame : Framed src dst writes) : geometry dst=geometry src := by
  obtain ⟨q,_,_,_,_,gm,gt⟩ := appended_plan p idx targetInput checked frame
  change roleGeometry q.roles.main=roleGeometry p.roles.main at gm
  change roleGeometry q.roles.plt=roleGeometry p.roles.plt at gt
  simp only [geometry,capture_view p.roles,capture_view q.roles,Bind.bind,Except.bind,Pure.pure,Except.pure,gm,gt]

theorem setWith_geometry (hit : setWith src text extra = .ok result) : geometry result.target=geometry src := by
  obtain ⟨p,c,hs|hf⟩ := selected_branch hit
  all_goals have input := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  · obtain ⟨idx,fr,read⟩ := stored_framed c hs.1
    rw [input] at fr read
    exact appended_geometry p idx read hs.2.2 fr
  · obtain ⟨idx,pool,old,fr,read⟩ := fresh_framed c hf.1
    rw [input] at old fr read
    have coords := symbols_pool p.input pool p.symbolsRead old
    have ranges : freshRanges p text = freshWrites p.input pool text := by
      simp only [freshRanges,freshWrites,SingleSourceNewText.textPosition,SingleSourceNewText.poolIndex,
        coords.1,coords.2]
    rw [←ranges] at fr
    exact appended_geometry p idx read hf.2.2 fr
end ElfDenotation.RelocationNames
