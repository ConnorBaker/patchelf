import RemoveQueryAdmission
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore RuntimeSymbolBindings TypedRelocations
set_option linter.concreteInstances false
variable [QueryPolicy]

theorem plan_of_observation (read : observe src = .ok value) : Nonempty (Plan src) := by
  unfold observe at read
  cases h : RuntimeRoles.capture src with
  | error e => simp [h,Bind.bind,Except.bind] at read
  | ok roles =>
    by_cases prof : supported roles.entries = true
    · cases hi : readInput src with
      | error e => simp [h,prof,hi,require,Bind.bind,Except.bind,Pure.pure,Except.pure] at read
      | ok input =>
        cases hs : symbols src input with
        | error e => simp [h,prof,hi,hs,require,Bind.bind,Except.bind,Pure.pure,Except.pure] at read
        | ok sym =>
          cases hm : readDemands src input sym (mainRows roles) with
          | error e => simp [h,prof,hi,hs,hm,require,Bind.bind,Except.bind,Pure.pure,Except.pure] at read
          | ok main =>
            cases hp : readDemands src input sym (pltRows roles) with
            | error e => simp [h,prof,hi,hs,hm,hp,require,Bind.bind,Except.bind,Pure.pure,Except.pure] at read
            | ok plt => exact ⟨⟨roles,input,sym,main,plt,prof,hi,hs,hm,hp⟩⟩
    · simp [h,prof,require,Bind.bind,Except.bind] at read

theorem admits_present (p : Plan src) (physical : CommonRemoval.Plan src)
    (view : SymbolRunpathChoice.observe src = .ok ((path::ps,rest),declaredNames))
    (clearance : ∀ chosen : CommonRemoval.Plan src, clear p chosen.writes = true) :
    ∃ evidence, qualifyRemove src = .ok evidence := by
  obtain ⟨chosen,ok⟩ := CommonRemoval.qualify_of_plan physical
  simp only [qualifyRemove,prepare_plan p,Bind.bind,Except.bind,SharedLoadGeometry.attach_ok _ view,
    SharedLoadGeometry.attach_ok _ ok,clearance chosen,↓reduceDIte,Pure.pure,Except.pure]
  exact ⟨⟨remove_of_plans p chosen ok view (clearance chosen)⟩,trivial⟩
end ElfDenotation.RelocationNames
