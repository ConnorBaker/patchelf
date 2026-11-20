import GNURoleQuery
namespace ElfDenotation.GNURoleQuery
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SelectedHash

/-- All symbols are covered, including entries outside the GNU hashed suffix. -/
theorem observe_roles (obs : Observation) (oldRoles newRoles : Roles)
    (stable : ∀ symbol ∈ obs.symbols,
      newRoles (sectionIndex obs.order symbol) = oldRoles (sectionIndex obs.order symbol))
    (old : {view : View // Answers obs oldRoles view})
    (observed : observe obs oldRoles = .ok old) :
    ∃ fresh, observe obs newRoles = .ok fresh ∧ fresh.val = old.val := by
  have symbols : obs.symbols.map (meaning newRoles obs.order) =
      obs.symbols.map (meaning oldRoles obs.order) := by
    apply List.map_congr_left
    intro symbol member
    simp only [meaning,stable symbol member]
  have erased : (observe obs newRoles).map Subtype.val = (observe obs oldRoles).map Subtype.val := by
    unfold observe
    split
    · rfl
    · split
      · simp only [Except.map, symbols]
      · split <;> simp only [Except.map,symbols]
  rw [observed] at erased
  cases freshRead : observe obs newRoles with
  | error e => simp only [freshRead,Except.map] at erased
               cases erased
  | ok fresh =>
    refine ⟨fresh,rfl,?_⟩
    simpa only [freshRead,Except.map,Except.ok.injEq] using erased

/-- The existing all-query certificate follows from exact retained observed roles. -/
theorem agreement_of_roles (obs : Observation) (oldRoles newRoles : Roles)
    (stable : ∀ symbol ∈ obs.symbols,
      newRoles (sectionIndex obs.order symbol) = oldRoles (sectionIndex obs.order symbol))
    (old : {view : View // Answers obs oldRoles view})
    (observed : observe obs oldRoles = .ok old) :
    Agreement obs obs oldRoles newRoles := by
  obtain ⟨fresh,_,same⟩ := observe_roles obs oldRoles newRoles stable old observed
  exact Answers.trans old.property fresh.property same.symm
end ElfDenotation.GNURoleQuery
