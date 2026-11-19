import GNURoleQuery
namespace ElfDenotation.GNURoleQuery
/-- Full actual lookup results/errors are retained without assuming that the
source table meets the optional complete-GNU success validator. -/
theorem retained_queries (same : old = fresh) (rolesSame : oldRoles = freshRoles) :
    Agreement old fresh oldRoles freshRoles := by
  cases same
  cases rolesSame
  intro predicate text
  exact ⟨rfl,rfl⟩

theorem roles_of_sections (old fresh : SharedDocument.Image)
    (rows : old.sections.rows = fresh.sections.rows)
    (names : old.sections.names = fresh.sections.names) : roles old = roles fresh := by
  funext index
  simp only [roles,rows,names]
end ElfDenotation.GNURoleQuery
