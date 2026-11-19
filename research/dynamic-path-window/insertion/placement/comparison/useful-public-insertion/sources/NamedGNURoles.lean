import NamedHashResources
import NamedSectionTable
import GNURetainedView
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NamedSectionTable

private theorem roles_placed (old fresh : Image)
    (rows : fresh.sections.rows = placedRows old.sections.rows di pi d p)
    (names : fresh.sections.names = old.sections.names) (nd : index ≠ di) (np : index ≠ pi) :
    GNURoleQuery.roles fresh index = GNURoleQuery.roles old index := by
  have same : (placedRows old.sections.rows di pi d p)[index]? = old.sections.rows[index]? := by
    by_cases h : index < old.sections.rows.length
    · rw [get_placedRows _ _ h]
      simp [placedRow,nd,np,h]
    · have size : (placedRows old.sections.rows di pi d p).length = old.sections.rows.length := by simp [placedRows]
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  simp only [GNURoleQuery.roles,rows,names,same]

theorem named_gnu_view (before : DirectBoundary.Boundary source) (profile : HashRoleStable before)
    (image : Image)
    (rows : image.sections.rows = placedRows before.image.sections.rows
      before.image.layout.binding.index (SectionVersions.field before.image.layout.sectionRow .link) d p)
    (names : image.sections.names = before.image.sections.names)
    (old : {view : GNURoleQuery.View // GNURoleQuery.Answers before.hash (GNURoleQuery.roles before.image) view})
    (observed : GNURoleQuery.observe before.hash (GNURoleQuery.roles before.image) = .ok old) :
    ∃ fresh, GNURoleQuery.observe before.hash (GNURoleQuery.roles image) = .ok fresh ∧ fresh.val = old.val := by
  apply GNURoleQuery.observe_roles before.hash _ _ _ old observed
  intro symbol member
  have ord := before.hashCapture.order_eq
  exact roles_placed before.image image rows names (by simpa only [DirectBoundary.Boundary.hash,ord] using (profile symbol member).1) (by simpa only [DirectBoundary.Boundary.hash,ord] using (profile symbol member).2)
end ElfDenotation.TypedGapInsertion
