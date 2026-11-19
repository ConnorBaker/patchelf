import OwnedSectionSource
set_option experimental.vcgen true
namespace ElfDenotation.UsefulConstruction
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SectionVersions
open NameOnly.RuntimeCore SharedDocument DirectSpecification UsefulSuccess ScheduleAudit
open Std.WP Lean.Order
/-- The SAME selector exposes only provenance absent from its dependent Table. -/
theorem symbol_selection_source (observed : SelectedSymbols.select source image = .ok table) :
    ∃ address, ∃ (index : Fin image.sections.rows.length) (linked : Editor.Selection)
      (extent : Extent source image.programs),
      selector image.dynamic.rows 6 = .ok (some address) ∧
      selector image.dynamic.rows 11 = .ok (some 24) ∧
      (List.finRange image.sections.rows.length).filter (fun i =>
        field image.sections.rows[i] .kind == 11 && field image.sections.rows[i] .address == address) = [index] ∧
      OwnerCatalogue.linkedPool image.sections.rows image.sections.rows[index]
        image.dynamic.pool.address image.dynamic.pool.offset image.dynamic.pool.size = .ok linked ∧
      (field image.sections.rows[index] .entrySize == 24 &&
        field image.sections.rows[index] .fileSize%24 == 0 && 0 < field image.sections.rows[index] .fileSize) = true ∧
      mapExtent source image.programs address (field image.sections.rows[index] .fileSize) = .ok extent ∧
      extent.offset = field image.sections.rows[index] .offset ∧
      (table.sectionIndex,table.poolIndex,table.offset,table.count) =
        (index.val,linked.index,extent.offset,field image.sections.rows[index] .fileSize/24) := by
  revert table
  change ∀ (table : SelectedSymbols.Table source), _
  refine forall_ok (P := True) (E := fun _ => True) ?_ trivial
  vcgen [SelectedSymbols.select]
  simp_all [require,MonadAttach.CanReturn]
  aesop

end ElfDenotation.UsefulConstruction
