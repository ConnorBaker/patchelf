import SectionKindSelection
import ProgramFieldGeometry
import SourceWire

namespace ElfDenotation.IsolatedLoad
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDocument UsefulConstruction

/-- Every compiled write originates in the caller's source-derived scalar list. -/
theorem written_field (p : Placement original edited budget)
    (made : makePlacement original edited old width sink budget fields = .ok p)
    (written : u ∈ p.updates) :
    ∃ x ∈ fields, u.atByte = x.1 := by
  unfold makePlacement at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  cases made
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp written
  exact ⟨x.val,x.property,rfl⟩

/-- Actual output section table, with the complete ordered section-kind selector retained. -/
theorem placed_section_kinds (before : DirectBoundary.Boundary src) (w : Program)
    (p : Placement src edited budget)
    (made : makePlacement src edited old width sink budget (offsetFields before.image w sink) = .ok p)
    (tables : SeparateTables before.image) :
    ∃ rows, SectionVersions.readSections (emit before.image.order p) before.image.order
      before.image.header = .ok rows ∧ rows.map (fun r => SectionVersions.field r .kind) =
        before.image.sections.rows.map (fun r => SectionVersions.field r .kind) := by
  obtain ⟨table,_,same⟩ := SharedSectionFormat.decodeOwnedWith_rows (source_row_stages before).2.2
  have count := SectionVersions.Editor.table_row_count table
  rw [← same] at count
  have growth : src.size ≤ (emit before.image.order p).size := by
    change src.size ≤ p.sink+p.width
    have := p.placed
    omega
  have read := table.rowsObserved
  rw [← same] at read
  apply SectionVersions.kinds_of_frame _ _ _ _ _ read growth
  intro i hi j hj
  have inRows : i < before.image.sections.rows.length := count.symm ▸ hi
  have bounded := (source_row_wire src _ _ _ _ (source_section_row before i inRows)).1
  change before.image.header.shoff.val+i*64+64 ≤ src.size at bounded
  apply retained_byte p (by omega)
  intro u hu
  obtain ⟨x,hx,atByte⟩ := written_field p made hu
  have outside := section_kind_frame before.image i inRows tables hx
  rw [atByte]
  omega

end ElfDenotation.IsolatedLoad
