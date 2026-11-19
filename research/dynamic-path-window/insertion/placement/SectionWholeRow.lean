import SectionTableFrame
namespace ElfDenotation.SectionWholeRow
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore UsefulConstruction SectionTableFrame
/-- A stationary selected row is recovered from the actual complete table reader. -/
theorem unchanged_row (before : DirectBoundary.Boundary source) (growth : source.size ≤ target.size)
    (observed : SectionVersions.readSections target before.image.order before.image.header = .ok rows)
    (sourceAt : before.image.sections.rows[index]? = some old)
    (frame : ∀ j : Fin 64, target.byte (before.image.header.shoff.val+index*64+j.val) =
      source.byte (before.image.header.shoff.val+index*64+j.val)) : rows[index]? = some old := by
  obtain ⟨table,_,sameRows⟩ := SharedSectionFormat.decodeOwnedWith_rows (source_row_stages before).2.2
  have oldRead : SectionVersions.readSections source before.image.order before.image.header =
      .ok before.image.sections.rows := by simpa only [sameRows] using table.rowsObserved
  have count : before.image.sections.rows.length = before.image.header.shnum.val := by
    simpa only [sameRows] using SectionVersions.Editor.table_row_count table
  have inside := (List.getElem?_eq_some_iff.mp sourceAt).1
  have oldEq := (List.getElem?_eq_some_iff.mp sourceAt).2
  have rawRead := source_section_row before index inside
  have fit := (source_row_wire source _ _ _ _ rawRead).1
  change before.image.header.shoff.val+index*64+64 ≤ source.size at fit
  have sourceRow : row source before.image.order (before.image.header.shoff.val+index*64) = old := by
    rw [oldEq] at rawRead
    exact Except.ok.inj ((read_row fit).symm.trans rawRead)
  have targetRow : row target before.image.order (before.image.header.shoff.val+index*64) = old := by
    rw [← sourceRow]
    exact congrArg (Schema.interpret before.image.order (sectionTable .elf64)) (funext frame)
  have interpreted := read_table_of_growth oldRead growth
  rw [observed] at interpreted
  have eq := Except.ok.inj interpreted
  rw [eq]
  simp [show index < before.image.header.shnum.val by omega,targetRow]
end ElfDenotation.SectionWholeRow
