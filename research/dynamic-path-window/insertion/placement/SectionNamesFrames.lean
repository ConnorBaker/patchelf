import SectionNamesTransport
import SectionWholeRow
namespace ElfDenotation.SectionNamesTransport
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles RoleCore
open SectionVersions UsefulConstruction

/-- Actual SHT/name reads from file-byte frames alone: no target parser premise.
The actual writer must derive these frames from its source-owned write support. -/
theorem readNames_of_frames (before : DirectBoundary.Boundary source) (pool : Section)
    (sourceAt : before.image.sections.rows[before.image.header.shstrndx.val]? = some pool)
    (growth : source.size ≤ target.size)
    (fields : ∀ i < before.image.sections.rows.length, ∀ j : Fin 64,
      (j.val < 16 ∨ 40 ≤ j.val) →
      target.byte (before.image.header.shoff.val+i*64+j.val) =
        source.byte (before.image.header.shoff.val+i*64+j.val))
    (poolRow : ∀ j : Fin 64,
      target.byte (before.image.header.shoff.val+before.image.header.shstrndx.val*64+j.val) =
        source.byte (before.image.header.shoff.val+before.image.header.shstrndx.val*64+j.val))
    (poolBytes : ∀ i : Fin (field pool .fileSize),
      target.byte (field pool .offset+i.val) = source.byte (field pool .offset+i.val)) :
    ∃ rows, readSections target before.image.order before.image.header = .ok rows ∧
      readNames target rows before.image.header.shstrndx.val = .ok (pool,before.image.sections.names) ∧
      rows.length = before.image.sections.rows.length := by
  obtain ⟨table,_,sameRows,sameNames⟩ := source_table before
  obtain ⟨rows,observed,count,columns⟩ := SectionRetainedFields.table before growth fields
  have selected := SectionWholeRow.unchanged_row before growth observed sourceAt poolRow
  have oldSelected : table.rows[before.image.header.shstrndx.val]? = some pool := by
    simpa only [sameRows] using sourceAt
  have poolEq : pool = table.namesPool := Option.some.inj
    (oldSelected.symm.trans (Editor.table_names_pool table).1)
  have names : ∀ i (hi : i < rows.length) (hj : i < table.rows.length),
      field rows[i] .name = field table.rows[i] .name := by
    intro i hi hj
    have col := columns i (by simpa only [sameRows] using hj) hi
    have same := congrArg Fin.val (col.1 (by decide))
    simpa [field,Schema.lookup,sectionTable,sameRows] using same.symm
  have decoded := readNames_transport table target rows pool growth
    (by simpa only [sameRows] using count) names selected
    (by rw [poolEq]) (by rw [poolEq]) (by rw [poolEq])
    (by rw [poolEq] at poolBytes; exact poolBytes)
  exact ⟨rows,observed,by simpa only [sameNames] using decoded,count⟩
end ElfDenotation.SectionNamesTransport
