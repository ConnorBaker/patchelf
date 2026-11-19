import TypedGapInsertion
import ProgramTableMeaning
import RootReadbackLaws
import SourceProgramReadback
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument NameOnly.RuntimeCore
open ScheduleAudit ScheduleMaterialization UsefulConstruction

/-- The actual schema row constructor always realizes a same-cardinality PHT
inside the source table. This is prefix interpretation before later body writes. -/
theorem program_prefix (before : DirectBoundary.Boundary source) (rows : List Program)
    (count : rows.length = before.image.programs.length) :
    ∃ writes, rowDemands source.size before.image.order (program .elf64) before.image.header.phoff.val
        (rows.map (programValuesEquiv .elf64).symm) = .ok writes ∧
      readPrograms (eagerBuffer writes (fun i => source.byte i.val)) before.image.order before.image.header = .ok rows := by
  have header := (source_row_stages before).1
  have fits := ProgramTableMeaning.runtime_table_fits header
  have length := (List.mapM_eq_ok_iff_forall₂.mp before.programsRead).length_eq
  simp only [List.length_range] at length
  obtain ⟨writes,built⟩ := rowDemands_success source.size before.image.order (program .elf64)
    before.image.header.phoff.val (rows.map (programValuesEquiv .elf64).symm) (by
      simpa only [List.length_map,show rowSize (program .elf64) = 56 from rfl,count,length] using fits)
  have metadata := (List.mapM_eq_ok_iff_forall₂.mp built).imp (fun _ _ observed => row_fields observed)
  have disjoint := (rows_separate _ writes metadata).1
  have compatible := disjoint.imp (fun h => disjoint_agree _ _ h)
  refine ⟨writes,built,?_⟩
  apply List.mapM_eq_ok_iff_forall₂.mpr
  apply List.forall₂_iff_get.mpr
  refine ⟨by simpa only [List.length_range] using length.trans count.symm,?_⟩
  intro i hi hj
  simp only [List.get_eq_getElem,List.getElem_range]
  have observed := rowDemands_readback before.image.order (program .elf64) before.image.header.phoff.val
    (rows.map (programValuesEquiv .elf64).symm) writes built writes (fun _ h => h) compatible
    (fun i => source.byte i.val) ⟨i,by simpa using hj⟩
  simp only [List.getElem_map] at observed
  simp only [readProgram,GrowRead.value_bind,observed]
  change Except.ok ((programValuesEquiv .elf64) ((programValuesEquiv .elf64).symm rows[i])) = .ok rows[i]
  rw [Equiv.apply_symm_apply]
end ElfDenotation.TypedGapInsertion
