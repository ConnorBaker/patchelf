import ScalarScheduleMeaning
import ProgramTableMeaning
import SourceProgramReadback
import InteriorSupport
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction

/-- Source-computed PHT denotations after the elected scalar action; not requested ELF meaning. -/
def scalarProgramRows (source : Buffer) (order : ByteOrder) (header : HeaderValues .elf64)
    (assignments : List (Nat×Nat)) : List Program :=
  (List.range header.phnum.val).map fun i => programInterpret ⟨.elf64,order⟩
    (fun j => scalarOverlay order assignments source.byte (header.phoff.val+i*56+j.val))

/-- Successful actual PHT interpretation, from a source bound and the scalar schedule equation. -/
theorem scalar_programs_read (source target : Buffer) (order : ByteOrder)
    (header : HeaderValues .elf64) (assignments : List (Nat×Nat))
    (sameSize : target.size = source.size)
    (sourceBound : header.phoff.val+header.phnum.val*56 ≤ source.size)
    (overlay : ∀ i < header.phnum.val, ∀ j : Fin 56,
      target.byte (header.phoff.val+i*56+j.val) =
        scalarOverlay order assignments source.byte (header.phoff.val+i*56+j.val)) :
    readPrograms target order header = .ok (scalarProgramRows source order header assignments) := by
  rw [ProgramTableMeaning.read_table target order header (by omega)]
  apply congrArg Except.ok
  apply List.map_congr_left
  intro i member
  simp only [List.mem_range] at member
  unfold ProgramTableMeaning.row
  exact congrArg (programInterpret ⟨.elf64,order⟩) (funext (overlay i member))


/-- Inverse of the same schema; all row bytes, not only selector bytes. -/
theorem scalar_programs_wire (source : Buffer) (order : ByteOrder) (header : HeaderValues .elf64)
    (assignments : List (Nat×Nat)) (i : Nat) (hi : i < (scalarProgramRows source order header assignments).length)
    (j : Fin 56) :
    (programInterpret ⟨.elf64,order⟩).symm (scalarProgramRows source order header assignments)[i] j =
      scalarOverlay order assignments source.byte (header.phoff.val+i*56+j.val) := by
  simp only [scalarProgramRows,List.getElem_map,List.getElem_range,Equiv.symm_apply_apply]

theorem source_program_count (before : DirectBoundary.Boundary source) :
    before.image.header.phnum.val = before.image.programs.length := by
  have relation := List.mapM_eq_ok_iff_forall₂.mp before.programsRead
  simpa only [List.length_range] using relation.length_eq

/-- The shared constructor's claimed-byte equation implies actual complete PHT decoding.
All source bounds/counts come from the captured source reader. -/
theorem scalar_programs_of_claimed (before : DirectBoundary.Boundary source)
    (sameSize : target.size = source.size)
    (overlay : ∀ point, point < source.size → claimedFileByte before.image point →
      target.byte point = scalarOverlay before.image.order assignments source.byte point) :
    readPrograms target before.image.order before.image.header =
      .ok (scalarProgramRows source before.image.order before.image.header assignments) := by
  have sourceBound := ProgramTableMeaning.runtime_table_fits (source_row_stages before).1
  apply scalar_programs_read source target before.image.order before.image.header assignments sameSize sourceBound
  intro i hi j
  have jBound := j.isLt
  have scaled := Nat.mul_le_mul_right 56 (show i+1 ≤ before.image.header.phnum.val by omega)
  simp only [Nat.add_mul,Nat.one_mul] at scaled
  apply overlay _ (by omega)
  apply Or.inr ∘ Or.inl
  rw [← source_program_count before]
  exact ⟨by omega,by omega⟩

end ElfDenotation.GapInsertion
