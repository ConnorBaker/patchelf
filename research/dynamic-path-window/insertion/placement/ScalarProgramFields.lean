import Mathlib.Data.Fintype.Fin
import ScalarProgramMeaning
import SectionTableFrame
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction
open WholeRootIntegration.ColumnFrame

/-- Covering writes determine the value; otherwise the original byte does. -/
theorem scalarOverlay_of_compatible
    (writes : ∀ pair ∈ assignments, ∀ i : Fin 8, pair.1+i.val = point →
      (scalar64 order).symm (UInt64.ofNat pair.2) i = value)
    (untouched : (∀ pair ∈ assignments, ¬(pair.1 ≤ point ∧ point < pair.1+8)) → initial point = value) :
    scalarOverlay order assignments initial point = value := by
  induction assignments generalizing initial with
  | nil => exact untouched (by simp)
  | cons pair rest ih =>
    apply ih (fun p member => writes p (by simp [member]))
    intro misses
    dsimp only [scalarPut]
    split
    next hit => exact writes pair (by simp) ⟨point-pair.1,by omega⟩ (by simp; omega)
    next miss => exact untouched (by
      intro p member
      rcases List.mem_cons.mp member with rfl | member
      · exact miss
      · exact misses p member)

/-- A source-evaluable condition on the selected schema columns. -/
def ProgramColumnsCompatible (source : Buffer) (order : ByteOrder) (base : Nat)
    (assignments : List (Nat×Nat)) (allowed : Nat → Bool) (wanted : Program) : Prop :=
  ∀ j : Fin 56, Outside (program .elf64) allowed j.val →
    (∀ pair ∈ assignments, ∀ k : Fin 8, pair.1+k.val = base+j.val →
      (scalar64 order).symm (UInt64.ofNat pair.2) k = (programInterpret ⟨.elf64,order⟩).symm wanted j) ∧
    ((∀ pair ∈ assignments, ¬(pair.1 ≤ base+j.val ∧ base+j.val < pair.1+8)) →
      source.byte (base+j.val) = (programInterpret ⟨.elf64,order⟩).symm wanted j)

instance programColumnsCompatibleDecidable (source : Buffer) (order : ByteOrder) (base : Nat)
    (assignments : List (Nat×Nat)) (allowed : Nat → Bool) (wanted : Program) :
    Decidable (ProgramColumnsCompatible source order base assignments allowed wanted) := by
  let rec outside (schema : Schema) (allowed : Nat → Bool) (i : Nat) : Decidable (Outside schema allowed i) := by
    cases schema with
    | nil => exact isTrue trivial
    | cons field rest =>
      letI := outside rest (fun k => allowed (k+1)) (i-field.2)
      change Decidable ((i < field.2 → allowed 0 = false) ∧
        (field.2 ≤ i → Outside rest (fun k => allowed (k+1)) (i-field.2)))
      infer_instance
  unfold ProgramColumnsCompatible
  refine @Nat.decidableForallFin 56 _ ?_
  intro j
  letI : Decidable (Outside (program .elf64) allowed j.val) := outside (program .elf64) allowed j.val
  infer_instance

theorem scalar_program_fields (source : Buffer) (order : ByteOrder) (header : HeaderValues .elf64)
    (assignments : List (Nat×Nat)) (i : Nat) (hi : i < header.phnum.val)
    (allowed : Nat → Bool) (wanted : Program)
    (compatible : ProgramColumnsCompatible source order (header.phoff.val+i*56) assignments allowed wanted) :
    Agree (program .elf64) allowed ((programValuesEquiv .elf64).symm wanted)
      ((programValuesEquiv .elf64).symm ((scalarProgramRows source order header assignments).get
        ⟨i,by simpa only [scalarProgramRows,List.length_map,List.length_range] using hi⟩)) := by
  have fields := SectionTableFrame.interpret_frame order (program .elf64) allowed
    ((programInterpret ⟨.elf64,order⟩).symm wanted)
    (fun j => scalarOverlay order assignments source.byte (header.phoff.val+i*56+j.val))
    (fun j outside => scalarOverlay_of_compatible (compatible j outside).1 (compatible j outside).2)
  simpa only [List.get_eq_getElem,scalarProgramRows,List.getElem_map,List.getElem_range,programInterpret,
    Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using fields

/-- Mapping observes LOAD coordinates; decoding may additionally observe memory size. -/
def loadColumns (memory load : Bool) (column : Nat) : Bool :=
  !(column == 0 || load && (column == 2 || column == 3 || column == 5 || memory && column == 6))

private theorem load_fields (old wanted actual : Program) (memory : Bool)
    (kind : wanted.kind = old.kind)
    (fields : Agree (program .elf64) (loadColumns memory (old.kind.val == 1))
      ((programValuesEquiv .elf64).symm wanted) ((programValuesEquiv .elf64).symm actual)) :
    actual.kind = old.kind ∧ (old.kind.val = 1 → actual.address = wanted.address ∧
      actual.offset = wanted.offset ∧ actual.fileSize = wanted.fileSize ∧
      (memory = true → actual.memorySize = wanted.memorySize)) := by
  refine ⟨(fields.1 (by simp [loadColumns])).symm.trans kind,?_⟩
  intro load
  exact ⟨(fields.2.2.2.1 (by simp [loadColumns,load])).symm,
    (fields.2.2.1 (by simp [loadColumns,load])).symm,
    (fields.2.2.2.2.2.1 (by simp [loadColumns,load])).symm,
    fun mem => (fields.2.2.2.2.2.2.1 (by simp [loadColumns,load,mem])).symm⟩

theorem scalar_programs_load_fields (before : DirectBoundary.Boundary source)
    (assignments : List (Nat×Nat)) (wanted : Program × Nat → Program) (memory : Bool)
    (kinds : ∀ item ∈ before.image.programs.zipIdx, (wanted item).kind = item.1.kind)
    (compatible : ∀ item ∈ before.image.programs.zipIdx,
      ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+item.2*56)
        assignments (loadColumns memory (item.1.kind.val == 1)) (wanted item)) :
    List.Forall₂ (fun (item : Program × Nat) (actual : Program) => actual.kind = item.1.kind ∧
      (item.1.kind.val = 1 → actual.address = (wanted item).address ∧ actual.offset = (wanted item).offset ∧
        actual.fileSize = (wanted item).fileSize ∧ (memory = true → actual.memorySize = (wanted item).memorySize)))
      before.image.programs.zipIdx (scalarProgramRows source before.image.order before.image.header assignments) := by
  apply List.forall₂_iff_get.mpr
  have count := source_program_count before
  refine ⟨by simp only [List.length_zipIdx,scalarProgramRows,List.length_map,List.length_range]; exact count.symm,?_⟩
  intro i hi hj
  have sourceIndex : i < before.image.programs.length := by simpa only [List.length_zipIdx] using hi
  have itemMember : (before.image.programs[i],i) ∈ before.image.programs.zipIdx := by
    simpa only [List.getElem_zipIdx,Nat.zero_add] using (List.getElem_mem (l := before.image.programs.zipIdx) (n := i) hi)
  have headerIndex : i < before.image.header.phnum.val := by rw [count]; exact sourceIndex
  have compatible' := compatible (before.image.programs[i],i) itemMember
  have fields := scalar_program_fields source before.image.order before.image.header assignments i headerIndex
    (loadColumns memory (before.image.programs[i].kind.val == 1)) (wanted (before.image.programs[i],i))
    compatible'
  simpa only [List.get_eq_getElem,List.getElem_zipIdx,Nat.zero_add] using
    load_fields before.image.programs[i] (wanted (before.image.programs[i],i))
      ((scalarProgramRows source before.image.order before.image.header assignments).get ⟨i,hj⟩) memory (kinds _ itemMember) fields
end ElfDenotation.GapInsertion
