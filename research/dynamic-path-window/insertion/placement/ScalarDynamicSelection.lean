import ScalarProgramFields
import ScalarPHTReadback
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction WholeRootIntegration.ColumnFrame

private theorem fields_of_columns (wanted actual : Program)
    (fields : Agree (program .elf64) (loadColumns true true)
      ((programValuesEquiv .elf64).symm wanted) ((programValuesEquiv .elf64).symm actual)) :
    actual.kind = wanted.kind ∧ actual.offset = wanted.offset ∧ actual.address = wanted.address ∧
      actual.fileSize = wanted.fileSize ∧ actual.memorySize = wanted.memorySize :=
  ⟨(fields.1 (by decide)).symm,(fields.2.2.1 (by decide)).symm,
    (fields.2.2.2.1 (by decide)).symm,(fields.2.2.2.2.2.1 (by decide)).symm,
    (fields.2.2.2.2.2.2.1 (by decide)).symm⟩

/-- A single source-selected DYNAMIC remains the sole actual selector; only its
consumed columns require source wire compatibility, alongside global kind retention. -/
theorem scalar_dynamic_selected (before : DirectBoundary.Boundary source)
    (assignments : List (Nat×Nat)) (dyn wanted : Program) (di : Nat)
    (selected : before.image.programs.zipIdx.filter (fun p => p.1.kind.val == 2) = [(dyn,di)])
    (kinds : List.Forall₂ (fun item actual => actual.kind = item.1.kind)
      before.image.programs.zipIdx (scalarProgramRows source before.image.order before.image.header assignments))
    (compatible : ProgramColumnsCompatible source before.image.order
      (before.image.header.phoff.val+di*56) assignments (loadColumns true true) wanted) :
    ∃ chosen,
      (scalarProgramRows source before.image.order before.image.header assignments).filter
        (fun p => p.kind.val == 2) = [chosen] ∧
      chosen.offset = wanted.offset ∧ chosen.address = wanted.address ∧
        chosen.fileSize = wanted.fileSize ∧ chosen.memorySize = wanted.memorySize := by
  have member : (dyn,di) ∈ before.image.programs.zipIdx :=
    (List.mem_filter.mp (show (dyn,di) ∈ before.image.programs.zipIdx.filter
      (fun p => p.1.kind.val == 2) by simp [selected])).1
  have sourceAt := List.mk_mem_zipIdx_iff_getElem?.mp member
  have diBound := (List.getElem?_eq_some_iff.mp sourceAt).1
  have count := source_program_count before
  have cols := scalar_program_fields source before.image.order before.image.header assignments di
    (by omega) (loadColumns true true) wanted compatible
  let fresh := scalarProgramRows source before.image.order before.image.header assignments
  have size : fresh.length = before.image.programs.length := by
    simp only [fresh,scalarProgramRows,List.length_map,List.length_range,count]
  have atFields := fields_of_columns wanted fresh[di] cols
  have enriched : List.Forall₂ (fun item actual => actual.kind = item.1.kind ∧
      (item.2 = di → actual = fresh[di])) before.image.programs.zipIdx fresh := by
    apply List.forall₂_iff_get.mpr
    refine ⟨kinds.length_eq,?_⟩
    intro i hi hj
    have field := (List.forall₂_iff_get.mp kinds).2 i hi hj
    simp only [List.get_eq_getElem,List.getElem_zipIdx,Nat.zero_add] at field ⊢
    exact ⟨field,fun h => by cases h; rfl⟩
  have filtered := List.rel_filter (R := fun (item : Program × Nat) (actual : Program) => actual.kind = item.1.kind ∧
      (item.2 = di → actual = fresh[di]))
    (p := fun (item : Program × Nat) => item.1.kind.val == 2) (q := fun actual => actual.kind.val == 2)
    (by intro old actual relation; simp only [relation.1]) enriched
  rw [selected] at filtered
  obtain ⟨chosen,chosenEq⟩ := List.length_eq_one_iff.mp (by simpa using filtered.length_eq.symm)
  rw [chosenEq] at filtered
  have chosenFields := (List.forall₂_cons.mp filtered).1.2 rfl
  exact ⟨chosen,chosenEq,by simpa only [chosenFields] using atFields.2⟩

/-- Actual constructor/header/PHT selection from source-only masked wire conditions. -/
theorem construct_dynamic_selected
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (wanted : Program) (wantedLoad : Program × Nat → Program) :
    let assignments := sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps
    keepsBytes source before.image.order assignments 0 64 = true →
    (∀ item ∈ before.image.programs.zipIdx, (wantedLoad item).kind = item.1.kind) →
    (∀ item ∈ before.image.programs.zipIdx,
      ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+item.2*56)
        assignments (loadColumns true (item.1.kind.val == 1)) (wantedLoad item)) →
    ProgramColumnsCompatible source before.image.order (before.image.header.phoff.val+di*56)
      assignments (loadColumns true true) wanted →
    ∃ target, constructWithReuse reuse source before mode path = .ok target ∧
      target.size = source.size ∧ runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      ∃ programs chosen, readPrograms target before.image.order before.image.header = .ok programs ∧
        programs.filter (fun p => p.kind.val == 2) = [chosen] ∧
        chosen.offset = wanted.offset ∧ chosen.address = wanted.address ∧
        chosen.fileSize = wanted.fileSize ∧ chosen.memorySize = wanted.memorySize := by
  intro assignments header kinds compatible dynamic
  obtain ⟨target,built,size,actualHeader,programsRead⟩ := construct_programs c header
  have loads := scalar_programs_load_fields before assignments wantedLoad true kinds compatible
  have preserved := loads.imp (fun _ _ relation => relation.1)
  obtain ⟨chosen,single,fields⟩ := scalar_dynamic_selected before assignments dyn wanted di
    c.dynamicSelected preserved dynamic
  exact ⟨target,built,size,actualHeader,_,chosen,programsRead,single,fields⟩
end ElfDenotation.GapInsertion
