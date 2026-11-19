import ScalarProgramFields
import ScalarPHTReadback
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction WholeRootIntegration.ColumnFrame

theorem scalar_kind_selected (before : DirectBoundary.Boundary source)
    (assignments : List (Nat×Nat)) (dyn wanted : Program) (di tag : Nat) (allowed : Nat → Bool)
    (selected : before.image.programs.zipIdx.filter (fun p => p.1.kind.val == tag) = [(dyn,di)])
    (kinds : List.Forall₂ (fun item actual => actual.kind = item.1.kind)
      before.image.programs.zipIdx (scalarProgramRows source before.image.order before.image.header assignments))
    (compatible : ProgramColumnsCompatible source before.image.order
      (before.image.header.phoff.val+di*56) assignments allowed wanted) :
    ∃ chosen,
      (scalarProgramRows source before.image.order before.image.header assignments).filter
        (fun p => p.kind.val == tag) = [chosen] ∧
      Agree (program .elf64) allowed ((programValuesEquiv .elf64).symm wanted)
        ((programValuesEquiv .elf64).symm chosen) := by
  have member : (dyn,di) ∈ before.image.programs.zipIdx :=
    (List.mem_filter.mp (show (dyn,di) ∈ before.image.programs.zipIdx.filter
      (fun p => p.1.kind.val == tag) by simp [selected])).1
  have sourceAt := List.mk_mem_zipIdx_iff_getElem?.mp member
  have diBound := (List.getElem?_eq_some_iff.mp sourceAt).1
  have count := source_program_count before
  have cols := scalar_program_fields source before.image.order before.image.header assignments di
    (by omega) allowed wanted compatible
  let fresh := scalarProgramRows source before.image.order before.image.header assignments
  have size : fresh.length = before.image.programs.length := by
    simp only [fresh,scalarProgramRows,List.length_map,List.length_range,count]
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
    (p := fun (item : Program × Nat) => item.1.kind.val == tag) (q := fun actual => actual.kind.val == tag)
    (by intro old actual relation; simp only [relation.1]) enriched
  rw [selected] at filtered
  obtain ⟨chosen,chosenEq⟩ := List.length_eq_one_iff.mp (by simpa using filtered.length_eq.symm)
  rw [chosenEq] at filtered
  have chosenFields := (List.forall₂_cons.mp filtered).1.2 rfl
  exact ⟨chosen,chosenEq,by simpa only [chosenFields,List.get_eq_getElem,fresh] using cols⟩


end ElfDenotation.GapInsertion
