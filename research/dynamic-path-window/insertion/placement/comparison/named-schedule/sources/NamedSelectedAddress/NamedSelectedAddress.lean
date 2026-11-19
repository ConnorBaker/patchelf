import NamedScheduleSuccess
import TypedDynamicElection
import TypedProgramReadback
import SourceWriteMask
namespace ElfDenotation.TypedGapInsertion.NamedSelectedAddress
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion

/-- Pure queried-byte constraints on the SAME schedule consumed by emission. -/
def accepts (before : DirectBoundary.Boundary source) (writes : ProgramSchedule source.size) : Bool :=
  headerMask? before (writes.pht++writes.suffix) &&
    SelectedSuffix.compatible? before.image.order before.image.header
      (applyAssignments writes.pht (fun i => source.byte i.val)) writes.suffix
      (by simpa using ProgramTableMeaning.runtime_table_fits (source_row_stages before).1)

def sourceAccepts (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String Bool :=
  accepts before <$> scheduleWithReuse reuse source before mode path

/-- Independent placement conditions establish actual scheduling success; the
source-evaluated mask establishes this one actual emitted elected observation. -/
theorem construct_selected_address
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (accepted : sourceAccepts reuse source before mode path = .ok true) :
    ∃ target, TypedGapInsertion.constructWithReuse reuse source before mode path = .ok target ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      ∃ actual, readPrograms target before.image.order before.image.header = .ok actual ∧
        (actual.filter (fun p => p.kind.val == 2)).map (fun p => p.address.val) =
          [rw.address.val-sourceBacking reuse source before mode path rw relro wi li] := by
  obtain ⟨writes,programs,scheduled,action,phtEq⟩ := schedule_success c
  have mask : accepts before writes = true := by
    simpa only [sourceAccepts,scheduled,Functor.map,Except.map,Except.ok.injEq] using accepted
  have masks := mask
  simp only [accepts,Bool.and_eq_true] at masks
  have header := headerMask?_iff.mp masks.1
  have columns := SelectedSuffix.compatible?_iff.mp masks.2
  have count : programs.length = before.image.programs.length := by
    have rel := (List.mapM_eq_ok_iff_forall₂.mp action).length_eq
    simpa only [List.length_zipIdx] using rel.symm
  obtain ⟨other,otherEq,prefixRead⟩ := program_prefix before programs count
  have same : other = writes.pht := Except.ok.inj (otherEq.symm.trans phtEq)
  subst other
  have fits := ProgramTableMeaning.runtime_table_fits (source_row_stages before).1
  have joined : writes.emit source =
      eagerBuffer writes.suffix (applyAssignments writes.pht (fun i => source.byte i.val)) := by
    simp only [ProgramSchedule.emit,eagerBuffer_eq,applyAssignments_append]
  refine ⟨writes.emit source,?_,?_,?_⟩
  · simp only [TypedGapInsertion.constructWithReuse,scheduled,Functor.map,Except.map]
  · apply runtimeHeader_of_bytes before (by simp [ProgramSchedule.emit,eagerBuffer_eq]) (source_header_fits before)
    intro i
    have point := header i
    have bound : i.val < source.size := by have := source_header_fits before; have := i.isLt; omega
    rw [ProgramSchedule.emit,eagerBuffer_eq]
    simpa only [Buffer.byte,dite_eq_left bound,FinalWriter.apply_last] using point
  · rw [joined]
    apply SelectedSuffix.selected_address before.image.order before.image.header _ _ fits columns
    · simpa only [eagerBuffer_eq] using prefixRead
    · exact GapProgramAction.dynamic_election c.dynamicSelected action
end ElfDenotation.TypedGapInsertion.NamedSelectedAddress
