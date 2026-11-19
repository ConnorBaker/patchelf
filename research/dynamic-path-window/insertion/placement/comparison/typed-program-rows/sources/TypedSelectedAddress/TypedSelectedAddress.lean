import TypedDynamicElection
import ConstructorPrefixBridge
import TypedProgramReadback
import SelectedSuffix
import GapHeaderReadback
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion

/-- Pure final-writer equality on the source ELF header, before running its reader. -/
def HeaderMask (before : DirectBoundary.Boundary source) (writes : List (Assignment source.size)) : Prop :=
  ∀ i : Fin 64, (FinalWriter.lastWrite writes ⟨i.val,by
    have := source_header_fits before; have := i.isLt; omega⟩).getD (source.byte i.val) = source.byte i.val

/-- Old source conditions produce the actual typed schedule. Only independently
computed header/queried-column masks are needed for this one elected observation. -/
theorem construct_selected_address
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    :
    let backing := sourceBacking reuse source before mode path rw relro wi li
    let xs := sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps
    ∃ prep, preparePath before (some (mode,path)) = .ok prep ∧
    ∃ comp, terminatedPathDynamic (sourceAllocation reuse source before mode path rx rw relro dyn wi li prep.val)
      before prep.val = .ok comp ∧
    ∃ programs : List Program, ∃ pht post rows pool,
      GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
        (requestedDynamicSize before mode path) backing before.image.programs = .ok programs ∧
      rowDemands source.size before.image.order (program .elf64) before.image.header.phoff.val
        (programs.map (programValuesEquiv .elf64).symm) = .ok pht ∧
      (xs.drop 17).mapM (fun (off,value) =>
        wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok post ∧
      rowDemands source.size before.image.order (dynamic .elf64) (rw.offset.val-backing) comp.wireRows = .ok rows ∧
      wireDemand source.size (rx.offset.val+rx.fileSize.val) prep.val.pool.bytes.size
        (fun i => prep.val.pool.bytes[i.val]) = .ok pool ∧
      let suffix := post++(rows++[pool])
      let initial := applyAssignments pht (fun i => source.byte i.val)
      let target := eagerBuffer (pht++suffix) (fun i => source.byte i.val)
      constructWithReuse reuse source before mode path = .ok target ∧
      (HeaderMask before (pht++suffix) →
        SelectedSuffix.Compatible before.image.order before.image.header initial suffix
          (by simpa using ProgramTableMeaning.runtime_table_fits (source_row_stages before).1) →
        runtimeHeader target = .ok (before.image.order,before.image.header) ∧
        ∃ actual, readPrograms target before.image.order before.image.header = .ok actual ∧
          (actual.filter (fun p => p.kind.val == 2)).map (fun p => p.address.val) = [rw.address.val-sourceBacking reuse source before mode path rw relro wi li]) := by
  obtain ⟨prep,prepEq,comp,compEq,programs,pht,pre,post,rows,pool,action,phtEq,_,postEq,rowsEq,poolEq,typed,_⟩ := construct_schedules c
  refine ⟨prep,prepEq,comp,compEq,programs,pht,post,rows,pool,action,phtEq,postEq,rowsEq,poolEq,typed,?_⟩
  intro header mask
  have count : programs.length = before.image.programs.length := by
    have rel := (List.mapM_eq_ok_iff_forall₂.mp action).length_eq
    simpa only [List.length_zipIdx] using rel.symm
  obtain ⟨other,otherEq,prefixRead⟩ := program_prefix before programs count
  have same : other = pht := Except.ok.inj (otherEq.symm.trans phtEq)
  subst other
  have fits := ProgramTableMeaning.runtime_table_fits (source_row_stages before).1
  have joined : eagerBuffer (pht++(post++(rows++[pool]))) (fun i => source.byte i.val) =
      eagerBuffer (post++(rows++[pool])) (applyAssignments pht (fun i => source.byte i.val)) := by
    simp only [eagerBuffer_eq,applyAssignments_append]
  constructor
  · apply runtimeHeader_of_bytes before (by simp [eagerBuffer_eq]) (source_header_fits before)
    intro i
    have point := header i
    have bound : i.val < source.size := by have := source_header_fits before; have := i.isLt; omega
    rw [eagerBuffer_eq]
    simpa only [Buffer.byte,dite_eq_left bound,FinalWriter.apply_last] using point
  · rw [joined]
    apply SelectedSuffix.selected_address before.image.order before.image.header _ _ fits mask
    · simpa only [eagerBuffer_eq] using prefixRead
    · exact GapProgramAction.dynamic_election c.dynamicSelected action
end ElfDenotation.TypedGapInsertion
