import PlacedPathEntries
import ActualSchedule
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization DirectMetadata SharedDefinitionProbe UsefulConstruction
open GapInsertion DirectSpecification

theorem emitted_placed_entries
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (prepared : {edited // PreparedPathMeaning before (some (mode,path)) edited})
    (component : TerminatedDynamic before prepared.val.pool prepared.val.dynamicPlans
      (pathReferenceValue (sourceAllocation reuse source before mode path rx rw relro dyn wi li prepared.val) before))
    (writes : ProgramSchedule source.size) (post rows : List (Assignment source.size)) (pool : Assignment source.size)
    (suffix : writes.suffix = post ++ (rows ++ [pool]))
    (hr : rowDemands source.size before.image.order (dynamic .elf64)
      (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li) component.wireRows = .ok rows)
    (ht : wireDemand source.size (rx.offset.val+rx.fileSize.val) prepared.val.pool.bytes.size
      (fun i => prepared.val.pool.bytes[i.val]) = .ok pool) :
    placedEntries (writes.emit source) before.image.order
      (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li)
      (requestedDynamicSize before mode path / 16) (rx.address.val+rx.fileSize.val) (rx.offset.val+rx.fileSize.val) =
      .ok (pathMeaning (some (mode,path)) (entriesMeaning before.image)) := by
  have parts := c.regionsSeparate
  simp only [Bool.and_eq_true] at parts
  have disjoint := apart_iff.mp parts.1
  have poolSize := prepared.property.pool_size
  change prepared.val.pool.bytes.size = requestedPoolSize before mode path at poolSize
  have count : component.wireRows.length*16 = requestedDynamicSize before mode path := by
    rw [component.wireRows_length,prepared.property.count]; rfl
  have rowInfo := rows_separate _ _ ((List.mapM_eq_ok_iff_forall₂.mp hr).imp (fun _ _ ok => row_fields ok))
  have poolInfo : pool.field.offset = rx.offset.val+rx.fileSize.val ∧ pool.width = prepared.val.pool.bytes.size := by
    unfold wireDemand at ht
    split at ht <;> cases ht
    exact ⟨rfl,rfl⟩
  have agree : (rows++[pool]).Pairwise RowAgreement.Agree := by
    apply List.pairwise_append.mpr
    refine ⟨rowInfo.1.imp (fun h => disjoint_agree _ _ h),by simp,?_⟩
    intro r mem q hq i j eq
    obtain rfl := List.mem_singleton.mp hq
    have span := rowInfo.2 r mem
    change _ ∧ _ ≤ _+component.wireRows.length*16 ∧ _ at span
    have same := congrArg Fin.val eq
    dsimp only [Field.index] at same
    exfalso
    apply disjoint
    exact ⟨r.field.offset+i.val,by omega,by have := j.isLt; omega,by omega,by have := i.isLt; omega⟩
  let seed := applyAssignments (writes.pht++post) (fun i => source.byte i.val)
  have emit : writes.emit source = eagerBuffer (rows++[pool]) seed := by
    simp only [ProgramSchedule.emit,suffix,eagerBuffer_eq,applyAssignments_append,seed]
  rw [emit]
  apply placed_entries prepared.property component.toRenderedDynamic _ rfl ?_ (wireDemand_byte ht (by simp) agree seed)
  · apply component.prefix
    · rw [← count,Nat.mul_div_cancel _ (by decide : 0 < 16)]
      simp [TerminatedDynamic.liveCount,TerminatedDynamic.wireRows]
    · exact rowDemands_readback _ _ _ _ _ hr _ (fun _ mem => List.mem_append_left _ mem) agree seed
  · have bound := pool.field.fits
    simpa only [eagerBuffer_eq,poolInfo.1,poolInfo.2] using bound
end ElfDenotation.TypedGapInsertion
