import GapInsertionSuccess
import SharedDemandAgreement
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization DirectMetadata SharedDefinitionProbe UsefulConstruction

/-- Only the later payload writes govern payload readback. Earlier scalar writes
may assign a different value at the same byte. -/
theorem construct_payload_reads
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    let base := rw.offset.val-sourceBacking reuse source before mode path rw relro wi li
    ∃ prepared, preparePath before (some (mode,path)) = .ok prepared ∧
    ∃ component, terminatedPathDynamic (sourceAllocation reuse source before mode path rx rw relro dyn wi li prepared.val)
        before prepared.val = .ok component ∧
    ∃ target, constructWithReuse reuse source before mode path = .ok target ∧
      dynamicPrefix target before.image.order base (requestedDynamicSize before mode path / 16) =
        .ok (component.entries.map Entry.row) ∧
      ∀ i : Fin prepared.val.pool.bytes.size,
        target.byte (rx.offset.val+rx.fileSize.val+i.val) = prepared.val.pool.bytes[i.val] := by
  intro base
  obtain ⟨prepared,hp,component,hc,fields,_,rows,hr,pool,ht,built,_⟩ := construct_schedule reuse c
  have both := c.regionsSeparate
  simp only [Bool.and_eq_true] at both
  obtain ⟨apartFile,_⟩ := both
  have disjoint := apart_iff.mp apartFile
  have poolSize := prepared.property.pool_size
  change prepared.val.pool.bytes.size = requestedPoolSize before mode path at poolSize
  have count : component.wireRows.length*16 = requestedDynamicSize before mode path := by
    rw [component.wireRows_length,prepared.property.count]; rfl
  have rowInfo := rows_separate _ _ ((List.mapM_eq_ok_iff_forall₂.mp hr).imp
    (fun _ _ ok => row_fields ok))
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
  let seed := applyAssignments fields (fun i => source.byte i.val)
  have emit : eagerBuffer (fields++rows++[pool]) (fun i => source.byte i.val) =
      eagerBuffer (rows++[pool]) seed := by
    simp only [eagerBuffer_eq,List.append_assoc,applyAssignments_append,seed]
  refine ⟨prepared,hp,component,hc,_,built.trans (congrArg Except.ok emit),?_,?_⟩
  · apply component.prefix
    · rw [← count,Nat.mul_div_cancel _ (by decide : 0 < 16)]
      simp [TerminatedDynamic.liveCount,TerminatedDynamic.wireRows]
    · exact rowDemands_readback _ _ _ _ _ hr _ (fun _ mem => List.mem_append_left _ mem) agree seed
  · exact wireDemand_byte ht (by simp) agree seed
end ElfDenotation.GapInsertion
