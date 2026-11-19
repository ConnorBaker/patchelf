import NamedPayloadSchedule
import TypedProgramReadback
import TypedActionGeometry
import GapHeaderReadback
import InsertedDynamicMeaning
import DynamicRootSelection
import GapPlacementGeometry
import RuntimeEntryMeaning
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open SharedLoadGeometry DirectSpecification NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion

/-- Conservative source-layout policy: the suffix misses the full PHT and ELF header. -/
def tableClear (before : DirectBoundary.Boundary source) (writes : ProgramSchedule source.size) : Bool :=
  decide (64 ≤ before.image.header.phoff.val) && writes.suffix.all fun w =>
    decide (64 ≤ w.field.offset ∧ (w.field.offset+w.width ≤ before.image.header.phoff.val ∨
      before.image.header.phoff.val+before.image.header.phnum.val*56 ≤ w.field.offset))

theorem full_table (before : DirectBoundary.Boundary source) (writes : ProgramSchedule source.size)
    (programs : List Program) (count : programs.length = before.image.programs.length)
    (phtEq : rowDemands source.size before.image.order (program .elf64) before.image.header.phoff.val
      (programs.map (programValuesEquiv .elf64).symm) = .ok writes.pht)
    (clear : tableClear before writes = true) :
    runtimeHeader (writes.emit source) = .ok (before.image.order,before.image.header) ∧
      readPrograms (writes.emit source) before.image.order before.image.header = .ok programs := by
  simp only [tableClear,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at clear
  have info := rows_separate _ _ ((List.mapM_eq_ok_iff_forall₂.mp phtEq).imp (fun _ _ h => row_fields h))
  have tableFits := ProgramTableMeaning.runtime_table_fits (source_row_stages before).1
  have header : runtimeHeader (writes.emit source) = .ok (before.image.order,before.image.header) := by
    apply runtimeHeader_of_bytes before (by simp [ProgramSchedule.emit,eagerBuffer_eq]) (source_header_fits before)
    intro i
    have bound : i.val < source.size := by have := source_header_fits before; have := i.isLt; omega
    rw [ProgramSchedule.emit,eagerBuffer_eq]
    simp only [Buffer.byte,dite_eq_left bound]
    have frame := applyAssignments_frame (writes.pht++writes.suffix) (fun i => source.byte i.val)
      (⟨i.val,bound⟩ : Fin source.size) (by
        intro w member
        change i.val < w.field.offset ∨ w.field.offset+w.width ≤ i.val
        rcases List.mem_append.mp member with hp | hs
        · have span := info.2 w hp
          have below := i.isLt
          left; omega
        · have span := (clear.2 w hs).1
          have below := i.isLt
          left; omega)
    simpa only [Buffer.byte,dite_eq_left bound] using frame
  refine ⟨header,?_⟩
  obtain ⟨other,built,prefixRead⟩ := program_prefix before programs count
  have same : other = writes.pht := Except.ok.inj (built.symm.trans phtEq)
  subst other
  have prefixRows := ProgramTableMeaning.read_table
    (eagerBuffer writes.pht (fun i => source.byte i.val)) before.image.order before.image.header
    (by simpa [eagerBuffer_eq] using tableFits)
  have oldEq := Except.ok.inj (prefixRead.symm.trans prefixRows)
  rw [ProgramTableMeaning.runtime_table header,oldEq]
  congr 1
  apply List.map_congr_left
  intro i hi
  have ir := List.mem_range.mp hi
  unfold ProgramTableMeaning.row
  apply congrArg (programInterpret ⟨.elf64,before.image.order⟩)
  funext j
  have bound : before.image.header.phoff.val+i*56+j.val < source.size := by
    have jb : j.val < 56 := j.isLt
    omega
  rw [ProgramSchedule.emit,eagerBuffer_eq,eagerBuffer_eq]
  simp only [applyAssignments_append,Buffer.byte,dite_eq_left bound]
  apply applyAssignments_frame
  intro w member
  change before.image.header.phoff.val+i*56+j.val < w.field.offset ∨
    w.field.offset+w.width ≤ before.image.header.phoff.val+i*56+j.val
  have span := (clear.2 w member).2
  have jb : j.val < 56 := j.isLt
  omega

theorem payload_of_schedule
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (writes : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok writes)
    (clear : tableClear before writes = true)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64) :
    ∃ prep, preparePath before (some (mode,path)) = .ok prep ∧
    ∃ comp, terminatedPathDynamic (sourceAllocation true source before mode path rx rw relro dyn wi li prep.val)
        before prep.val = .ok comp ∧
    ∃ programs payload, GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
        (requestedDynamicSize before mode path) (sourceBacking true source before mode path rw relro wi li)
        before.image.programs = .ok programs ∧
      runtimeHeader (writes.emit source) = .ok (before.image.order,before.image.header) ∧
      readPrograms (writes.emit source) before.image.order before.image.header = .ok programs ∧
      List.Forall₂ (GapLoadGeometry.LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
        (requestedPoolSize before mode path)) before.image.programs.zipIdx programs ∧
      SharedDynamicFormat.decode dynamicOwners (writes.emit source) before.image.order programs = .ok payload ∧
      payload.rows = comp.entries.map Entry.row ∧
      payload.pool = ⟨rx.address.val+rx.fileSize.val,rx.offset.val+rx.fileSize.val,prep.val.pool.bytes.size⟩ ∧
      payload.entries = comp.entries ∧ payload.entries.map entryMeaning = pathMeaning (some (mode,path)) (before.image.dynamic.entries.map entryMeaning) := by
  obtain ⟨prep,prepEq,comp,compEq,actual,programs,post,rows,pool,scheduleEq,action,phtEq,suffixEq,rowsEq,poolEq,_⟩ := payload_schedule c
  have same : actual = writes := Except.ok.inj (scheduleEq.symm.trans scheduled)
  subst actual
  have count : programs.length = before.image.programs.length := by
    have rel := (List.mapM_eq_ok_iff_forall₂.mp action).length_eq
    simpa only [List.length_zipIdx] using rel.symm
  obtain ⟨header,programRead⟩ := full_table before writes programs count phtEq clear
  obtain ⟨shape,valid,chosen,single,offset,address,file,memory⟩ := GapProgramAction.action_geometry c action poolNoWrap
  let target := writes.emit source
  have sameSize : target.size = source.size := by simp [target,ProgramSchedule.emit,eagerBuffer_eq]
  obtain ⟨dynamic,dynamicMap,dynamicOffset⟩ := GapPlacementGeometry.extent c target programs sameSize shape
  let poolExtent : Extent target programs :=
    ⟨rx.address.val+rx.fileSize.val,rx.offset.val+rx.fileSize.val,requestedPoolSize before mode path,
      poolNoWrap,PoolLoadMapping.mapped_pool c shape,by rw [sameSize]; exact PoolLoadMapping.pool_fits c⟩
  have selectedMap : mapExtent target programs chosen.address.val chosen.fileSize.val = .ok dynamic := by
    simpa only [address,file] using dynamicMap
  have dynamicRead := DynamicRootSelection.readDynamic_selected (order := before.image.order)
    (by simpa only [sameSize] using valid) single (by rw [file,memory]) selectedMap
    (dynamicOffset.trans offset.symm)
  have pSize := prep.property.pool_size
  change prep.val.pool.bytes.size = requestedPoolSize before mode path at pSize
  have dSize : comp.wireRows.length*16 = requestedDynamicSize before mode path := by
    rw [comp.wireRows_length,prep.property.count]; rfl
  have separate := c.regionsSeparate
  simp only [Bool.and_eq_true] at separate
  have disjoint := apart_iff.mp separate.1
  have info := rows_separate _ _ ((List.mapM_eq_ok_iff_forall₂.mp rowsEq).imp (fun _ _ h => row_fields h))
  have poolInfo : pool.field.offset = rx.offset.val+rx.fileSize.val ∧ pool.width = prep.val.pool.bytes.size := by
    unfold wireDemand at poolEq
    split at poolEq <;> cases poolEq
    exact ⟨rfl,rfl⟩
  have agreed : (rows++[pool]).Pairwise RowAgreement.Agree := by
    apply List.pairwise_append.mpr
    refine ⟨info.1.imp (fun h => disjoint_agree _ _ h),by simp,?_⟩
    intro r mem q hq i j eq
    obtain rfl := List.mem_singleton.mp hq
    have span := info.2 r mem
    change _ ∧ _ ≤ _+comp.wireRows.length*16 ∧ _ at span
    have same := congrArg Fin.val eq
    dsimp only [Field.index] at same
    exfalso
    apply disjoint
    exact ⟨r.field.offset+i.val,by omega,by have := j.isLt; omega,by omega,by have := i.isLt; omega⟩
  let seed := applyAssignments (writes.pht++post) (fun i => source.byte i.val)
  have emit : target = eagerBuffer (rows++[pool]) seed := by
    simp only [target,ProgramSchedule.emit,suffixEq,eagerBuffer_eq,applyAssignments_append,seed]
  have prefixRead : dynamicPrefix target before.image.order
      (rw.offset.val-sourceBacking true source before mode path rw relro wi li)
      (requestedDynamicSize before mode path/16) = .ok (comp.entries.map Entry.row) := by
    rw [emit]
    apply comp.prefix
    · rw [← dSize,Nat.mul_div_cancel _ (by decide : 0 < 16)]
      simp [TerminatedDynamic.liveCount,TerminatedDynamic.wireRows]
    · exact rowDemands_readback _ _ _ _ _ rowsEq _ (fun _ mem => List.mem_append_left _ mem) agreed seed
  have bytes (i : Fin prep.val.pool.bytes.size) :
      target.byte (poolExtent.offset+i.val) = prep.val.pool.bytes[i.val] := by
    change target.byte (rx.offset.val+rx.fileSize.val+i.val) = _
    rw [emit]
    exact wireDemand_byte poolEq (by simp) agreed seed i
  rw [offset,file] at dynamicRead
  obtain ⟨payload,read,meaning⟩ := decode_placed prep.property comp.toRenderedDynamic
    (dynamicRead.trans prefixRead)
    (extent := poolExtent) (by
      change mapExtent target programs (rx.address.val+rx.fileSize.val) prep.val.pool.bytes.size = .ok poolExtent
      rw [pSize]; exact mapExtent_complete poolExtent) rfl bytes
  have decoded := SharedDynamicFormat.decode_sound dynamicOwners read
  have rowEq := Except.ok.inj (decoded.1.symm.trans (dynamicRead.trans prefixRead))
  have selected := rendered_pool_owner prep.property comp.toRenderedDynamic
  have mappedPool : mapExtent target programs (rx.address.val+rx.fileSize.val) prep.val.pool.bytes.size = .ok poolExtent := by
    rw [pSize]; exact mapExtent_complete poolExtent
  have poolRead := decoded.2.1
  rw [rowEq] at poolRead
  simp only [SharedDynamicFormat.decodePool,selected,Bind.bind,Except.bind] at poolRead
  change (do let e ← mapExtent target programs (rx.address.val+rx.fileSize.val) prep.val.pool.bytes.size
             pure (⟨rx.address.val+rx.fileSize.val,e.offset,prep.val.pool.bytes.size⟩ : SharedDynamicFormat.PoolData)) = .ok payload.pool at poolRead
  simp only [mappedPool,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at poolRead
  have actualEntries := decoded.2.2
  rw [rowEq,← poolRead] at actualEntries
  have wantedEntries := decodeEntries_transport (targetPool := ⟨rx.address.val+rx.fileSize.val,
    poolExtent.offset,prep.val.pool.bytes.size⟩) comp.decoded (target := target) (by
      intro i text old
      apply readText_shift _ _ _ _ _ _ _ _ old (by rfl) (by rw [pSize]; exact poolExtent.fits)
      intro j
      rw [bytes j]
      change prep.val.pool.bytes[j.val] = prep.val.pool.buffer.byte (0+j.val)
      unfold RootDescriptionSignature.PoolConstruction.PoolPlan.buffer Buffer.ofByteArray Buffer.byte
      simp only [Nat.zero_add,show j.val < (ByteArray.mk prep.val.pool.bytes).size from j.isLt,↓reduceDIte]
      rfl)
  exact ⟨prep,prepEq,comp,compEq,programs,payload,action,header,programRead,shape,read,rowEq,poolRead.symm,
    Except.ok.inj (actualEntries.symm.trans wantedEntries),meaning⟩

theorem entries_of_schedule
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (writes : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok writes)
    (clear : tableClear before writes = true)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64) :
    runtimeEntries (writes.emit source) =
      .ok (pathMeaning (some (mode,path)) (before.image.dynamic.entries.map entryMeaning)) := by
  obtain ⟨_,_,_,_,_,_,_,header,programRead,_,read,_,_,_,meaning⟩ := payload_of_schedule c writes scheduled clear poolNoWrap
  exact (runtimeEntries_of_reads header programRead read).trans (congrArg Except.ok meaning)
end ElfDenotation.TypedGapInsertion
