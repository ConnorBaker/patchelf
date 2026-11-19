import TypedSourceSuccess
import ClaimedOverlay

namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion

/-- Source placement resources produce the actual ordered schedule; its typed PHT
is the encoding of the selected row action. The suffix comes from this same call. -/
theorem payload_schedule
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    ∃ prep, preparePath before (some (mode,path)) = .ok prep ∧
    ∃ comp, terminatedPathDynamic (sourceAllocation reuse source before mode path rx rw relro dyn wi li prep.val)
      before prep.val = .ok comp ∧
    ∃ writes programs post rows pool, scheduleWithReuse reuse source before mode path = .ok writes ∧
      GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
        (requestedDynamicSize before mode path) (sourceBacking reuse source before mode path rw relro wi li)
        before.image.programs = .ok programs ∧
      rowDemands source.size before.image.order (program .elf64) before.image.header.phoff.val
        (programs.map (programValuesEquiv .elf64).symm) = .ok writes.pht ∧
      writes.suffix = post ++ (rows ++ [pool]) ∧
      rowDemands source.size before.image.order (dynamic .elf64)
        (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li) comp.wireRows = .ok rows ∧
      wireDemand source.size (rx.offset.val+rx.fileSize.val) prep.val.pool.bytes.size
        (fun i => prep.val.pool.bytes[i.val]) = .ok pool ∧
      ((sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps).drop 17).mapM
        (fun (off,value) => wireDemand source.size off 8
          ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok post := by
  obtain ⟨prep,prepEq,comp,compEq,fields,fieldsEq,rows,rowsEq,pool,poolEq,old,_⟩ :=
    construct_schedule reuse c
  have pSize := prep.property.pool_size
  change prep.val.pool.bytes.size = requestedPoolSize before mode path at pSize
  have dSize : (prep.val.dynamicPlans.length+1)*16 = requestedDynamicSize before mode path := by
    rw [prep.property.count]; rfl
  have choose : backingFor reuse source before.image rw relro wi li (requestedDynamicSize before mode path) =
      sourceBacking reuse source before mode path rw relro wi li := rfl
  obtain ⟨programs,pht,action,phtEq⟩ := extra_success c prep
  simp only [pSize,dSize,choose] at action
  rw [pSize,dSize] at fieldsEq
  let backing := sourceBacking reuse source before mode path rw relro wi li
  let xs := patchesWithBacking before.image rx rw relro ri wi li di sym got ss ps
    (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
    (rw.offset.val-backing) (rw.address.val-backing) (requestedDynamicSize before mode path) backing
  obtain ⟨guards,guardEq⟩ : ∃ g : List Unit, xs.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      require (off+8 ≤ source.size) "allocated row exceeds complete output extent") =
        (Except.ok g : Except String (List Unit)) := by
    apply List.exists_mapM_eq_ok_iff.mpr
    rintro ⟨off,value⟩ member
    have h := c.scalarResources _ member
    exact ⟨(),by simp [require,h.1,h.2,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩
  obtain ⟨post,postEq⟩ : ∃ post, (xs.drop 17).mapM (fun (off,value) =>
      wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok post := by
    apply List.exists_mapM_eq_ok_iff.mpr
    rintro ⟨off,value⟩ member
    have h := c.scalarResources _ (List.mem_of_mem_drop member)
    exact ⟨⟨8,⟨off,h.2⟩,(scalar64 before.image.order).symm (UInt64.ofNat value)⟩,by simp [wireDemand,h.2]⟩
  let writes : ProgramSchedule source.size := ⟨pht,post ++ (rows ++ [pool])⟩
  refine ⟨prep,prepEq,comp,compEq,writes,programs,post,rows,pool,?_,action,phtEq,rfl,rowsEq,poolEq,postEq⟩
  suffices same : scheduleWithReuse reuse source before mode path =
      (fun _ => writes) <$> GapInsertion.constructWithReuse reuse source before mode path by
    rw [same,old]; rfl
  have actualAlloc : insertionAllocation before.image dyn source.size
      ⟨rx.offset.val+rx.fileSize.val,rx.address.val+rx.fileSize.val,prep.val.pool.bytes.size,0⟩
      ⟨rw.offset.val-backingFor reuse source before.image rw relro wi li ((prep.val.dynamicPlans.length+1)*16),
        rw.address.val-backingFor reuse source before.image rw relro wi li ((prep.val.dynamicPlans.length+1)*16),
        (prep.val.dynamicPlans.length+1)*16,prep.val.dynamicPlans.length⟩ =
      sourceAllocation reuse source before mode path rx rw relro dyn wi li prep.val := by
    simp only [dSize,choose,sourceAllocation]
  simp only [xs,backing,Bind.bind,Except.bind] at guardEq
  simp only [Bind.bind,Except.bind] at fieldsEq
  simp only [xs,backing] at postEq
  simp only [scheduleWithReuse,GapInsertion.constructWithReuse,GapInsertion.placement,
    c.rxSelected,c.rwSelected,c.relroSelected,c.dynamicSelected,bind_assoc,pure_bind,map_bind,map_pure]
  simp only [c.format,c.absent,prepEq,pSize,dSize,choose,c.rootSites,c.poolSite,
    guardEq,fieldsEq,postEq,poolEq,action,phtEq,Bind.bind,Except.bind,Pure.pure,Except.pure,writes]
  rw [actualAlloc,compEq]
  simp only [rowsEq]

end ElfDenotation.TypedGapInsertion
