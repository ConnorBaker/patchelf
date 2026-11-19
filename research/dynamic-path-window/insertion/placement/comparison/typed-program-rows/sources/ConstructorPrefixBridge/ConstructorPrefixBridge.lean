import PrefixMaterialization
import FirstSeventeenSupport
import TypedSourceSuccess
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion

private theorem split_checked (source : Buffer) (order : ByteOrder) (xs : List (Nat × Nat)) {fields : List (Assignment source.size)}
    (resources : ∀ p ∈ xs, p.2 < 2^64 ∧ p.1+8 ≤ source.size)
    (built : xs.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand source.size off 8 ((scalar64 order).symm (UInt64.ofNat value))) = .ok fields) :
    (∃ guards : List Unit, xs.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      require (off+8 ≤ source.size) "allocated row exceeds complete output extent") = (Except.ok guards : Except String (List Unit))) ∧
    ∃ pre post : List (Assignment source.size), fields = pre ++ post ∧
      (xs.take 17).mapM (fun (off,value) => do
        require (value < 2^64) "word overflow"
        wireDemand source.size off 8 ((scalar64 order).symm (UInt64.ofNat value))) = .ok pre ∧
      (xs.drop 17).mapM (fun (off,value) =>
        wireDemand source.size off 8 ((scalar64 order).symm (UInt64.ofNat value))) = .ok post := by
  constructor
  · apply List.exists_mapM_eq_ok_iff.mpr
    rintro ⟨off,value⟩ mem
    have h := resources _ mem
    exact ⟨(),by simp [require,h.1,h.2,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩
  · let f := fun (p : Nat × Nat) => do
      require (p.2 < 2^64) "word overflow"
      wireDemand source.size p.1 8 ((scalar64 order).symm (UInt64.ofNat p.2))
    change xs.mapM f = .ok fields at built
    rw [← List.take_append_drop 17 xs,List.mapM_append] at built
    cases h : (xs.take 17).mapM f with
    | error msg => simp [h,Bind.bind,Except.bind] at built
    | ok pre =>
      cases k : (xs.drop 17).mapM f with
      | error msg => simp [h,k,Bind.bind,Except.bind] at built
      | ok post =>
        refine ⟨pre,post,?_,rfl,?_⟩
        · simpa [h,k,Bind.bind,Except.bind,Pure.pure,Except.pure] using built.symm
        · apply List.mapM_eq_ok_iff_forall₂.mpr
          have rel := List.mapM_eq_ok_iff_forall₂.mp k
          apply List.forall₂_iff_get.mpr
          refine ⟨rel.length_eq,?_⟩
          intro i hi hj
          have member := List.getElem_mem hi
          have known := rel.get hi hj
          have bound := (resources _ (List.mem_of_mem_drop member)).1
          simpa only [f,require,List.get_eq_getElem,bound,decide_true,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure] using known

/-- Executed schedules for both constructors, with their common ordered suffix. -/
theorem construct_schedules
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    let xs := sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps
    let backing := sourceBacking reuse source before mode path rw relro wi li
    ∃ prep, preparePath before (some (mode,path)) = .ok prep ∧
    ∃ comp, terminatedPathDynamic (sourceAllocation reuse source before mode path rx rw relro dyn wi li prep.val)
      before prep.val = .ok comp ∧
    ∃ programs pht pre post rows pool,
      GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
        (requestedDynamicSize before mode path) backing before.image.programs = .ok programs ∧
      rowDemands source.size before.image.order (program .elf64) before.image.header.phoff.val
        (programs.map (programValuesEquiv .elf64).symm) = .ok pht ∧
      (xs.take 17).mapM (fun (off,value) => do
        require (value < 2^64) "word overflow"
        wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok pre ∧
      (xs.drop 17).mapM (fun (off,value) =>
        wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok post ∧
      rowDemands source.size before.image.order (dynamic .elf64) (rw.offset.val-backing) comp.wireRows = .ok rows ∧
      wireDemand source.size (rx.offset.val+rx.fileSize.val) prep.val.pool.bytes.size
        (fun i => prep.val.pool.bytes[i.val]) = .ok pool ∧
      TypedGapInsertion.constructWithReuse reuse source before mode path =
        .ok (eagerBuffer (pht ++ (post ++ (rows ++ [pool]))) (fun i => source.byte i.val)) ∧
      GapInsertion.constructWithReuse reuse source before mode path =
        .ok (eagerBuffer (pre ++ (post ++ (rows ++ [pool]))) (fun i => source.byte i.val)) := by
  dsimp only
  obtain ⟨prep,prepEq,comp,compEq,fields,fieldsEq,rows,rowsEq,pool,poolEq,old,_⟩ :=
    construct_schedule reuse c
  have pSize := prep.property.pool_size
  change prep.val.pool.bytes.size = requestedPoolSize before mode path at pSize
  have dSize : (prep.val.dynamicPlans.length+1)*16 = requestedDynamicSize before mode path := by
    rw [prep.property.count]; rfl
  rw [pSize,dSize] at fieldsEq
  let xs := sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps
  obtain ⟨programs,pht,action,phtEq⟩ := extra_success c prep
  change prep.val.pool.bytes.size = requestedPoolSize before mode path at pSize
  have choose : backingFor reuse source before.image rw relro wi li (requestedDynamicSize before mode path)
      = sourceBacking reuse source before mode path rw relro wi li := rfl
  simp only [pSize,dSize,choose] at action
  obtain ⟨⟨guards,guardEq⟩,pre,post,split,preEq,postEq⟩ :=
    split_checked source before.image.order xs c.scalarResources fieldsEq
  subst fields
  simp only [List.append_assoc] at old
  refine ⟨prep,prepEq,comp,compEq,programs,pht,pre,post,rows,pool,action,phtEq,preEq,postEq,rowsEq,poolEq,?_,old⟩
  let output := eagerBuffer (pht ++ (post ++ (rows ++ [pool]))) (fun i => source.byte i.val)
  change TypedGapInsertion.constructWithReuse reuse source before mode path = .ok output
  suffices equality : TypedGapInsertion.constructWithReuse reuse source before mode path =
      (fun _ => output) <$> GapInsertion.constructWithReuse reuse source before mode path by
    rw [equality,old]; rfl
  have rawChoose : backingFor reuse source before.image rw relro wi li ((prep.val.dynamicPlans.length+1)*16) =
      sourceBacking reuse source before mode path rw relro wi li := by rw [dSize,choose]
  have actualAlloc : insertionAllocation before.image dyn source.size
      ⟨rx.offset.val+rx.fileSize.val,rx.address.val+rx.fileSize.val,prep.val.pool.bytes.size,0⟩
      ⟨rw.offset.val-backingFor reuse source before.image rw relro wi li ((prep.val.dynamicPlans.length+1)*16),
        rw.address.val-backingFor reuse source before.image rw relro wi li ((prep.val.dynamicPlans.length+1)*16),
        (prep.val.dynamicPlans.length+1)*16,prep.val.dynamicPlans.length⟩ =
      sourceAllocation reuse source before mode path rx rw relro dyn wi li prep.val := by
    rw [rawChoose]; rfl
  simp only [xs,sourceFields,Bind.bind,Except.bind] at guardEq
  simp only [Bind.bind,Except.bind] at fieldsEq
  simp only [xs,sourceFields] at postEq
  simp only [TypedGapInsertion.constructWithReuse,GapInsertion.constructWithReuse,
    c.rxSelected,c.rwSelected,c.relroSelected,c.dynamicSelected,map_bind,map_pure]
  simp only [c.format,c.absent,prepEq,pSize,dSize,choose,c.rootSites,c.poolSite,
    guardEq,fieldsEq,postEq,poolEq,action,phtEq,List.append_assoc,Bind.bind,Except.bind,
    Pure.pure,Except.pure,output]
  rw [actualAlloc,compEq]
  simp only [rowsEq]


theorem construct_eq_of_prefix
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (action : GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
      (requestedDynamicSize before mode path) (sourceBacking reuse source before mode path rw relro wi li)
      before.image.programs = .ok (scalarProgramRows source before.image.order before.image.header
        ((sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps).take 17))) :
    TypedGapInsertion.constructWithReuse reuse source before mode path =
      GapInsertion.constructWithReuse reuse source before mode path := by
  obtain ⟨_,_,_,_,programs,pht,pre,post,rows,pool,built,phtEq,preEq,_,_,_,typed,old⟩ := construct_schedules c
  rw [typed,old]
  exact congrArg Except.ok (table_of_scalar_prefix source before.image.order before.image.header _ pre pht
    (post ++ (rows ++ [pool])) programs (Except.ok.inj (built.symm.trans action))
    (fun p m => c.scalarResources _ (List.mem_of_mem_take m)) (first_seventeen_support c) preEq phtEq)

theorem construct_success
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    ∃ target, TypedGapInsertion.constructWithReuse reuse source before mode path = .ok target := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,typed,_⟩ := construct_schedules c
  exact ⟨_,typed⟩
end ElfDenotation.TypedGapInsertion
