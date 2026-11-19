import GapInsertion
import PathDynamicLaws
import RootReadbackLaws
import TLSMapping
import InteriorSupport
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization DirectMetadata SharedDefinitionProbe UsefulConstruction

theorem prepare_absent (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text)
    (absent : before.image.dynamic.rows.all (fun row => row.1.val != 15 && row.1.val != 29) = true)
    (poolCode : before.image.dynamic.pool.size < 256^8) :
    ∃ prepared, preparePath before (some (mode,path)) = .ok prepared := by
  have empty : (before.image.dynamic.rows.filter fun row => pathTag row.1.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row member
    have noPath := List.all_eq_true.mp absent row member
    simpa only [Bool.and_eq_true,bne_iff_ne, pathTag,Bool.or_eq_true,beq_iff_eq,not_or] using noPath
  have one : (before.image.dynamic.rows.filter fun row => pathTag row.1.val).length ≤ 1 := by simp [empty]
  simp only [preparePath,one,require,poolCode,↓reduceDIte,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨_,rfl⟩

def requestedPoolSize (before : DirectBoundary.Boundary source) (mode : RequestedEffects.PathMode) (path : Text) : Nat :=
  before.image.dynamic.pool.size + textBytes (pathTexts (some (mode,path)))

def requestedDynamicSize (before : DirectBoundary.Boundary source) (mode : RequestedEffects.PathMode) (path : Text) : Nat :=
  ((DirectSpecification.pathMeaning (some (mode,path))
    (DirectSpecification.entriesMeaning before.image)).length+1)*16

/-- Independent source/profile checks and finite realization resources. All
coordinates and sizes below are computed from the source and requested meaning. -/
@[mk_iff] structure SourceConditions (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text)
    (rx rw relro dyn : Program) (ri wi li di sym got sectionSym poolSectionSym : Nat) : Prop where
  format : (before.image.header.kind.val == 3 && before.image.header.machine.val == 183 &&
    before.image.header.phentsize.val == 56 && before.image.header.shentsize.val == 64) = true
  absent : before.image.dynamic.rows.all (fun row => row.1.val != 15 && row.1.val != 29) = true
  rxSelected : before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5) = [(rx,ri)]
  rwSelected : before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6) = [(rw,wi)]
  relroSelected : before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552) = [(relro,li)]
  dynamicSelected : before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2) = [(dyn,di)]
  rootSites : PathWindowEdit.qualifiedSites source before = .ok (sym,got,sectionSym)
  poolSite : PathWindowEdit.poolSectionSite source before = .ok poolSectionSym
  affine : (rx.fileSize.val == rx.memorySize.val && rw.offset.val ≥ requestedDynamicSize before mode path &&
    rw.address.val ≥ requestedDynamicSize before mode path && rw.physicalAddress.val ≥ requestedDynamicSize before mode path &&
    relro.offset.val == rw.offset.val && relro.address.val == rw.address.val &&
    relro.physicalAddress.val == rw.physicalAddress.val) = true
  gaps : (freeGap source before.image (rx.offset.val+rx.fileSize.val) (requestedPoolSize before mode path) &&
    freeGap source before.image (rw.offset.val-requestedDynamicSize before mode path) (requestedDynamicSize before mode path)) = true
  poolPrefixBounds : (before.image.dynamic.pool.size ≤ requestedPoolSize before mode path &&
    before.image.dynamic.pool.offset+before.image.dynamic.pool.size ≤ source.size) = true
  poolPrefix : (List.range before.image.dynamic.pool.size).all (fun i =>
    (pathPoolPlan before (DynamicView.capturedView before) (some (mode,path))).bytes[i]! ==
      source.byte (before.image.dynamic.pool.offset+i)) = true
  regionsSeparate : (apart (rx.offset.val+rx.fileSize.val) (requestedPoolSize before mode path)
    (rw.offset.val-requestedDynamicSize before mode path) (requestedDynamicSize before mode path) &&
    apart (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
      (rw.address.val-requestedDynamicSize before mode path) (requestedDynamicSize before mode path)) = true
  fileWindows : before.image.programs.all (fun p =>
    apart (rx.offset.val+rx.fileSize.val) (requestedPoolSize before mode path) p.offset.val p.fileSize.val &&
    apart (rw.offset.val-requestedDynamicSize before mode path) (requestedDynamicSize before mode path)
      p.offset.val p.fileSize.val) = true
  memoryWindows : before.image.programs.all (fun p => p.kind.val != 1 ||
    (apart (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path) p.address.val p.memorySize.val &&
    apart (rw.address.val-requestedDynamicSize before mode path) (requestedDynamicSize before mode path)
      p.address.val p.memorySize.val)) = true
  poolAddressWidth : rx.address.val+rx.fileSize.val < 256^8
  poolSizeWidth : requestedPoolSize before mode path < 256^8
  scalarResources : ∀ pair ∈ patches before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
      (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
      (rw.offset.val-requestedDynamicSize before mode path) (rw.address.val-requestedDynamicSize before mode path)
      (requestedDynamicSize before mode path), pair.2 < 2^64 ∧ pair.1+8 ≤ source.size


private theorem mapM_member {input : List α} {output : List β} {f : α → Except String β}
    (built : input.mapM f = .ok output) (member : value ∈ output) :
    ∃ item ∈ input, f item = .ok value := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
  have facts := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp built)
  have bound : i < input.length := by omega
  exact ⟨input[i], List.getElem_mem bound, by simpa using facts.2 i bound hi⟩


/-- Source-computed backing policy; no emitted-file premise. -/
def sourceBacking (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) (rw relro : Program) (wi li : Nat) : Nat :=
  backingFor reuse source before.image rw relro wi li (requestedDynamicSize before mode path)

def sourceAllocation (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) (rx rw relro dyn : Program) (wi li : Nat)
    (edited : Edited) : Allocation :=
  let backing := sourceBacking reuse source before mode path rw relro wi li
  insertionAllocation before.image dyn source.size
    ⟨rx.offset.val+rx.fileSize.val,rx.address.val+rx.fileSize.val,edited.pool.bytes.size,0⟩
    ⟨rw.offset.val-backing,rw.address.val-backing,(edited.dynamicPlans.length+1)*16,edited.dynamicPlans.length⟩

@[mk_iff] structure PlacementConditions (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text)
    (rx rw relro dyn : Program) (ri wi li di sym got sectionSym poolSectionSym : Nat) : Prop where
  format : (before.image.header.kind.val == 3 && before.image.header.machine.val == 183 &&
    before.image.header.phentsize.val == 56 && before.image.header.shentsize.val == 64) = true
  absent : before.image.dynamic.rows.all (fun row => row.1.val != 15 && row.1.val != 29) = true
  rxSelected : before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5) = [(rx,ri)]
  rwSelected : before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6) = [(rw,wi)]
  relroSelected : before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552) = [(relro,li)]
  dynamicSelected : before.image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2) = [(dyn,di)]
  rootSites : PathWindowEdit.qualifiedSites source before = .ok (sym,got,sectionSym)
  poolSite : PathWindowEdit.poolSectionSite source before = .ok poolSectionSym
  affine : (rx.fileSize.val == rx.memorySize.val && rw.offset.val ≥ (sourceBacking reuse source before mode path rw relro wi li) &&
    rw.address.val ≥ (sourceBacking reuse source before mode path rw relro wi li) && rw.physicalAddress.val ≥ (sourceBacking reuse source before mode path rw relro wi li) &&
    relro.offset.val == rw.offset.val && relro.address.val == rw.address.val &&
    relro.physicalAddress.val == rw.physicalAddress.val) = true
  gaps : (freeGap source before.image (rx.offset.val+rx.fileSize.val) (requestedPoolSize before mode path) &&
    freeGap source before.image (rw.offset.val-(sourceBacking reuse source before mode path rw relro wi li)) (sourceBacking reuse source before mode path rw relro wi li)) = true
  poolPrefixBounds : (before.image.dynamic.pool.size ≤ requestedPoolSize before mode path &&
    before.image.dynamic.pool.offset+before.image.dynamic.pool.size ≤ source.size) = true
  poolPrefix : (List.range before.image.dynamic.pool.size).all (fun i =>
    (pathPoolPlan before (DynamicView.capturedView before) (some (mode,path))).bytes[i]! ==
      source.byte (before.image.dynamic.pool.offset+i)) = true
  regionsSeparate : (apart (rx.offset.val+rx.fileSize.val) (requestedPoolSize before mode path)
    (rw.offset.val-(sourceBacking reuse source before mode path rw relro wi li)) (requestedDynamicSize before mode path) &&
    apart (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
      (rw.address.val-(sourceBacking reuse source before mode path rw relro wi li)) (requestedDynamicSize before mode path)) = true
  fileWindows : before.image.programs.all (fun p =>
    apart (rx.offset.val+rx.fileSize.val) (requestedPoolSize before mode path) p.offset.val p.fileSize.val &&
    (if 0 < requestedDynamicSize before mode path-(sourceBacking reuse source before mode path rw relro wi li) then
      p == rw || p == relro || apart (rw.offset.val-(sourceBacking reuse source before mode path rw relro wi li)) (requestedDynamicSize before mode path) p.offset.val p.fileSize.val
      else apart (rw.offset.val-(sourceBacking reuse source before mode path rw relro wi li)) (requestedDynamicSize before mode path) p.offset.val p.fileSize.val)) = true
  memoryWindows : before.image.programs.all (fun p => p.kind.val != 1 ||
    (apart (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path) p.address.val p.memorySize.val &&
    (if 0 < requestedDynamicSize before mode path-(sourceBacking reuse source before mode path rw relro wi li) then
      p == rw || apart (rw.address.val-(sourceBacking reuse source before mode path rw relro wi li)) (requestedDynamicSize before mode path) p.address.val p.memorySize.val
      else apart (rw.address.val-(sourceBacking reuse source before mode path rw relro wi li)) (requestedDynamicSize before mode path) p.address.val p.memorySize.val))) = true
  poolAddressWidth : rx.address.val+rx.fileSize.val < 256^8
  poolSizeWidth : requestedPoolSize before mode path < 256^8
  scalarResources : ∀ pair ∈ patchesWithBacking before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
      (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
      (rw.offset.val-(sourceBacking reuse source before mode path rw relro wi li)) (rw.address.val-(sourceBacking reuse source before mode path rw relro wi li))
      (requestedDynamicSize before mode path) (sourceBacking reuse source before mode path rw relro wi li), pair.2 < 2^64 ∧ pair.1+8 ≤ source.size

  alignment : reuse = true → ((SectionVersions.field before.image.layout.sectionRow .alignment == 0) ||
    2 ^ Nat.log2 (SectionVersions.field before.image.layout.sectionRow .alignment) ==
      SectionVersions.field before.image.layout.sectionRow .alignment) = true
  budget : reuse = true → sourceBacking reuse source before mode path rw relro wi li ≤ requestedDynamicSize before mode path
  controls : 0 < requestedDynamicSize before mode path-sourceBacking reuse source before mode path rw relro wi li →
    (patchesWithBacking before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
      (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
      (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li)
      (rw.address.val-sourceBacking reuse source before mode path rw relro wi li)
      (requestedDynamicSize before mode path) (sourceBacking reuse source before mode path rw relro wi li)).all
      (fun pair => apart rw.offset.val (requestedDynamicSize before mode path-sourceBacking reuse source before mode path rw relro wi li) pair.1 8) = true


/-- One source-success inversion for external or aligned interior placement. -/
theorem construct_schedule (reuse : Bool)
    (conditions : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym) :
    ∃ prepared, preparePath before (some (mode,path)) = .ok prepared ∧
    ∃ component, terminatedPathDynamic (sourceAllocation reuse source before mode path rx rw relro dyn wi li prepared.val)
      before prepared.val = .ok component ∧
    ∃ fields, (patchesWithBacking before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
      (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) prepared.val.pool.bytes.size
      (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li)
      (rw.address.val-sourceBacking reuse source before mode path rw relro wi li)
      ((prepared.val.dynamicPlans.length+1)*16) (sourceBacking reuse source before mode path rw relro wi li)).mapM
      (fun (off,value) => do
        require (value < 2^64) "word overflow"
        wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok fields ∧
    ∃ rows, rowDemands source.size before.image.order (dynamic .elf64)
      (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li) component.wireRows = .ok rows ∧
    ∃ pool, wireDemand source.size (rx.offset.val+rx.fileSize.val) prepared.val.pool.bytes.size
      (fun i => prepared.val.pool.bytes[i.val]) = .ok pool ∧
    constructWithReuse reuse source before mode path = .ok (eagerBuffer
      (fields++rows++[pool]) (fun i => source.byte i.val)) ∧
    (eagerBuffer (fields++rows++[pool]) (fun i => source.byte i.val)).size = source.size := by

  have oldWidth : before.image.dynamic.pool.size < 256^8 := by
    have width := conditions.poolSizeWidth
    dsimp only [requestedPoolSize] at width
    omega
  obtain ⟨prepared,preparedEq⟩ := prepare_absent before mode path conditions.absent oldWidth
  have poolSizeEq : prepared.val.pool.bytes.size = requestedPoolSize before mode path :=
    prepared.property.pool_size
  have dynSizeEq : (prepared.val.dynamicPlans.length+1)*16 = requestedDynamicSize before mode path := by
    rw [prepared.property.count]
    rfl
  let poolOff := rx.offset.val+rx.fileSize.val
  let poolVA := rx.address.val+rx.fileSize.val
  let poolSize := prepared.val.pool.bytes.size
  let dynSize := (prepared.val.dynamicPlans.length+1)*16
  let backing := sourceBacking reuse source before mode path rw relro wi li
  let dynOff := rw.offset.val-backing
  let dynVA := rw.address.val-backing
  let locations : Object → Location
    | .pool => ⟨poolOff,poolVA,poolSize,0⟩
    | .dynamic => ⟨dynOff,dynVA,dynSize,prepared.val.dynamicPlans.length⟩
    | .programs => ⟨before.image.header.phoff.val,0,before.image.programs.length*56,before.image.programs.length⟩
    | .sections => ⟨before.image.header.shoff.val,0,before.image.sections.rows.length*64,before.image.sections.rows.length⟩
    | .versions => ⟨0,0,0,0⟩
  let allocation : Allocation := ⟨locations,0,0,source.size,dyn⟩
  obtain ⟨component,rendered⟩ := PathDynamicLaws.terminatedDynamic_success allocation before prepared.val
    conditions.poolAddressWidth (by simpa only [allocation,locations,poolSize,poolSizeEq] using conditions.poolSizeWidth)
  let assignments := patchesWithBacking before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
    poolOff poolVA poolSize dynOff dynVA dynSize backing
  obtain ⟨fields,fieldsEq⟩ : ∃ fields, assignments.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok fields := by
    apply List.exists_mapM_eq_ok_iff.mpr
    rintro ⟨off,value⟩ member
    have bounds := conditions.scalarResources (off,value) (by
      simpa only [assignments,poolOff,poolVA,poolSize,dynOff,dynVA,dynSize,backing,poolSizeEq,dynSizeEq] using member)
    exact ⟨⟨8,⟨off,bounds.2⟩,(scalar64 before.image.order).symm (UInt64.ofNat value)⟩,
      by simp [require,bounds.1,wireDemand,bounds.2]⟩
  have gapFits (off width : Nat) (gap : freeGap source before.image off width = true) : off+width ≤ source.size := by
    simp only [freeGap,Bool.and_eq_true,decide_eq_true_eq] at gap
    exact gap.1.1.1.1.1
  have gaps := conditions.gaps
  simp only [Bool.and_eq_true] at gaps
  have offsetBound : backing ≤ rw.offset.val := by
    have affine := conditions.affine
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at affine
    exact affine.1.1.1.1.1.2
  have interiorBound : requestedDynamicSize before mode path-backing ≤
      prefixSlack source before.image rw relro wi li (requestedDynamicSize before mode path) := by
    cases reuse
    · simp only [backing,sourceBacking,backingFor,Bool.false_eq_true,↓reduceIte,Nat.sub_self]
      exact Nat.zero_le _
    · exact AlignedBacking.interior_bound
  have dynFits : dynOff+dynSize ≤ source.size := by
    have fits := dynamic_fits_source offsetBound interiorBound gaps.2
    simpa only [dynOff,dynSize,dynSizeEq] using fits
  have poolFits : poolOff+poolSize ≤ source.size := by
    simpa only [poolOff,poolSize,poolSizeEq] using gapFits _ _ gaps.1
  have count : component.wireRows.length = prepared.val.dynamicPlans.length+1 := component.wireRows_length
  obtain ⟨rows,rowsEq⟩ := rowDemands_success source.size before.image.order (dynamic .elf64) dynOff
    component.wireRows (by simpa only [count,show rowSize (dynamic .elf64) = 16 from rfl] using dynFits)
  have poolEq : wireDemand source.size poolOff poolSize (fun i => prepared.val.pool.bytes[i.val]) =
      .ok ⟨poolSize,⟨poolOff,poolFits⟩,(fun i => prepared.val.pool.bytes[i.val])⟩ := by
    simp only [wireDemand,poolFits,↓reduceDIte]
  have affine := conditions.affine
  have free := conditions.gaps
  have prefixBounds := conditions.poolPrefixBounds
  have prefixBytes := conditions.poolPrefix
  have separate := conditions.regionsSeparate
  have files := conditions.fileWindows
  have memory := conditions.memoryWindows

  simp only [← dynSizeEq,← poolSizeEq] at free separate files memory
  rw [← poolSizeEq] at prefixBounds
  rw [← prepared.property.poolBytes] at prefixBytes
  have aligned := conditions.alignment
  have budget := conditions.budget
  have controls := conditions.controls
  have chooseBacking : backingFor reuse source before.image rw relro wi li
      ((prepared.val.dynamicPlans.length+1)*16) = backing := by
    rw [dynSizeEq]
    rfl
  have bounded : reuse = true → backing ≤ dynSize := by
    intro chosen
    simpa only [dynSize,dynSizeEq] using budget chosen
  have alignedOk : (!reuse || (SectionVersions.field before.image.layout.sectionRow .alignment == 0 ||
      2 ^ Nat.log2 (SectionVersions.field before.image.layout.sectionRow .alignment) ==
        SectionVersions.field before.image.layout.sectionRow .alignment)) = true := by
    cases chosen : reuse
    · rfl
    · simpa only [chosen,Bool.not_true,Bool.false_or] using aligned chosen
  have budgetOk : (!reuse || decide (backing ≤ ((prepared.val.dynamicPlans.length+1)*16))) = true := by
    cases chosen : reuse
    · rfl
    · simpa only [chosen,Bool.not_true,Bool.false_or,decide_eq_true_eq,dynSize] using bounded chosen
  have controlsOk : (dynSize-backing == 0 ||
      assignments.all fun pair => apart rw.offset.val (dynSize-backing) pair.1 8) = true := by
    by_cases empty : dynSize-backing = 0
    · simp only [empty,beq_self_eq_true,Bool.true_or]
    · have positive : 0 < dynSize-backing := by omega
      have checked := controls (by simpa only [dynSize,dynSizeEq,backing] using positive)
      have checked' : (assignments.all fun pair => apart rw.offset.val (dynSize-backing) pair.1 8) = true := by
        simpa only [assignments,poolOff,poolVA,poolSize,poolSizeEq,dynSize,dynSizeEq,dynOff,dynVA,backing] using checked
      simp only [checked',Bool.or_true]
  refine ⟨prepared,preparedEq,component,rendered,fields,fieldsEq,rows,rowsEq,
    ⟨poolSize,⟨poolOff,poolFits⟩,fun i => prepared.val.pool.bytes[i.val]⟩,poolEq,?_,by rw [eagerBuffer_eq]⟩
  simp only [show sourceBacking reuse source before mode path rw relro wi li = backing from rfl] at affine free separate files memory
  simp only [constructWithReuse,placement,conditions.format,conditions.absent,conditions.rxSelected,conditions.rwSelected,
    conditions.relroSelected,conditions.dynamicSelected,preparedEq,require,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp only [chooseBacking]
  simp only [alignedOk,budgetOk,affine,free,separate,files,memory,prefixBounds,prefixBytes,↓reduceIte]
  let rawBacking := backingFor reuse source before.image rw relro wi li dynSize
  have actualAlloc : insertionAllocation before.image dyn source.size ⟨poolOff,poolVA,poolSize,0⟩
      ⟨rw.offset.val-rawBacking,rw.address.val-rawBacking,dynSize,prepared.val.dynamicPlans.length⟩ =
      allocation := by
    dsimp only [rawBacking,dynSize]
    rw [chooseBacking]
    rfl
  rw [actualAlloc,rendered]
  simp only [conditions.rootSites,conditions.poolSite]
  simp only [assignments,poolOff,poolVA,dynOff,dynVA,poolSize,dynSize] at fieldsEq controlsOk
  rw [ite_eq_left controlsOk]
  simp only [require,Bind.bind,Except.bind,Pure.pure,Except.pure] at fieldsEq
  simp only [fieldsEq]
  simp only [dynOff,poolOff,poolSize] at rowsEq poolEq
  rw [rowsEq,poolEq]


/-- Compatibility specialization; external placement uses the same inversion. -/
theorem SourceConditions.placement
    (c : SourceConditions source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym) :
    PlacementConditions false source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym := by
  refine ⟨c.format,c.absent,c.rxSelected,c.rwSelected,c.relroSelected,c.dynamicSelected,
    c.rootSites,c.poolSite,c.affine,c.gaps,c.poolPrefixBounds,c.poolPrefix,c.regionsSeparate,
    ?_,?_,c.poolAddressWidth,c.poolSizeWidth,c.scalarResources,?_,?_,?_⟩
  · simpa only [sourceBacking,backingFor,Bool.false_eq_true,↓reduceIte,Nat.sub_self,Nat.lt_irrefl] using c.fileWindows
  · simpa only [sourceBacking,backingFor,Bool.false_eq_true,↓reduceIte,Nat.sub_self,Nat.lt_irrefl] using c.memoryWindows
  · intro impossible; cases impossible
  · intro impossible; cases impossible
  · simp only [sourceBacking,backingFor,Bool.false_eq_true,↓reduceIte,Nat.sub_self,Nat.lt_irrefl]
    exact fun impossible => False.elim impossible

/-- Source-only byte compatibility on every mapped span elected by the caller.
This is sufficient for this realization, not necessary for all role assignments. -/
theorem construct_payload
    (conditions : SourceConditions source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym) :
    ∃ target, construct source before mode path = .ok target ∧ target.size = source.size ∧
      ∀ (observed : Nat → Prop),
        (∀ point, observed point → ∃ p ∈ before.image.programs,
          p.offset.val ≤ point ∧ point < p.offset.val+p.fileSize.val) →
        (∀ pair ∈ patches before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
          (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
          (rw.offset.val-requestedDynamicSize before mode path) (rw.address.val-requestedDynamicSize before mode path)
          (requestedDynamicSize before mode path), ∀ i : Fin 8, observed (pair.1+i.val) →
            (scalar64 before.image.order).symm (UInt64.ofNat pair.2) i = source.byte (pair.1+i.val)) →
        ∀ point, point < source.size → observed point → target.byte point = source.byte point := by
  obtain ⟨prepared,preparedEq,component,_rendered,fields,fieldsEq,rows,rowsEq,pool,poolEq,built,sizeEq⟩ :=
    construct_schedule false conditions.placement
  have poolSizeEq : prepared.val.pool.bytes.size = requestedPoolSize before mode path := prepared.property.pool_size
  have dynSizeEq : (prepared.val.dynamicPlans.length+1)*16 = requestedDynamicSize before mode path := by
    rw [prepared.property.count]; rfl
  let poolOff := rx.offset.val+rx.fileSize.val
  let poolVA := rx.address.val+rx.fileSize.val
  let poolSize := prepared.val.pool.bytes.size
  let dynSize := (prepared.val.dynamicPlans.length+1)*16
  let dynOff := rw.offset.val-dynSize
  let dynVA := rw.address.val-dynSize
  let assignments := patches before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
    poolOff poolVA poolSize dynOff dynVA dynSize
  have count : component.wireRows.length = prepared.val.dynamicPlans.length+1 := component.wireRows_length
  simp only [sourceBacking,backingFor,Bool.false_eq_true,↓reduceIte] at fieldsEq
  rw [← dynSizeEq] at fieldsEq
  change assignments.mapM (fun (off,value) => do
    require (value < 2^64) "word overflow"
    wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok fields at fieldsEq
  change rowDemands source.size before.image.order (dynamic .elf64)
    (rw.offset.val-requestedDynamicSize before mode path) component.wireRows = .ok rows at rowsEq
  rw [← dynSizeEq] at rowsEq
  have poolFits : poolOff+poolSize ≤ source.size := by
    have gaps := conditions.gaps
    simp only [Bool.and_eq_true] at gaps
    have gap := gaps.1
    simp only [freeGap,Bool.and_eq_true,decide_eq_true_eq] at gap
    simpa only [poolOff,poolSize,poolSizeEq] using gap.1.1.1.1.1
  change wireDemand source.size poolOff poolSize (fun i => prepared.val.pool.bytes[i.val]) = .ok pool at poolEq
  simp only [wireDemand,poolFits,↓reduceDIte,Except.ok.injEq] at poolEq
  rw [← poolEq] at built sizeEq
  refine ⟨_,built,sizeEq,?_⟩
  intro observed covered scalars point old elected
  obtain ⟨program, member, lo, hi⟩ := covered point elected
  have windows := List.all_eq_true.mp conditions.fileWindows program member
  simp only [Bool.and_eq_true] at windows
  have poolApart : point < poolOff ∨ poolOff+poolSize ≤ point := by
    have separated := windows.1
    simp only [apart, decide_eq_true_eq] at separated
    dsimp only [poolOff, poolSize]
    rw [poolSizeEq]
    omega
  have dynApart : point < dynOff ∨ dynOff+dynSize ≤ point := by
    have separated := windows.2
    simp only [apart, decide_eq_true_eq] at separated
    dsimp only [dynOff, dynSize]
    rw [dynSizeEq]
    omega
  rw [eagerBuffer_eq]
  suffices frame : applyAssignments
      (fields++rows++[⟨poolSize,⟨poolOff,poolFits⟩,fun i => prepared.val.pool.bytes[i.val]⟩])
      (fun i => source.byte i.val) ⟨point,old⟩ = source.byte point by
    simpa only [Buffer.byte,old,↓reduceDIte] using frame
  apply RowAgreement.protected_byte
  intro write written j atPoint
  have index := congrArg Fin.val atPoint
  dsimp only [Field.index] at index
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at written
  rcases written with (written | written) | same
  · obtain ⟨⟨off,value⟩, sourceMember, built⟩ := mapM_member fieldsEq written
    have bounds := conditions.scalarResources (off,value) (by
      simpa only [assignments,poolOff,poolVA,poolSize,dynOff,dynVA,dynSize,poolSizeEq,dynSizeEq] using sourceMember)
    simp only [require,bounds.1,Bind.bind,Except.bind,wireDemand,bounds.2,↓reduceDIte] at built
    cases built
    have sourceMember' := sourceMember
    simp only [assignments,poolOff,poolVA,poolSize,dynOff,dynVA,dynSize,poolSizeEq,dynSizeEq] at sourceMember'
    have hit := scalars (off,value) sourceMember' j (by simpa only [← index] using elected)
    simpa only [index] using hit
  · have metadata := (List.mapM_eq_ok_iff_forall₂.mp rowsEq).imp
      (fun _ _ built => row_fields built)
    have span := (rows_separate component.wireRows rows metadata).2 write written
    have bound := j.isLt
    rw [count] at span
    change _ ∧ _ ≤ dynOff+(prepared.val.dynamicPlans.length+1)*16 ∧ _ at span
    dsimp only [dynSize] at dynApart
    omega
  · subst write
    change poolOff+j.val = point at index
    have bound : j.val < poolSize := j.isLt
    omega

theorem construct_success
    (conditions : SourceConditions source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym) :
    ∃ target, construct source before mode path = .ok target := by
  obtain ⟨target, built, _⟩ := construct_payload conditions
  exact ⟨target, built⟩

/-- Finite source check; overlapping scalar writes need equal bytes, not disjoint ranges. -/
def scalarCompatible (source : Buffer) (order : ByteOrder) (fields : List (Nat × Nat))
    (offset width : Nat) : Bool :=
  fields.all fun (off,value) => (List.finRange 8).all fun i =>
    if offset ≤ off+i.val ∧ off+i.val < offset+width then
      (scalar64 order).symm (UInt64.ofNat value) i == source.byte (off+i.val)
    else true

theorem construct_extent
    (conditions : SourceConditions source before mode path rx rw relro dyn ri wi li di sym got sectionSym poolSectionSym)
    (extent : Extent source before.image.programs)
    (accepted : scalarCompatible source before.image.order
      (patches before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
        (rx.offset.val+rx.fileSize.val) (rx.address.val+rx.fileSize.val) (requestedPoolSize before mode path)
        (rw.offset.val-requestedDynamicSize before mode path) (rw.address.val-requestedDynamicSize before mode path)
        (requestedDynamicSize before mode path)) extent.offset extent.size = true) :
    ∃ target, construct source before mode path = .ok target ∧
      ∀ i : Fin extent.size, target.byte (extent.offset+i.val) = source.byte (extent.offset+i.val) := by
  obtain ⟨target,built,_,frame⟩ := construct_payload conditions
  obtain ⟨selected,selectedEq,offsetEq⟩ := TLSMapping.extent_selected extent
  have selectedMem : selected ∈ before.image.programs.filter
      (SharedLoadGeometry.candidate extent.address extent.size) := by rw [selectedEq]; simp
  obtain ⟨member,selectedFacts⟩ := List.mem_filter.mp selectedMem
  simp only [SharedLoadGeometry.candidate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at selectedFacts
  refine ⟨target,built,?_⟩
  intro i
  apply frame (fun point => extent.offset ≤ point ∧ point < extent.offset+extent.size)
  · intro point supported
    exact ⟨selected,member,by omega,by omega⟩
  · intro pair pairMem j supported
    have checked := List.all_eq_true.mp
      (List.all_eq_true.mp accepted pair pairMem) j (List.mem_finRange j)
    simpa [supported] using checked
  · have := extent.fits
    have := i.isLt
    omega
  · have := i.isLt
    exact ⟨by omega,by omega⟩

end ElfDenotation.GapInsertion
