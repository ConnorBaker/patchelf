import GapInsertion
import PathDynamicLaws
import RootReadbackLaws
import TLSMapping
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
  let dynOff := rw.offset.val-dynSize
  let dynVA := rw.address.val-dynSize
  let locations : Object → Location
    | .pool => ⟨poolOff,poolVA,poolSize,0⟩
    | .dynamic => ⟨dynOff,dynVA,dynSize,prepared.val.dynamicPlans.length⟩
    | .programs => ⟨before.image.header.phoff.val,0,before.image.programs.length*56,before.image.programs.length⟩
    | .sections => ⟨before.image.header.shoff.val,0,before.image.sections.rows.length*64,before.image.sections.rows.length⟩
    | .versions => ⟨0,0,0,0⟩
  let allocation : Allocation := ⟨locations,0,0,source.size,dyn⟩
  obtain ⟨component,rendered⟩ := PathDynamicLaws.terminatedDynamic_success allocation before prepared.val
    conditions.poolAddressWidth (by simpa only [allocation,locations,poolSize,poolSizeEq] using conditions.poolSizeWidth)
  let assignments := patches before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
    poolOff poolVA poolSize dynOff dynVA dynSize
  obtain ⟨fields,fieldsEq⟩ : ∃ fields, assignments.mapM (fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))) = .ok fields := by
    apply List.exists_mapM_eq_ok_iff.mpr
    rintro ⟨off,value⟩ member
    have bounds := conditions.scalarResources (off,value) (by
      simpa only [assignments,poolOff,poolVA,poolSize,dynOff,dynVA,dynSize,poolSizeEq,dynSizeEq] using member)
    exact ⟨⟨8,⟨off,bounds.2⟩,(scalar64 before.image.order).symm (UInt64.ofNat value)⟩,
      by simp [require,bounds.1,wireDemand,bounds.2]⟩
  have gapFits (off width : Nat) (gap : freeGap source before.image off width = true) : off+width ≤ source.size := by
    simp only [freeGap,Bool.and_eq_true,decide_eq_true_eq] at gap
    exact gap.1.1.1.1.1
  have gaps := conditions.gaps
  simp only [Bool.and_eq_true] at gaps
  have dynFits : dynOff+dynSize ≤ source.size := by
    simpa only [dynOff,dynSize,dynSizeEq] using gapFits _ _ gaps.2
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
  rw [← dynSizeEq] at affine
  rw [← dynSizeEq,← poolSizeEq] at free separate files memory
  rw [← poolSizeEq] at prefixBounds
  rw [← prepared.property.poolBytes] at prefixBytes
  simp only [construct,constructWithReuse, Bool.false_eq_true, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, conditions.format,conditions.absent,conditions.rxSelected,conditions.rwSelected,
    conditions.relroSelected,conditions.dynamicSelected,preparedEq,affine,free,prefixBounds,prefixBytes,
    require,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp only [separate,files,memory,↓reduceIte]
  change ∃ target, (do
    let component ← terminatedPathDynamic allocation before prepared.val
    let (sym,got,sectionSym) ← PathWindowEdit.qualifiedSites source before
    let poolSectionSym ← PathWindowEdit.poolSectionSite source before
    let fields ← (patches before.image rx rw relro ri wi li di sym got sectionSym poolSectionSym
      poolOff poolVA poolSize dynOff dynVA dynSize).mapM (fun (off,value) => do
        require (value < 2^64) "word overflow"
        wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value)))
    let rows ← rowDemands source.size before.image.order (dynamic .elf64) dynOff component.wireRows
    let pool ← wireDemand source.size poolOff poolSize (fun i => prepared.val.pool.bytes[i.val])
    pure (eagerBuffer (fields++rows++[pool]) (fun i => source.byte i.val))) = .ok target ∧ _
  simp only [rendered,conditions.rootSites,conditions.poolSite,Except.bind,Bind.bind]
  rw [show assignments.mapM _ = .ok fields from fieldsEq]
  simp only [rowsEq,poolEq,Pure.pure,Except.pure]
  refine ⟨_, rfl, by rw [eagerBuffer_eq], ?_⟩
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
