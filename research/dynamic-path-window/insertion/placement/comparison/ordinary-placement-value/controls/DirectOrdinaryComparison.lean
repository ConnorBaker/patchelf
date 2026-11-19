import TypedGapInsertion
namespace ElfDenotation.OrdinaryPlacementComparison
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe GapInsertion
open TypedGapInsertion

def archivedScalar (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String Buffer := do
  let image := before.image
  require (image.header.kind.val == 3 && image.header.machine.val == 183 &&
    image.header.phentsize.val == 56 && image.header.shentsize.val == 64) "ELF64 AArch64 DSO tables required"
  require (image.dynamic.rows.all (fun row => row.1.val != 15 && row.1.val != 29)) "source path must be absent"
  let [(rx,ri)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5)
    | throw "unique RX LOAD required"
  let [(rw,wi)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw "unique RW LOAD required"
  let [(relro,li)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552)
    | throw "unique GNU_RELRO required"
  let [(dyn,di)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2)
    | throw "unique DYNAMIC required"
  let prepared ← preparePath before (some (mode,path))
  let edited := prepared.val
  let poolOff := rx.offset.val+rx.fileSize.val
  let poolVA := rx.address.val+rx.fileSize.val
  let poolSize := edited.pool.bytes.size
  let dynSize := (edited.dynamicPlans.length+1)*16
  let declaredAlignment := SectionVersions.field image.layout.sectionRow .alignment
  let backing := backingFor reuse source image rw relro wi li dynSize
  require (!reuse || (declaredAlignment == 0 || 2 ^ Nat.log2 declaredAlignment == declaredAlignment))
    "DYNAMIC section alignment must be zero or a power of two"
  require (!reuse || backing ≤ dynSize) "aligned DYNAMIC exceeds available backing budget"
  let slack := dynSize-backing
  require (rx.fileSize.val == rx.memorySize.val && rw.offset.val ≥ backing && rw.address.val ≥ backing &&
    rw.physicalAddress.val ≥ backing && relro.offset.val == rw.offset.val &&
    relro.address.val == rw.address.val && relro.physicalAddress.val == rw.physicalAddress.val)
    "common file-backed affine gap profile required"
  let dynOff := rw.offset.val-backing
  let dynVA := rw.address.val-backing
  require (freeGap source image poolOff poolSize && freeGap source image dynOff backing)
    "unclaimed zero gaps unavailable"
  require (image.dynamic.pool.size ≤ edited.pool.bytes.size &&
    image.dynamic.pool.offset+image.dynamic.pool.size ≤ source.size) "source pool prefix bounds"
  require ((List.range image.dynamic.pool.size).all (fun i =>
    edited.pool.bytes[i]! == source.byte (image.dynamic.pool.offset+i))) "old pool prefix must remain exact"
  require (apart poolOff poolSize dynOff dynSize && apart poolVA poolSize dynVA dynSize)
    "new regions overlap"
  require (image.programs.all (fun p =>
    apart poolOff poolSize p.offset.val p.fileSize.val &&
    (if 0 < slack then p == rw || p == relro || apart dynOff dynSize p.offset.val p.fileSize.val
      else apart dynOff dynSize p.offset.val p.fileSize.val))) "gap overlaps declared program bytes"
  require (image.programs.all (fun p => p.kind.val != 1 ||
    (apart poolVA poolSize p.address.val p.memorySize.val &&
      (if 0 < slack then p == rw || apart dynVA dynSize p.address.val p.memorySize.val
        else apart dynVA dynSize p.address.val p.memorySize.val)))) "gap overlaps declared LOAD memory"
  let allocation := insertionAllocation image dyn source.size ⟨poolOff,poolVA,poolSize,0⟩
    ⟨dynOff,dynVA,dynSize,edited.dynamicPlans.length⟩
  let component ← terminatedPathDynamic allocation before edited
  let (sym,got,sectionSym) ← PathWindowEdit.qualifiedSites source before
  let poolSectionSym ← PathWindowEdit.poolSectionSite source before
  let assignments := patchesWithBacking image rx rw relro ri wi li di sym got sectionSym poolSectionSym
    poolOff poolVA poolSize dynOff dynVA dynSize backing
  require (slack == 0 || assignments.all fun pair => apart rw.offset.val slack pair.1 8)
    "control writes overlap reused interior"
  let fields ← assignments.mapM fun (off,value) => do
    require (value < 2^64) "word overflow"
    wireDemand source.size off 8 ((scalar64 image.order).symm (UInt64.ofNat value))
  let rows ← rowDemands source.size image.order (dynamic .elf64) dynOff component.wireRows
  let pool ← wireDemand source.size poolOff poolSize (fun i => edited.pool.bytes[i.val])
  return eagerBuffer (fields++rows++[pool]) (fun i => source.byte i.val)

def archivedTyped (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String (ProgramSchedule source.size) := do
  let image := before.image
  require (image.header.kind.val == 3 && image.header.machine.val == 183 &&
    image.header.phentsize.val == 56 && image.header.shentsize.val == 64) "ELF64 AArch64 DSO tables required"
  require (image.dynamic.rows.all (fun row => row.1.val != 15 && row.1.val != 29)) "source path must be absent"
  let [(rx,ri)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5)
    | throw "unique RX LOAD required"
  let [(rw,wi)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw "unique RW LOAD required"
  let [(relro,li)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552)
    | throw "unique GNU_RELRO required"
  let [(dyn,di)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2)
    | throw "unique DYNAMIC required"
  let prepared ← preparePath before (some (mode,path))
  let edited := prepared.val
  let poolOff := rx.offset.val+rx.fileSize.val
  let poolVA := rx.address.val+rx.fileSize.val
  let poolSize := edited.pool.bytes.size
  let dynSize := (edited.dynamicPlans.length+1)*16
  let declaredAlignment := SectionVersions.field image.layout.sectionRow .alignment
  let backing := backingFor reuse source image rw relro wi li dynSize
  require (!reuse || (declaredAlignment == 0 || 2 ^ Nat.log2 declaredAlignment == declaredAlignment))
    "DYNAMIC section alignment must be zero or a power of two"
  require (!reuse || backing ≤ dynSize) "aligned DYNAMIC exceeds available backing budget"
  let slack := dynSize-backing
  require (rx.fileSize.val == rx.memorySize.val && rw.offset.val ≥ backing && rw.address.val ≥ backing &&
    rw.physicalAddress.val ≥ backing && relro.offset.val == rw.offset.val &&
    relro.address.val == rw.address.val && relro.physicalAddress.val == rw.physicalAddress.val)
    "common file-backed affine gap profile required"
  let dynOff := rw.offset.val-backing
  let dynVA := rw.address.val-backing
  require (freeGap source image poolOff poolSize && freeGap source image dynOff backing)
    "unclaimed zero gaps unavailable"
  require (image.dynamic.pool.size ≤ edited.pool.bytes.size &&
    image.dynamic.pool.offset+image.dynamic.pool.size ≤ source.size) "source pool prefix bounds"
  require ((List.range image.dynamic.pool.size).all (fun i =>
    edited.pool.bytes[i]! == source.byte (image.dynamic.pool.offset+i))) "old pool prefix must remain exact"
  require (apart poolOff poolSize dynOff dynSize && apart poolVA poolSize dynVA dynSize)
    "new regions overlap"
  require (image.programs.all (fun p =>
    apart poolOff poolSize p.offset.val p.fileSize.val &&
    (if 0 < slack then p == rw || p == relro || apart dynOff dynSize p.offset.val p.fileSize.val
      else apart dynOff dynSize p.offset.val p.fileSize.val))) "gap overlaps declared program bytes"
  require (image.programs.all (fun p => p.kind.val != 1 ||
    (apart poolVA poolSize p.address.val p.memorySize.val &&
      (if 0 < slack then p == rw || apart dynVA dynSize p.address.val p.memorySize.val
        else apart dynVA dynSize p.address.val p.memorySize.val)))) "gap overlaps declared LOAD memory"
  let allocation := insertionAllocation image dyn source.size ⟨poolOff,poolVA,poolSize,0⟩
    ⟨dynOff,dynVA,dynSize,edited.dynamicPlans.length⟩
  let component ← terminatedPathDynamic allocation before edited
  let (sym,got,sectionSym) ← PathWindowEdit.qualifiedSites source before
  let poolSectionSym ← PathWindowEdit.poolSectionSite source before
  let assignments := patchesWithBacking image rx rw relro ri wi li di sym got sectionSym poolSectionSym
    poolOff poolVA poolSize dynOff dynVA dynSize backing
  require (slack == 0 || assignments.all fun pair => apart rw.offset.val slack pair.1 8)
    "control writes overlap reused interior"
  let _ ← assignments.mapM fun (off,value) => do
    require (value < 2^64) "word overflow"
    require (off+8 ≤ source.size) "allocated row exceeds complete output extent"
  let fields ← (assignments.drop 17).mapM fun (off,value) =>
    wireDemand source.size off 8 ((scalar64 image.order).symm (UInt64.ofNat value))
  let rows ← rowDemands source.size image.order (dynamic .elf64) dynOff component.wireRows
  let pool ← wireDemand source.size poolOff poolSize (fun i => edited.pool.bytes[i.val])
  let typed ← GapProgramAction.rows rx rw relro ri wi li di poolSize dynSize backing image.programs
  let pht ← rowDemands source.size image.order (program .elf64) image.header.phoff.val
    (typed.map (programValuesEquiv .elf64).symm)
  return ⟨pht,fields ++ (rows ++ [pool])⟩

def withPlacement (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) (finish : GapPlacement → Except String α) : Except String α := do
  let image := before.image
  require (image.header.kind.val == 3 && image.header.machine.val == 183 &&
    image.header.phentsize.val == 56 && image.header.shentsize.val == 64) "ELF64 AArch64 DSO tables required"
  require (image.dynamic.rows.all (fun row => row.1.val != 15 && row.1.val != 29)) "source path must be absent"
  let [(rx,ri)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 5)
    | throw "unique RX LOAD required"
  let [(rw,wi)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw "unique RW LOAD required"
  let [(relro,li)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 0x6474e552)
    | throw "unique GNU_RELRO required"
  let [(dyn,di)] := image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 2)
    | throw "unique DYNAMIC required"
  let prepared ← preparePath before (some (mode,path))
  let edited := prepared.val
  let poolOff := rx.offset.val+rx.fileSize.val
  let poolVA := rx.address.val+rx.fileSize.val
  let poolSize := edited.pool.bytes.size
  let dynSize := (edited.dynamicPlans.length+1)*16
  let declaredAlignment := SectionVersions.field image.layout.sectionRow .alignment
  let backing := backingFor reuse source image rw relro wi li dynSize
  require (!reuse || (declaredAlignment == 0 || 2 ^ Nat.log2 declaredAlignment == declaredAlignment))
    "DYNAMIC section alignment must be zero or a power of two"
  require (!reuse || backing ≤ dynSize) "aligned DYNAMIC exceeds available backing budget"
  let slack := dynSize-backing
  require (rx.fileSize.val == rx.memorySize.val && rw.offset.val ≥ backing && rw.address.val ≥ backing &&
    rw.physicalAddress.val ≥ backing && relro.offset.val == rw.offset.val &&
    relro.address.val == rw.address.val && relro.physicalAddress.val == rw.physicalAddress.val)
    "common file-backed affine gap profile required"
  let dynOff := rw.offset.val-backing
  let dynVA := rw.address.val-backing
  require (freeGap source image poolOff poolSize && freeGap source image dynOff backing)
    "unclaimed zero gaps unavailable"
  require (image.dynamic.pool.size ≤ edited.pool.bytes.size &&
    image.dynamic.pool.offset+image.dynamic.pool.size ≤ source.size) "source pool prefix bounds"
  require ((List.range image.dynamic.pool.size).all (fun i =>
    edited.pool.bytes[i]! == source.byte (image.dynamic.pool.offset+i))) "old pool prefix must remain exact"
  require (apart poolOff poolSize dynOff dynSize && apart poolVA poolSize dynVA dynSize)
    "new regions overlap"
  require (image.programs.all (fun p =>
    apart poolOff poolSize p.offset.val p.fileSize.val &&
    (if 0 < slack then p == rw || p == relro || apart dynOff dynSize p.offset.val p.fileSize.val
      else apart dynOff dynSize p.offset.val p.fileSize.val))) "gap overlaps declared program bytes"
  require (image.programs.all (fun p => p.kind.val != 1 ||
    (apart poolVA poolSize p.address.val p.memorySize.val &&
      (if 0 < slack then p == rw || apart dynVA dynSize p.address.val p.memorySize.val
        else apart dynVA dynSize p.address.val p.memorySize.val)))) "gap overlaps declared LOAD memory"
  let allocation := insertionAllocation image dyn source.size ⟨poolOff,poolVA,poolSize,0⟩
    ⟨dynOff,dynVA,dynSize,edited.dynamicPlans.length⟩
  let component ← terminatedPathDynamic allocation before edited
  let (sym,got,sectionSym) ← PathWindowEdit.qualifiedSites source before
  let poolSectionSym ← PathWindowEdit.poolSectionSite source before
  let assignments := patchesWithBacking image rx rw relro ri wi li di sym got sectionSym poolSectionSym
    poolOff poolVA poolSize dynOff dynVA dynSize backing
  require (slack == 0 || assignments.all fun pair => apart rw.offset.val slack pair.1 8)
    "control writes overlap reused interior"
  finish ⟨(rx,ri),(rw,wi),(relro,li),di,backing,dynSize,dynOff,component.wireRows,poolOff,edited.pool.bytes,assignments⟩

def scalarContinuation (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String Buffer :=
  withPlacement reuse source before mode path fun p => do
    let fields ← p.fields.mapM fun (off,value) => do
      require (value < 2^64) "word overflow"
      wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))
    let rows ← rowDemands source.size before.image.order (dynamic .elf64) p.dynamicOff p.dynamicRows
    let pool ← wireDemand source.size p.poolOff p.pool.size (fun i => p.pool[i.val])
    return eagerBuffer (fields++rows++[pool]) (fun i => source.byte i.val)

def typedContinuation (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String (ProgramSchedule source.size) :=
  withPlacement reuse source before mode path fun p => do
    let _ ← p.fields.mapM fun (off,value) => do
      require (value < 2^64) "word overflow"
      require (off+8 ≤ source.size) "allocated row exceeds complete output extent"
    let fields ← (p.fields.drop 17).mapM fun (off,value) =>
      wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))
    let rows ← rowDemands source.size before.image.order (dynamic .elf64) p.dynamicOff p.dynamicRows
    let pool ← wireDemand source.size p.poolOff p.pool.size (fun i => p.pool[i.val])
    let typed ← GapProgramAction.rows p.rx.1 p.rw.1 p.relro.1 p.rx.2 p.rw.2 p.relro.2 p.dynamicIndex p.pool.size p.dynamicSize p.backing before.image.programs
    let pht ← rowDemands source.size before.image.order (program .elf64) before.image.header.phoff.val
      (typed.map (programValuesEquiv .elf64).symm)
    return ⟨pht,fields ++ (rows ++ [pool])⟩

private theorem scalarContinuation_eq : @scalarContinuation = @archivedScalar := by
  funext reuse source before mode path
  unfold scalarContinuation withPlacement archivedScalar
  dsimp only

private theorem typedContinuation_eq : @typedContinuation = @archivedTyped := by
  funext reuse source before mode path
  unfold typedContinuation withPlacement archivedTyped
  dsimp only

theorem placement_bind (continuation : GapPlacement → Except String α) :
    (placement reuse source before mode path >>= continuation) =
    withPlacement reuse source before mode path continuation := by
  unfold placement withPlacement
  simp only [bind_assoc]
  congr!
  repeat' split <;> simp_all only [bind_assoc,pure_bind]
  all_goals congr!

theorem actual_scalar_eq : @GapInsertion.constructWithReuse = @archivedScalar := by
  rw [← scalarContinuation_eq]
  funext reuse source before mode path
  unfold GapInsertion.constructWithReuse scalarContinuation
  exact placement_bind _

theorem actual_typed_eq : @TypedGapInsertion.scheduleWithReuse = @archivedTyped := by
  rw [← typedContinuation_eq]
  funext reuse source before mode path
  unfold TypedGapInsertion.scheduleWithReuse typedContinuation
  exact placement_bind _

private def archivedTypedInsert : CheckedGapInsertion.Insert := fun before mode path =>
  ProgramSchedule.emit _ <$> archivedTyped true _ before mode path

private def archivedScalarInsert : CheckedGapInsertion.Insert := fun before mode path =>
  archivedScalar true _ before mode path

theorem typed_realize_eq : @TypedGapInsertion.realize = @CheckedGapInsertion.realizeWith archivedTypedInsert := by
  unfold archivedTypedInsert
  rw [← actual_typed_eq]
  rfl

theorem typed_roundTrip_eq : @TypedGapInsertion.roundTrip = @CheckedGapInsertion.roundTripWith archivedTypedInsert := by
  unfold archivedTypedInsert
  rw [← actual_typed_eq]
  rfl

theorem scalar_realize_eq : @CheckedGapInsertion.realize = @CheckedGapInsertion.realizeWith archivedScalarInsert := by
  unfold archivedScalarInsert
  rw [← actual_scalar_eq]
  rfl

theorem scalar_roundTrip_eq : @CheckedGapInsertion.roundTrip = @CheckedGapInsertion.roundTripWith archivedScalarInsert := by
  unfold archivedScalarInsert
  rw [← actual_scalar_eq]
  rfl

end ElfDenotation.OrdinaryPlacementComparison
