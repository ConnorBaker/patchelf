import GapInsertion
import GapProgramAction
import CheckedGapInsertion
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe GapInsertion

structure ProgramSchedule (size : Nat) where
  pht : List (Assignment size)
  suffix : List (Assignment size)

def ProgramSchedule.emit (source : Buffer) (writes : ProgramSchedule source.size) : Buffer :=
  eagerBuffer (writes.pht ++ writes.suffix) (fun i => source.byte i.val)

def scheduleWithReuse (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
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

def constructWithReuse (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String Buffer :=
  ProgramSchedule.emit source <$> scheduleWithReuse reuse source before mode path


def step (before : DirectBoundary.Boundary src) (request : Option (RequestedEffects.PathMode × Text))
    (watch : InsertionContext.Watch) : Except String
    (Σ dst : Buffer, {after : DirectBoundary.Boundary dst // DirectBoundary.readBoundary dst = .ok after ∧
      CheckedGapInsertion.Effect before after request watch}) := do
  let dst ← match request with
    | some (mode,path) => constructWithReuse true src before mode path
    | none => PathWindowEdit.removeFirst src before true
  let after ← MonadAttach.attach (DirectBoundary.readBoundary dst)
  let effect ← CheckedGapInsertion.certify before after.val request watch
  return ⟨dst,after.val,after.property,effect.down⟩

def realize (src : Buffer) (request : Option (RequestedEffects.PathMode × Text)) :
    Except String {dst : Buffer // ∃ (before : DirectBoundary.Boundary src) (after : DirectBoundary.Boundary dst)
      (watch : InsertionContext.Watch), DirectBoundary.readBoundary src = .ok before ∧
      InsertionContext.watch src before = .ok watch ∧ DirectBoundary.readBoundary dst = .ok after ∧
      CheckedGapInsertion.Effect before after request watch} := do
  let before ← MonadAttach.attach (DirectBoundary.readBoundary src)
  let watch ← MonadAttach.attach (InsertionContext.watch src before.val)
  let result ← step before.val request watch.val
  return ⟨result.1,before.val,result.2.val,watch.val,before.property,watch.property,
    result.2.property.1,result.2.property.2⟩

/-- Same independently source-elected watch survives BOTH transformations. -/
def roundTrip (src : Buffer) (mode : RequestedEffects.PathMode) (path : Text) :
    Except String {dst : Buffer // ∃ (before : DirectBoundary.Boundary src) (middle : Buffer)
      (mid : DirectBoundary.Boundary middle) (after : DirectBoundary.Boundary dst) (watch : InsertionContext.Watch),
      DirectBoundary.readBoundary src = .ok before ∧ InsertionContext.watch src before = .ok watch ∧
      DirectBoundary.readBoundary middle = .ok mid ∧ DirectBoundary.readBoundary dst = .ok after ∧
      CheckedGapInsertion.Effect before mid (some (mode,path)) watch ∧ CheckedGapInsertion.Effect mid after none watch ∧
      CheckedGapInsertion.entries after.image = CheckedGapInsertion.entries before.image} := do
  let before ← MonadAttach.attach (DirectBoundary.readBoundary src)
  let watch ← MonadAttach.attach (InsertionContext.watch src before.val)
  if absent : ((CheckedGapInsertion.entries before.val.image).all fun e => !(e.tag == 15 || e.tag == 29)) = true then
    let first ← step before.val (some (mode,path)) watch.val
    let second ← step first.2.val none watch.val
    have restored : CheckedGapInsertion.entries second.2.val.image = CheckedGapInsertion.entries before.val.image := by
      rw [second.2.property.2.ordered,first.2.property.2.ordered]
      exact InsertionInverse.remove_insert mode path (CheckedGapInsertion.entries before.val.image) absent
    return ⟨second.1,before.val,first.1,first.2.val,second.2.val,watch.val,
      before.property,watch.property,first.2.property.1,second.2.property.1,
      first.2.property.2,second.2.property.2,restored⟩
  else throw "roundtrip source must have no selected path"

end ElfDenotation.TypedGapInsertion
