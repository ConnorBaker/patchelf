import PathWindowEdit
import PathPreparation
import SharedRealization
import AlignedBacking
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe

private def field := SectionVersions.field
def apart (a n b m : Nat) : Bool := decide (min (a+n) (b+m) ≤ max a b)

/-- Half-open spans are disjoint exactly when no byte belongs to both, including empty spans. -/
theorem apart_iff : apart a n b m = true ↔ ¬ ∃ i : Nat, a ≤ i ∧ i < a+n ∧ b ≤ i ∧ i < b+m := by
  simp only [apart, decide_eq_true_eq]
  constructor
  · rintro h ⟨i, ha, he, hb, hf⟩
    omega
  · intro h
    by_contra! overlap
    exact h ⟨max a b, by omega, by omega, by omega, by omega⟩

/-- Explicit narrow policy: unused zero bytes, outside all file-backed sections and PHT/SHT. -/
def freeGap (source : Buffer) (image : Image) (off size : Nat) : Bool :=
  off+size ≤ source.size && (List.range size).all (fun i => source.byte (off+i) == 0) &&
  apart off size 0 64 && apart off size image.header.phoff.val (image.programs.length*56) &&
  apart off size image.header.shoff.val (image.sections.rows.length*64) &&
  image.sections.rows.all (fun row => field row .kind == 8 ||
    apart off size (field row .offset) (field row .fileSize))

/-- The actual source-selected scalar updates, shared with resource reasoning. -/
def patchesWithBacking (image : Image) (rx rw relro : Program) (ri wi li di : Nat)
    (sym got sectionSym poolSectionSym poolOff poolVA poolSize dynOff dynVA dynSize backing : Nat) : List (Nat × Nat) :=
  let ph := fun i => image.header.phoff.val+56*i
  let sh := fun i => image.header.shoff.val+64*i
  let poolIndex := field image.layout.sectionRow .link
  let p := ph di
  let d := sh image.layout.binding.index
  let t := sh poolIndex
  let r := ph ri
  let w := ph wi
  let l := ph li
  let rxSize := rx.fileSize.val+poolSize
  [(r+32,rxSize),(r+40,rxSize),
    (w+8,rw.offset.val-backing),(w+16,rw.address.val-backing),(w+24,rw.physicalAddress.val-backing),
    (w+32,rw.fileSize.val+backing),(w+40,rw.memorySize.val+backing),
    (l+8,relro.offset.val-backing),(l+16,relro.address.val-backing),(l+24,relro.physicalAddress.val-backing),
    (l+32,relro.fileSize.val+backing),(l+40,relro.memorySize.val+backing),
    (p+8,dynOff),(p+16,dynVA),(p+24,dynVA),(p+32,dynSize),(p+40,dynSize),
    (d+16,dynVA),(d+24,dynOff),(d+32,dynSize),
    (t+16,poolVA),(t+24,poolOff),(t+32,poolSize),
    (sym,dynVA),(got,dynVA),(sectionSym,dynVA),(poolSectionSym,poolVA)]

def patches (image : Image) (rx rw relro : Program) (ri wi li di : Nat)
    (sym got sectionSym poolSectionSym poolOff poolVA poolSize dynOff dynVA dynSize : Nat) :=
  patchesWithBacking image rx rw relro ri wi li di sym got sectionSym poolSectionSym
    poolOff poolVA poolSize dynOff dynVA dynSize dynSize

/-- Reusable interior is zero, unowned, metadata-free and belongs to both RW and RELRO. -/
def prefixSlack (source : Buffer) (image : Image) (rw relro : Program) (wi li size : Nat) : Nat :=
  let limit := min size (min rw.fileSize.val (min rw.memorySize.val
    (min relro.fileSize.val relro.memorySize.val)))
  ((List.range limit).takeWhile fun i =>
    let off := rw.offset.val+i
    let va := rw.address.val+i
    freeGap source image off 1 &&
    image.sections.rows.all (fun row => !(field row .flags &&& 2 != 0) ||
      apart va 1 (field row .address) (field row .fileSize)) &&
    image.programs.zipIdx.all (fun (p,index) => index == wi || index == li ||
      (apart off 1 p.offset.val p.fileSize.val && apart va 1 p.address.val p.memorySize.val))).length

def backingFor (reuse : Bool) (source : Buffer) (image : Image) (rw relro : Program)
    (wi li size : Nat) : Nat :=
  if reuse then AlignedBacking.amount rw.address.val size (prefixSlack source image rw relro wi li size)
    (SectionVersions.field image.layout.sectionRow .alignment)
  else size

/-- Allocation used by the path interpreter and its source-side realization laws. -/
def insertionAllocation (image : Image) (dyn : Program)
    (fileSize : Nat) (pool dynamic : Location) : Allocation :=
  let locations : Object → Location
    | .pool => pool
    | .dynamic => dynamic
    | .programs => ⟨image.header.phoff.val,0,image.programs.length*56,image.programs.length⟩
    | .sections => ⟨image.header.shoff.val,0,image.sections.rows.length*64,image.sections.rows.length⟩
    | .versions => ⟨0,0,0,0⟩ -- Path references derive version location directly from source, not allocation.
  ⟨locations,0,0,fileSize,dyn⟩

/-- Selected roles, geometry and payloads of the two-gap ELF64 realization. -/
structure GapPlacement where
  rx : Program × Nat
  rw : Program × Nat
  relro : Program × Nat
  dynamicIndex : Nat
  backing : Nat
  dynamicSize : Nat
  dynamicOff : Nat
  dynamicRows : List NameOnly.RuntimeCore.Dynamic
  poolOff : Nat
  pool : Array UInt8
  fields : List (Nat × Nat)

def placement (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String GapPlacement := do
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
  return ⟨(rx,ri),(rw,wi),(relro,li),di,backing,dynSize,dynOff,component.wireRows,poolOff,edited.pool.bytes,assignments⟩


def constructWithReuse (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String Buffer := do
  let p ← placement reuse source before mode path
  let fields ← p.fields.mapM fun (off,value) => do
    require (value < 2^64) "word overflow"
    wireDemand source.size off 8 ((scalar64 before.image.order).symm (UInt64.ofNat value))
  let rows ← rowDemands source.size before.image.order (dynamic .elf64) p.dynamicOff p.dynamicRows
  let pool ← wireDemand source.size p.poolOff p.pool.size (fun i => p.pool[i.val])
  return eagerBuffer (fields++rows++[pool]) (fun i => source.byte i.val)

def construct (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String Buffer :=
  constructWithReuse false source before mode path

def constructReusing (source : Buffer) (before : DirectBoundary.Boundary source)
    (mode : RequestedEffects.PathMode) (path : Text) : Except String Buffer :=
  constructWithReuse true source before mode path

def compute (source : Buffer) (mode : RequestedEffects.PathMode) (path : Text) : Except String Buffer := do
  let before ← DirectBoundary.readBoundary source
  construct source before mode path
end ElfDenotation.GapInsertion
