import GapInsertion
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe
private def original (reuse : Bool) (source : Buffer) (before : DirectBoundary.Boundary source)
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
  let available := if reuse then prefixSlack source image rw relro wi li dynSize else 0
  let declaredAlignment := SectionVersions.field image.layout.sectionRow .alignment
  let backing := if reuse then
    AlignedBacking.amount rw.address.val dynSize available declaredAlignment else dynSize
  if reuse then
    require (declaredAlignment == 0 || 2 ^ Nat.log2 declaredAlignment == declaredAlignment)
      "DYNAMIC section alignment must be zero or a power of two"
    require (backing ≤ dynSize) "aligned DYNAMIC exceeds available backing budget"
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
  let locations : Object → Location
    | .pool => ⟨poolOff,poolVA,poolSize,0⟩
    | .dynamic => ⟨dynOff,dynVA,dynSize,edited.dynamicPlans.length⟩
    | .programs => ⟨image.header.phoff.val,0,image.programs.length*56,image.programs.length⟩
    | .sections => ⟨image.header.shoff.val,0,image.sections.rows.length*64,image.sections.rows.length⟩
    | .versions => ⟨0,0,0,0⟩ -- Path references derive version location directly from source, not allocation.
  let allocation : Allocation := ⟨locations,0,0,source.size,dyn⟩
  let component ← terminatedPathDynamic allocation before edited
  let (sym,got,sectionSym) ← PathWindowEdit.qualifiedSites source before
  let poolSectionSym ← PathWindowEdit.poolSectionSite source before
  let assignments := patchesWithBacking image rx rw relro ri wi li di sym got sectionSym poolSectionSym
    poolOff poolVA poolSize dynOff dynVA dynSize backing
  if 0 < slack then
    require (assignments.all fun pair => apart rw.offset.val slack pair.1 8)
      "control writes overlap reused interior"
  let fields ← assignments.mapM fun (off,value) => do
    require (value < 2^64) "word overflow"
    wireDemand source.size off 8 ((scalar64 image.order).symm (UInt64.ofNat value))
  let rows ← rowDemands source.size image.order (dynamic .elf64) dynOff component.wireRows
  let pool ← wireDemand source.size poolOff poolSize (fun i => edited.pool.bytes[i.val])
  return eagerBuffer (fields++rows++[pool]) (fun i => source.byte i.val)

private theorem check_positive (n : Nat) (test : Bool) (message : String)
    (next : Unit → Except String α) :
    (require (n == 0 || test) message >>= next) =
      (if 0 < n then require test message >>= next else next ()) := by
  cases n <;> rfl

private theorem bind_if (p : Prop) [Decidable p] (a b : Except String α) (f : α → Except String β) :
    ((if p then a else b) >>= f) = if p then a >>= f else b >>= f := by
  split <;> rfl

theorem unchanged (reuse : Bool) (before : DirectBoundary.Boundary source) :
    constructWithReuse reuse source before mode path = original reuse source before mode path := by
  cases reuse <;>
    simp only [constructWithReuse, placement, original, backingFor, insertionAllocation, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.sub_self,bind_assoc]
  all_goals
    refine bind_congr fun _ => ?_
    refine bind_congr fun _ => ?_
    iterate 4
      split
      case h_2 =>
        rename_i missing
        split
        case h_1 => rename_i present; exact (missing _ _ present).elim
        case h_2 => rfl
      rename_i present
      simp only [present]
    simp only [bind_assoc,pure_bind,check_positive,bind_if]
    rfl
#print axioms unchanged
end ElfDenotation.GapInsertion
