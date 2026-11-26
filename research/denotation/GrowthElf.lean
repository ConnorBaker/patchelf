import GrowthCString
import GrowthRead
import GrowthReadLaws
import Strings
import Elf
import Init.Data.Vector.OfFn

/- Physical-growth candidate. This replaces the size-indexed discovery in this
experiment; it is not a second reader used as an oracle for the old one.
Every value below comes from spans in the same authoritative Buffer. Mutable
allocation values are kept out of the stable selector's read support.

gABI4.2 §§2,7.1–7.2,8.3:
https://gabi.xinuos.com/v42/elf/02-eheader.html
https://gabi.xinuos.com/v42/elf/07-pheader.html
https://gabi.xinuos.com/v42/elf/08-dynamic.html -/
namespace ElfDenotation.Growth
open ScalarDescriptionProbe

def r16 (offset : Nat) : GrowRead Nat := do
  let bytes ← GrowRead.readSpan (⟨offset⟩ : Span 2)
  return (scalar16 .little bytes).toNat

def r32 (offset : Nat) : GrowRead Nat := do
  let bytes ← GrowRead.readSpan (⟨offset⟩ : Span 4)
  return (scalar32 .little bytes).toNat

def r64 (offset : Nat) : GrowRead Nat := do
  let bytes ← GrowRead.readSpan (⟨offset⟩ : Span 8)
  return (scalar64 .little bytes).toNat

structure SegmentRef where
  (row kind flags fileOffset virtualAddress alignment : Nat)
  (fileSize memorySize : Span 8)
  deriving Repr, BEq, DecidableEq

structure SectionRef where
  (row kind : Nat)
  (address fileOffset size : Span 8)
  alignment : Nat
  deriving Repr, BEq, DecidableEq

structure DynamicRef where
  tag : Nat
  value : Span 8
  deriving Repr, BEq, DecidableEq

structure Layout where
  segments : Array SegmentRef
  sections : Array SectionRef
  dynamicEntries : Array DynamicRef
  dynamic : SegmentRef
  dynamicSize : Nat
  (strtab strsz runpath : Span 8)
  controls : Array (Nat × Nat)
  deriving Repr, BEq, DecidableEq

def uniqueValue (entries : Array DynamicRef) (tag : Nat) : Except String (Span 8) :=
  match (entries.filter (·.tag == tag)).toList with
  | [entry] => .ok entry.value
  | _ => .error s!"missing or duplicate dynamic tag {tag}"

def dynamicRefs (offset size : Nat) : GrowRead (Array DynamicRef) := do
  GrowRead.require (size % 16 == 0) "PT_DYNAMIC has fractional entry"
  let _ ← GrowRead.checkSpan (⟨offset⟩ : Span size)
  let mut result := #[]
  let mut ended := false
  for i in [:size/16] do
    let tag ← r64 (offset+i*16)
    if ended then
      let value ← r64 (offset+i*16+8)
      GrowRead.require (tag == 0 && value == 0) "nonzero dynamic entry after DT_NULL"
    else if tag == 0 then ended := true
    else result := result.push ⟨tag,⟨offset+i*16+8⟩⟩
  GrowRead.require ended "PT_DYNAMIC has no bounded DT_NULL"
  return result

/-- The existing sparse row interpretation, shared by global layout and the
changed-header table-relocation law. Mutable sizes remain references. -/
def programRefAt (row : Nat) : GrowRead SegmentRef := do
  return ⟨row,← r32 row,← r32 (row+4),← r64 (row+8),
    ← r64 (row+16),← r64 (row+48),⟨row+32⟩,⟨row+40⟩⟩

def programRefs (phoff phnum : Nat) : GrowRead (Array SegmentRef) := do
  let mut segments := #[]
  for i in [:phnum] do
    segments := segments.push (← programRefAt (phoff+i*56))
  return segments

def sectionRefAt (row : Nat) : GrowRead SectionRef := do
  return ⟨row,← r32 (row+4),⟨row+16⟩,⟨row+24⟩,⟨row+32⟩,← r64 (row+48)⟩

def sectionRefs (shoff shnum : Nat) : GrowRead (Array SectionRef) := do
  let mut sections := #[]
  for i in [:shnum] do
    sections := sections.push (← sectionRefAt (shoff+i*64))
  return sections

/-- The one stable selector. Actual mutable allocation values are observed
separately, through the returned spans into this same buffer. -/
def layout : GrowRead Layout := do
  let id ← GrowRead.readSpan (⟨0⟩ : Span 16)
  GrowRead.require (id 0 == 0x7f && id 1 == 0x45 && id 2 == 0x4c && id 3 == 0x46 &&
    id 4 == 2 && id 5 == 1 && id 6 == 1) "growth profile is ELF64LE version1"
  let kind ← r16 16
  let machine ← r16 18
  GrowRead.require ((kind == 2 || kind == 3) && (machine == 62 || machine == 183))
    "unsupported ELF kind/machine"
  GrowRead.require ((← r32 20) == 1 && (← r16 52) == 64) "invalid ELF header version/size"
  let phoff ← r64 32
  let shoff ← r64 40
  let phent ← r16 54
  let phnum ← r16 56
  let shent ← r16 58
  let shnum ← r16 60
  GrowRead.require (phent == 56 && phnum > 0 && phnum < 65535 &&
    shent == 64 && shnum > 0 && shnum < 65280) "unsupported extended/absent tables"
  let _ ← GrowRead.checkSpan (⟨phoff⟩ : Span (phnum*56))
  let _ ← GrowRead.checkSpan (⟨shoff⟩ : Span (shnum*64))
  let segments ← programRefs phoff phnum
  let dynamic ← match (segments.filter (·.kind == 2)).toList with
    | [segment] => pure segment
    | _ => GrowRead.fail "missing or duplicate PT_DYNAMIC"
  let dynamicSize ← r64 dynamic.fileSize.offset
  let entries ← dynamicRefs dynamic.fileOffset dynamicSize
  let strtab ← GrowRead.lift (uniqueValue entries 5)
  let strsz ← GrowRead.lift (uniqueValue entries 10)
  let runpath ← GrowRead.lift (uniqueValue entries 29)
  let sections ← sectionRefs shoff shnum
  return ⟨segments,sections,entries,dynamic,dynamicSize,strtab,strsz,runpath,
    #[(0,64),(phoff,phnum*56),(shoff,shnum*64),(dynamic.fileOffset,dynamicSize)]⟩

def SegmentRef.meaning (ref : SegmentRef) : GrowRead Segment := do
  return ⟨ref.kind,ref.flags,ref.fileOffset,ref.virtualAddress,
    ← r64 ref.fileSize.offset,← r64 ref.memorySize.offset⟩

def SectionRef.meaning (ref : SectionRef) : GrowRead Section := do
  return ⟨ref.kind,← r64 ref.address.offset,← r64 ref.fileOffset.offset,← r64 ref.size.offset⟩


def loadIndices (segments : Vector Segment n) : List (Fin n) :=
  (List.finRange n).filter fun i => segments[i].kind == 1

def ensureProp (p : Prop) [Decidable p] (message : String) : GrowRead (PLift p) :=
  GrowRead.lift (if h : p then .ok ⟨h⟩ else .error message)

def certified (result : Except String α) : Except String {value // result = .ok value} :=
  match result with
  | .ok value => .ok ⟨value,rfl⟩
  | .error error => .error error

def selectUnique (items : List α) (predicate : α → Bool) :
    Except String {value // value ∈ items ∧ predicate value = true} :=
  match selected : items.filter predicate with
  | [value] => .ok ⟨value,List.mem_filter.mp (by rw [selected]; simp)⟩
  | _ => .error "missing or ambiguous dynamic string section"

-- Length/index coherence is intrinsic, rather than repeated runtime tests in
-- the placement algorithm. These proofs depend on decoded values, not Buffer.
structure AllocationData (shape : Layout) where
  segments : Vector Segment shape.segments.size
  sections : Vector Section shape.sections.size
  (dynstrAddress dynstrOffset dynstrSize : Nat)
  dynstrSection : Fin shape.sections.size
  runpath : List UInt8
  aliases : Array (Nat × List UInt8)
  hasLoad : loadIndices segments ≠ []
  dynstrMapping : mapped segments.toArray dynstrAddress dynstrSize = .ok dynstrOffset
  sectionMatches :
    (sections[dynstrSection].kind == 3 && sections[dynstrSection].address == dynstrAddress &&
      sections[dynstrSection].fileOffset == dynstrOffset &&
      sections[dynstrSection].size ≥ dynstrSize) = true

structure Allocation where
  layout : Layout
  values : AllocationData layout

namespace Allocation
def segments (source : Allocation) : Array Segment := source.values.segments.toArray
def sections (source : Allocation) : Array Section := source.values.sections.toArray
def dynstrAddress (source : Allocation) : Nat := source.values.dynstrAddress
def dynstrOffset (source : Allocation) : Nat := source.values.dynstrOffset
def dynstrSize (source : Allocation) : Nat := source.values.dynstrSize
def dynstrSection (source : Allocation) : Nat := source.values.dynstrSection.val
def runpath (source : Allocation) : List UInt8 := source.values.runpath
def aliases (source : Allocation) : Array (Nat × List UInt8) := source.values.aliases

def lastLoadIndex (source : Allocation) : Fin source.layout.segments.size :=
  (loadIndices source.values.segments).getLast source.values.hasLoad
end Allocation

/-- The same source-checking loop used by allocationDataAt, named so its
successful execution can supply row bounds without a second validator. -/
def validateSegments (segments : Vector Segment n) : GrowRead Unit := do
  for segment in segments do
    GrowRead.require (segment.fileSize ≤ segment.memorySize &&
      segment.virtualAddress+segment.memorySize ≤ 2^64) "invalid segment sizes"
    let _ ← GrowRead.checkSpan (⟨segment.fileOffset⟩ : Span segment.fileSize)

def validateSections (sections : Vector Section n) : GrowRead Unit := do
  for sec in sections do
    if sec.kind != 8 then
      let _ ← GrowRead.checkSpan (⟨sec.fileOffset⟩ : Span sec.size)

def aliasesAt (entries : Array DynamicRef) (base size : Nat) : GrowRead (Array (Nat × List UInt8)) := do
  let mut aliases := #[]
  for entry in entries do
    if entry.tag == 1 || entry.tag == 14 || entry.tag == 15 || entry.tag == 29 then
      let index ← r64 entry.value.offset
      let text ← cstringAt base size index
      aliases := aliases.push (entry.tag,text)
  return aliases

/-- Actual ELF allocation and strings, read afresh through the stable layout.
No section-name, fixture address, file length, or request constant is used. -/
def allocationDataAt (shape : Layout) : GrowRead (AllocationData shape) := do
  let segments ← Vector.ofFnM fun i : Fin shape.segments.size => shape.segments[i].meaning
  let hasLoad ← ensureProp (loadIndices segments ≠ []) "no LOAD for allocation"
  validateSegments segments
  let dynamicBase ← GrowRead.lift
    (mapped segments.toArray shape.dynamic.virtualAddress shape.dynamicSize)
  GrowRead.require (dynamicBase == shape.dynamic.fileOffset)
    "PT_DYNAMIC physical and loaded virtual views disagree"
  let sections ← Vector.ofFnM fun i : Fin shape.sections.size => shape.sections[i].meaning
  validateSections sections
  let address ← r64 shape.strtab.offset
  let size ← r64 shape.strsz.offset
  GrowRead.require (size > 0) "empty dynamic string table"
  let mapping ← GrowRead.lift (certified (mapped segments.toArray address size))
  let base := mapping.val
  let selected ← GrowRead.lift (selectUnique (List.finRange shape.sections.size) fun i =>
    let sec := sections[i]
    sec.kind == 3 && sec.address == address && sec.fileOffset == base && sec.size ≥ size)
  let sectionIndex := selected.val
  let index ← r64 shape.runpath.offset
  let path ← cstringAt base size index
  GrowRead.require (shape.dynamicEntries.all fun e => e.tag != 0x7ffffffd && e.tag != 0x7fffffff)
    "unsupported AUXILIARY/FILTER consumer"
  let aliases ← aliasesAt shape.dynamicEntries base size
  return ⟨segments,sections,address,base,size,sectionIndex,path,aliases,hasLoad.down,
    mapping.property,selected.property.2⟩

def allocationAt (shape : Layout) : GrowRead Allocation :=
  (fun values => (⟨shape,values⟩ : Allocation)) <$> allocationDataAt shape

def observe : GrowRead Allocation := do
  let shape ← layout
  allocationAt shape

theorem allocationAt_layout (shape : Layout) (file : Buffer) (source : Allocation)
    (success : ((allocationAt shape).run file).value = .ok source) :
    source.layout = shape := by
  obtain ⟨values,_,same⟩ := GrowRead.value_map_success
    (fun values => (⟨shape,values⟩ : Allocation)) (allocationDataAt shape) file source success
  exact (congrArg Allocation.layout same).symm

theorem observe_layout (file : Buffer) (source : Allocation)
    (success : (observe.run file).value = .ok source) :
    (layout.run file).value = .ok source.layout := by
  obtain ⟨shape,selected,observed⟩ :=
    GrowRead.value_bind_success layout allocationAt file source success
  have same := allocationAt_layout shape file source observed
  simpa [same] using selected

end ElfDenotation.Growth
