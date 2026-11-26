import GrowthElf
import GrowthReadLaws

namespace ElfDenotation.Growth
open ScalarDescriptionProbe

def alignUp (value alignment : Nat) : Nat :=
  (value+alignment-1)/alignment*alignment

structure Placement where
  loadIndex : Nat
  load : Segment
  loadRef : SegmentRef
  sectionRef : SectionRef
  padding : Nat
  deriving Repr, BEq, DecidableEq

def Placement.fileOffset (p : Placement) (file : Buffer) : Nat := file.size+p.padding
def Placement.address (p : Placement) (file : Buffer) : Nat :=
  p.load.virtualAddress + (p.fileOffset file-p.load.fileOffset)

def poolSize (source : Allocation) (request : ByteString) : Nat :=
  source.dynstrSize+request.data.length+1

def Placement.loadSize (p : Placement) (file : Buffer) (source : Allocation)
    (request : ByteString) : Nat := p.fileOffset file+poolSize source request-p.load.fileOffset

def choosePlacement (file : Buffer) (source : Allocation) : Placement :=
  let index := source.lastLoadIndex
  let load := source.values.segments[index]
  let ref := source.layout.segments[index]
  let sec := source.layout.sections[source.values.dynstrSection]
  let maxEnd := (source.segments.filter (·.kind == 1)).foldl
    (fun value s => max value (s.virtualAddress+s.memorySize)) 0
  let minimum := max (load.virtualAddress+(file.size-load.fileOffset)) (alignUp maxEnd 4096)
  let address := alignUp minimum (max 1 sec.alignment)
  let offset := load.fileOffset+(address-load.virtualAddress)
  ⟨index.val,load,ref,sec,offset-file.size⟩

structure RawWord where
  target : Span 8
  value : Nat
  deriving Repr, BEq, DecidableEq

def metadata (file : Buffer) (source : Allocation) (request : ByteString)
    (p : Placement) : List RawWord :=
  [⟨p.loadRef.fileSize,p.loadSize file source request⟩,
   ⟨p.loadRef.memorySize,p.loadSize file source request⟩,
   ⟨source.layout.strtab,p.address file⟩,
   ⟨source.layout.strsz,poolSize source request⟩,
   ⟨source.layout.runpath,source.dynstrSize⟩,
   ⟨p.sectionRef.address,p.address file⟩,
   ⟨p.sectionRef.fileOffset,p.fileOffset file⟩,
   ⟨p.sectionRef.size,poolSize source request⟩]

def RawWord.Apart (a b : RawWord) : Prop :=
  a.target.offset+8 ≤ b.target.offset ∨ b.target.offset+8 ≤ a.target.offset
instance (a b : RawWord) : Decidable (a.Apart b) :=
  inferInstanceAs (Decidable (a.target.offset+8 ≤ b.target.offset ∨ b.target.offset+8 ≤ a.target.offset))

-- Frame the SAME semantic observers used by allocationAt. Adding an observed
-- field to SegmentRef/SectionRef.meaning automatically extends this support.
-- Exclude changed roles by table index/tag, never by physical offset.
def unchangedAt (shape : Layout) (loadIndex sectionIndex : Nat) :
    GrowRead (List Segment × List Section × List (Nat × Nat)) := do
  let segments ← (shape.segments.toList.zipIdx.filter (fun pair => pair.2 != loadIndex)).mapM
    (fun pair => pair.1.meaning)
  let sections ← (shape.sections.toList.zipIdx.filter (fun pair => pair.2 != sectionIndex)).mapM
    (fun pair => pair.1.meaning)
  let dynamic ← (shape.dynamicEntries.toList.filter
    (fun entry => entry.tag != 5 && entry.tag != 10 && entry.tag != 29)).mapM
    (fun entry => do return (entry.tag,← r64 entry.value.offset))
  return (segments,sections,dynamic)

/- Source-only placement admission. In addition to logical mapping, the named
4KiB profile requires ordered LOADs, original page/advertised alignment and a
fresh pool beyond every old rounded LOAD end. It does not assert full external
loader adequacy. Mapping the old physical trailer at fresh virtual addresses
is an explicit allowed change; no source bytes are discarded. -/
@[mk_iff growth_admission_iff]
structure Admission (file : Buffer) (source : Allocation) (request : ByteString)
    (p : Placement) : Prop where
  loadKind : p.load.kind = 1
  readable : p.load.flags &&& 4 = 4
  noBSS : p.load.fileSize = p.load.memorySize
  loadFileBound : p.load.fileOffset+p.load.fileSize ≤ file.size
  poolBound : source.dynstrOffset+source.dynstrSize ≤ file.size
  lastLoad : (source.segments.toList.filter (·.kind == 1)).getLast? = some p.load
  loadOrder : (source.segments.toList.filter (·.kind == 1)).Pairwise
    (fun a b => a.virtualAddress ≤ b.virtualAddress)
  maximalEnd : ∀ s ∈ source.segments.toList, s.kind = 1 →
    s.virtualAddress+s.memorySize ≤ p.load.virtualAddress+p.load.memorySize
  freshPages : ∀ s ∈ source.segments.toList, s.kind = 1 →
    alignUp (s.virtualAddress+s.memorySize) 4096 ≤ p.address file
  originalAlignment : ∀ s ∈ source.layout.segments.toList, s.kind = 1 →
    s.virtualAddress % 4096 = s.fileOffset % 4096 ∧
      (s.alignment ≤ 1 ∨ ((s.alignment &&& (s.alignment-1)) = 0 ∧
        s.virtualAddress % s.alignment = s.fileOffset % s.alignment))
  sectionAlignment : p.sectionRef.alignment ≤ 1 ∨
    p.address file % p.sectionRef.alignment = 0
  virtualBound : p.load.virtualAddress+p.loadSize file source request ≤ 2^64
  allocationBudget : p.padding+poolSize source request ≤ 16*1024*1024
  wordsBound : ∀ word ∈ metadata file source request p,
    word.target.offset+8 ≤ file.size ∧ word.value < 2^64
  wordsApart : (metadata file source request p).Pairwise RawWord.Apart
  oldPoolApart : ∀ word ∈ metadata file source request p,
    word.target.offset+8 ≤ source.dynstrOffset ∨
      source.dynstrOffset+source.dynstrSize ≤ word.target.offset
  valuesReadable : ((unchangedAt source.layout p.loadIndex source.dynstrSection).run file).value.isOk = true
  valuesFrame : ∀ i ∈ ((unchangedAt source.layout p.loadIndex source.dynstrSection).run file).support,
    ∀ word ∈ metadata file source request p,
      i < word.target.offset ∨ word.target.offset+8 ≤ i
  layoutFrame : ∀ i ∈ (layout.run file).support,
    ∀ word ∈ metadata file source request p,
      i < word.target.offset ∨ word.target.offset+8 ≤ i

instance (file : Buffer) (source : Allocation) (request : ByteString) (p : Placement) :
    Decidable (Admission file source request p) :=
  decidable_of_iff' _ (growth_admission_iff file source request p)

structure Plan (file : Buffer) where
  source : Allocation
  request : ByteString
  observed : (observe.run file).value = .ok source
  admitted : Admission file source request (choosePlacement file source)

def Plan.placement (p : Plan file) : Placement := choosePlacement file p.source

def Supported (file : Buffer) (request : ByteString) : Prop :=
  ∃ source, (observe.run file).value = .ok source ∧
    Admission file source request (choosePlacement file source)

def plan (file : Buffer) (request : ByteString) : Except String (Plan file) :=
  match observed : (observe.run file).value with
  | .error error => .error error
  | .ok source =>
    if admitted : Admission file source request (choosePlacement file source) then
      .ok ⟨source,request,observed,admitted⟩
    else .error "growth admission failed (noBSS, page/alignment, bounds, or metadata frame)"

def Plan.patches (p : Plan file) : List (WordPatch file.size) :=
  (metadata file p.source p.request p.placement).attach.map fun word =>
    ⟨⟨word.val.target.offset,(p.admitted.wordsBound word.val word.property).1⟩,
      UInt64.ofNat word.val.value⟩

def Plan.suffix (p : Plan file) : List UInt8 :=
  List.replicate p.placement.padding 0 ++
    (List.range p.source.dynstrSize).map (fun i => file.byte (p.source.dynstrOffset+i)) ++
    p.request.data ++ [0]

def execute (file : Buffer) (p : Plan file) : Buffer :=
  let grown := file.appendBytes p.suffix
  ⟨grown.size,applyPatches grown.bytes (by simp [grown]) p.patches⟩

theorem supported_plan_success (file : Buffer) (request : ByteString)
    (supported : Supported file request) : ∃ p, plan file request = .ok p := by
  obtain ⟨source,observed,admitted⟩ := supported
  unfold plan
  split
  next error wrong => rw [observed] at wrong; cases wrong
  next found same =>
    have eq : found = source := Except.ok.inj (same.symm.trans observed)
    subst found
    simp only [dite_eq_left admitted]
    exact ⟨_,rfl⟩

#print axioms supported_plan_success
end ElfDenotation.Growth
