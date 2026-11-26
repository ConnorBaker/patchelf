import ElfFoundation
import Strings
import Read
import Mathlib.Tactic.MkIffOfInductiveProp

/- ELF64LE supported profile. The authoritative object is exactly Bytes n.
 Every structural reference below is a bounded view into those same bytes.
 All numeric directions use the shared scalar equivalences from Field.
 ABI: https://gabi.xinuos.com/elf/{02-eheader,07-pheader,08-dynamic}.html
 This bounded profile proves logical byte/string/reference observations, not
 page permissions, arbitrary machine-code behavior, or a complete glibc model.
 Loader contexts with dependent resolution-cache notes require a separate cache
 policy; no such consumer is modeled here. Old path bytes are retained, so Nix
 reference scrubbing is deliberately not an established property of this edit. -/
namespace ElfDenotation
open ScalarDescriptionProbe

structure File (n : Nat) where
  bytes : Bytes n



-- One proof-producing source guard, shared by executable discovery/planning.
def ensure [Monad m] [MonadExceptOf String m] (p : Prop) [Decidable p]
    (message : String) : m (PLift p) :=
  if h : p then pure ⟨h⟩ else throw message

def checkedField [Monad m] [MonadExceptOf String m] (n off width : Nat) : m (Field n width) :=
  match mkField? n off width with
  | some f => pure f
  | none => throw s!"out-of-bounds view: offset={off}, width={width}, file={n}"

def r16 (off : Nat) : Read n Nat := do
  let f ← checkedField n off 2
  let bytes ← Read.readField f
  return (scalar16 .little bytes).toNat

def r32 (off : Nat) : Read n Nat := do
  let f ← checkedField n off 4
  let bytes ← Read.readField f
  return (scalar32 .little bytes).toNat

def r64 (off : Nat) : Read n Nat := do
  let f ← checkedField n off 8
  let bytes ← Read.readField f
  return (scalar64 .little bytes).toNat


structure Section where
  (kind address fileOffset size : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

structure Dynamic (n : Nat) where
  tag : Nat
  value : Field n 8

-- Mapping is deliberately unique and covers the ENTIRE requested file-backed extent.

-- String bytes, not UTF8. The terminal zero is observed within the declared bound.
def cstring (b : Bytes n) (base size index : Nat) : Check (List UInt8) := do
  require (index < size) "string offset outside DT_STRSZ"
  let f ← checkedField n (base+index) (size-index)
  let bytes := (List.finRange (size-index)).map (f.getBytes b)
  let value := cstringBytes bytes
  require (value.length < bytes.length) "unterminated dynamic string"
  return value

structure Structural (n : Nat) where
  segments : Array Segment
  sections : Array Section
  dynamicEntries : Array (Dynamic n)
  (dynstrFileOffset dynstrAddress dynstrCapacity : Nat)
  (runpathField strszField : Field n 8)
  controls : Array (Nat × Nat)
  segmentsValid : ∀ segment ∈ segments.toList,
    segment.fileSize ≤ segment.memorySize ∧ segment.fileOffset+segment.fileSize ≤ n ∧
    segment.virtualAddress+segment.memorySize ≤ 2^64
  dynstrMapping : mapped segments dynstrAddress dynstrCapacity = .ok dynstrFileOffset

structure Observed (n : Nat) extends Structural n where
  dynstrSize : Nat
  runpath : List UInt8
  aliases : Array (Nat × List UInt8)

-- Bounded traversal: no sentinel walk outside a declared PT_DYNAMIC extent.
def dynamicEntries (offset size : Nat) : Read n (Array (Dynamic n)) := do
  require (size % 16 == 0) "PT_DYNAMIC size is not a multiple of Elf64_Dyn"
  let mut result := #[]
  let mut ended := false
  for i in [:size/16] do
    let tag ← r64 (offset+i*16)
    let value ← checkedField n (offset+i*16+8) 8
    if ended then
      let bytes ← Read.readField value
      require (tag == 0 && (scalar64 .little bytes).toNat == 0)
        "nonzero dynamic entries after DT_NULL"
    else if tag == 0 then ended := true
    else result := result.push ⟨tag,value⟩
  require ended "PT_DYNAMIC has no bounded DT_NULL"
  return result

def uniqueTag (entries : Array (Dynamic n)) (tag : Nat) : Check (Field n 8) := do
  let selected := entries.filter (·.tag == tag)
  match selected.toList with
  | [entry] => return entry.value
  | _ => throw s!"missing or duplicate dynamic tag {tag}"

def discoverRead : Read n (Structural n) := do
  let ident ← checkedField n 0 16
  let id ← Read.readField ident
  require (id 0 == 0x7f && id 1 == 0x45 && id 2 == 0x4c && id 3 == 0x46 &&
    id 4 == 2 && id 5 == 1 && id 6 == 1) "supported profile is ELF64 little endian version 1"
  let kind ← r16 16
  let machine ← r16 18
  require ((kind == 2 || kind == 3) && (machine == 62 || machine == 183))
    "supported ELF type/machine: EXEC or DYN, x86_64 or AArch64"
  require ((← r32 20) == 1 && (← r16 52) == 64) "invalid ELF version/header size"
  let phoff ← r64 32
  let shoff ← r64 40
  let phent ← r16 54
  let phnum ← r16 56
  let shent ← r16 58
  let shnum ← r16 60
  require (phent == 56 && phnum > 0 && phnum < 65535 && shent == 64 && shnum > 0 && shnum < 65280)
    "extended/absent tables outside supported profile"
  let _ ← checkedField n phoff (phnum*56)
  let _ ← checkedField n shoff (shnum*64)
  let mut segments := #[]
  for i in [:phnum] do
    let off := phoff+i*56
    let s : Segment := ⟨← r32 off, ← r32 (off+4), ← r64 (off+8),
      ← r64 (off+16), ← r64 (off+32), ← r64 (off+40)⟩
    segments := segments.push s
  let segmentProof ← ensure (∀ segment ∈ segments.toList,
    segment.fileSize ≤ segment.memorySize ∧ segment.fileOffset+segment.fileSize ≤ n ∧
    segment.virtualAddress+segment.memorySize ≤ 2^64)
    "program segment file range exceeds bounds or memory size"
  let selected := (segments.filter (·.kind == 2)).toList
  let dyn ← match selected with
    | [s] => pure s
    | _ => throw "missing or duplicate PT_DYNAMIC"
  require ((← Read.lift (mapped segments dyn.virtualAddress dyn.fileSize)) == dyn.fileOffset)
    "PT_DYNAMIC file view disagrees with its loaded virtual view"
  let entries ← dynamicEntries dyn.fileOffset dyn.fileSize
  let strtabField ← Read.lift (uniqueTag entries 5)
  let strszField ← Read.lift (uniqueTag entries 10)
  let runpathField ← Read.lift (uniqueTag entries 29)
  let addressBytes ← Read.readField strtabField
  let address := (scalar64 .little addressBytes).toNat
  let base ← Read.lift (mapped segments address 1)
  let mut sections := #[]
  for i in [:shnum] do
    let off := shoff+i*64
    let s : Section := ⟨← r32 (off+4), ← r64 (off+16), ← r64 (off+24), ← r64 (off+32)⟩
    if s.kind != 8 then
      let _ ← checkedField n s.fileOffset s.size
    sections := sections.push s
  let tableCandidates := sections.filter fun s => s.kind == 3 && s.address == address &&
    s.fileOffset == base && s.size > 0
  let table ← match tableCandidates.toList with
    | [s] => pure s
    | _ => throw "missing or ambiguous physical dynamic-string allocation"
  let mapProof ← ensure (mapped segments address table.size = .ok base)
    "entire dynamic-string allocation must be file-backed by one LOAD"
  -- Keep dynamic values/tags physically separate from the header tables and
  -- the old string pool. This is needed for actual output rediscovery.
  let controls := #[(0,64),(phoff,phnum*56),(shoff,shnum*64)]
  for (off,width) in controls do
    require (dyn.fileOffset+dyn.fileSize ≤ off || off+width ≤ dyn.fileOffset)
      "PT_DYNAMIC aliases ELF header/table metadata"
    require (base+table.size ≤ off || off+width ≤ base)
      "dynamic string pool aliases ELF header/table metadata"
  require (base+table.size ≤ dyn.fileOffset || dyn.fileOffset+dyn.fileSize ≤ base)
    "dynamic string pool aliases PT_DYNAMIC"
  return ⟨segments,sections,entries,base,address,table.size,runpathField,strszField,
    #[(0,64),(phoff,phnum*56),(shoff,shnum*64),(dyn.fileOffset,dyn.fileSize)],segmentProof.down,mapProof.down⟩

-- This is the projection of the SAME framed read computation, not another reader.
def discover (file : File n) : Check (Structural n) := (discoverRead.run file.bytes).value

-- One requested dynamic-string observation through computed structural references.
def runpathAt (file : File n) (shape : Structural n) : Check (List UInt8) := do
  let size := (shape.strszField.read (scalar64 .little) file.bytes).toNat
  require (size > 0 && size ≤ shape.dynstrCapacity) "invalid DT_STRSZ extent"
  cstring file.bytes shape.dynstrFileOffset size
    ((shape.runpathField.read (scalar64 .little) file.bytes).toNat)

def runpathMeaning (file : File n) : Check (List UInt8) := do
  let shape ← discover file
  runpathAt file shape

-- Mutable string observations are derived from the same structural field views.
-- Structural discovery itself never consumes RUNPATH or STRSZ value bytes.
def stringEntries (shape : Structural n) : List (Dynamic n) :=
  shape.dynamicEntries.toList.filter fun e => e.tag == 1 || e.tag == 14 || e.tag == 15 || e.tag == 29

def aliasAt (file : File n) (shape : Structural n) (size : Nat) (e : Dynamic n) :
    Check (Nat × List UInt8) := do
  let index := (e.value.read (scalar64 .little) file.bytes).toNat
  let text ← cstring file.bytes shape.dynstrFileOffset size index
  return (e.tag,text)

def collectStringsAt (file : File n) (shape : Structural n) (size : Nat) :
    Check (List UInt8 × Array (Nat × List UInt8)) := do
  require (size > 0 && size ≤ shape.dynstrCapacity) "invalid DT_STRSZ extent"
  require (shape.dynamicEntries.all fun e => e.tag != 0x7ffffffd && e.tag != 0x7fffffff)
    "DT_AUXILIARY/DT_FILTER outside supported profile"
  let runpath ← runpathAt file shape
  let aliases ← (stringEntries shape).mapM (aliasAt file shape size)
  return (runpath,aliases.toArray)

def observeValuesAt (file : File n) (shape : Structural n) :
    Check (Nat × List UInt8 × Array (Nat × List UInt8)) :=
  let size := (shape.strszField.read (scalar64 .little) file.bytes).toNat
  (collectStringsAt file shape size).map fun strings => (size,strings.1,strings.2)

def observeAt (file : File n) (shape : Structural n) : Check (Observed n) :=
  (observeValuesAt file shape).map fun values => ⟨shape,values.1,values.2.1,values.2.2⟩

def observe (file : File n) : Check (Observed n) := do
  let shape ← discover file
  observeAt file shape

theorem observeAt_structure (file : File n) (shape : Structural n) (o : Observed n)
    (h : observeAt file shape = .ok o) : o.toStructural = shape := by
  cases hv : observeValuesAt file shape with
  | error e => simp [observeAt,hv,Except.map] at h
  | ok values =>
    simp [observeAt,hv,Except.map] at h
    cases h
    rfl

theorem observe_structure (file : File n) (o : Observed n)
    (h : observe file = .ok o) : discover file = .ok o.toStructural := by
  cases hd : discover file with
  | error e => simp [observe,hd,Bind.bind,Except.bind] at h
  | ok shape =>
    have ho : observeAt file shape = .ok o := by simpa [observe,hd,Bind.bind,Except.bind] using h
    have hs := observeAt_structure file shape o ho
    simp [hs]

theorem observeValuesAt_size (file : File n) (shape : Structural n)
    (values : Nat × List UInt8 × Array (Nat × List UInt8))
    (h : observeValuesAt file shape = .ok values) :
    values.1 = (shape.strszField.read (scalar64 .little) file.bytes).toNat := by
  unfold observeValuesAt at h
  cases hc : collectStringsAt file shape ((shape.strszField.read (scalar64 .little) file.bytes).toNat) with
  | error e => simp [hc,Except.map] at h
  | ok strings => simp [hc,Except.map] at h; cases h; rfl

theorem observeAt_size (file : File n) (shape : Structural n) (o : Observed n)
    (h : observeAt file shape = .ok o) :
    (o.strszField.read (scalar64 .little) file.bytes).toNat = o.dynstrSize := by
  cases hv : observeValuesAt file shape with
  | error e => simp [observeAt,hv,Except.map] at h
  | ok values =>
    simp [observeAt,hv,Except.map] at h
    cases h
    exact (observeValuesAt_size file shape values hv).symm

theorem observe_size (file : File n) (o : Observed n)
    (h : observe file = .ok o) :
    (o.strszField.read (scalar64 .little) file.bytes).toNat = o.dynstrSize := by
  cases hd : discover file with
  | error e => simp [observe,hd,Bind.bind,Except.bind] at h
  | ok shape =>
    have ho : observeAt file shape = .ok o := by simpa [observe,hd,Bind.bind,Except.bind] using h
    exact observeAt_size file shape o ho

-- A byte string is a finite non-NUL sequence. No UTF8 interpretation is imposed.

-- Caller permission to consume a linker-owned unused suffix. This unit token
-- is a declared operation policy, NOT a theorem excluding opaque pointers.
-- Observers that use this suffix are outside the promised frame; zero padding
-- never establishes ownership. Known structural overlaps are rejected below.
inductive OwnDynstrTail where
  | granted

-- Nat ranges are exact half-open file ranges, with no modular arithmetic.
def apart (a w b k : Nat) : Bool := a+w ≤ b || b+k ≤ a

instance (f : Field n w) (g : Field n k) : Decidable (f.Disjoint g) :=
  inferInstanceAs (Decidable (f.offset+w ≤ g.offset ∨ g.offset+k ≤ f.offset))

structure Plan (file : File n) where
  source : Observed n
  request : ByteString
  payload : Field n (request.data.length+1)
  oldPool : Field n source.dynstrSize
  source_eq : observe file = .ok source
  payload_offset : payload.offset = source.dynstrFileOffset+source.dynstrSize
  oldPool_offset : oldPool.offset = source.dynstrFileOffset
  capacity : request.data.length+1 ≤ source.dynstrCapacity-source.dynstrSize
  newSizeFits : source.dynstrSize+request.data.length+1 < 2^64
  valuesDisjoint : source.runpathField.Disjoint source.strszField
  payloadRunpath : payload.Disjoint source.runpathField
  payloadStrsz : payload.Disjoint source.strszField
  oldPoolPayload : oldPool.Disjoint payload
  oldPoolRunpath : oldPool.Disjoint source.runpathField
  oldPoolStrsz : oldPool.Disjoint source.strszField
  runpathRole : ∀ e ∈ source.dynamicEntries.toList, e.tag = 29 →
    e.value.offset = source.runpathField.offset
  aliasFieldsDisjoint : ∀ e ∈ source.dynamicEntries.toList, (e.tag = 1 ∨ e.tag = 14 ∨ e.tag = 15) →
    e.value.Disjoint payload ∧ e.value.Disjoint source.runpathField ∧ e.value.Disjoint source.strszField
  sourceSupportDisjoint : ∀ i ∈ (discoverRead.run file.bytes).support,
    (i.val < payload.offset ∨ payload.offset+(request.data.length+1) ≤ i.val) ∧
    (i.val < source.runpathField.offset ∨ source.runpathField.offset+8 ≤ i.val) ∧
    (i.val < source.strszField.offset ∨ source.strszField.offset+8 ≤ i.val)


-- Declarative source-only admissibility. No output, successful edit, or output
-- validation appears here. The one Decidable guard constructs its proof.
def RangeApart (a w b k : Nat) : Prop := a+w ≤ b ∨ b+k ≤ a
instance (a w b k : Nat) : Decidable (RangeApart a w b k) :=
  inferInstanceAs (Decidable (a+w ≤ b ∨ b+k ≤ a))

@[mk_iff admission_iff]
structure Admission (file : File n) (source : Observed n) (request : ByteString) : Prop where
  capacity : request.data.length+1 ≤ source.dynstrCapacity-source.dynstrSize
  newSizeFits : source.dynstrSize+request.data.length+1 < 2^64
  payloadFits : source.dynstrFileOffset+source.dynstrSize+(request.data.length+1) ≤ n
  oldPoolFits : source.dynstrFileOffset+source.dynstrSize ≤ n
  valuesDisjoint : source.runpathField.Disjoint source.strszField
  payloadRunpath : RangeApart (source.dynstrFileOffset+source.dynstrSize)
    (request.data.length+1) source.runpathField.offset 8
  payloadStrsz : RangeApart (source.dynstrFileOffset+source.dynstrSize)
    (request.data.length+1) source.strszField.offset 8
  oldPoolRunpath : RangeApart source.dynstrFileOffset source.dynstrSize source.runpathField.offset 8
  oldPoolStrsz : RangeApart source.dynstrFileOffset source.dynstrSize source.strszField.offset 8
  controlsApart : ∀ r ∈ source.controls.toList,
    RangeApart (source.dynstrFileOffset+source.dynstrSize)
      (source.dynstrCapacity-source.dynstrSize) r.1 r.2
  sectionsApart : ∀ sec ∈ source.sections.toList,
    (sec.kind == 3 && sec.fileOffset == source.dynstrFileOffset && sec.address == source.dynstrAddress) = true ∨
    sec.kind = 8 ∨ sec.kind = 0 ∨
    RangeApart (source.dynstrFileOffset+source.dynstrSize)
      (source.dynstrCapacity-source.dynstrSize) sec.fileOffset sec.size
  runpathRole : ∀ e ∈ source.dynamicEntries.toList, e.tag = 29 →
    e.value.offset = source.runpathField.offset
  aliasFieldsDisjoint : ∀ e ∈ source.dynamicEntries.toList, (e.tag = 1 ∨ e.tag = 14 ∨ e.tag = 15) →
    RangeApart e.value.offset 8 (source.dynstrFileOffset+source.dynstrSize) (request.data.length+1) ∧
    e.value.Disjoint source.runpathField ∧ e.value.Disjoint source.strszField
  sourceSupportDisjoint : ∀ i ∈ (discoverRead.run file.bytes).support,
    (i.val < source.dynstrFileOffset+source.dynstrSize ∨
      source.dynstrFileOffset+source.dynstrSize+(request.data.length+1) ≤ i.val) ∧
    (i.val < source.runpathField.offset ∨ source.runpathField.offset+8 ≤ i.val) ∧
    (i.val < source.strszField.offset ∨ source.strszField.offset+8 ≤ i.val)

instance (file : File n) (source : Observed n) (request : ByteString) :
    Decidable (Admission file source request) := by
  -- Force the list-bounded algorithm: generic Fin-forall can enumerate every
  -- file byte and repeatedly search/recompute the same read support.
  let predicate := fun i : Fin n =>
    (i.val < source.dynstrFileOffset+source.dynstrSize ∨
      source.dynstrFileOffset+source.dynstrSize+(request.data.length+1) ≤ i.val) ∧
    (i.val < source.runpathField.offset ∨ source.runpathField.offset+8 ≤ i.val) ∧
    (i.val < source.strszField.offset ∨ source.strszField.offset+8 ≤ i.val)
  let support := (discoverRead.run file.bytes).support
  letI : Decidable (∀ i ∈ support, predicate i) := List.decidableBAll predicate support
  exact decidable_of_iff' _ (admission_iff file source request)

def Supported (file : File n) (request : ByteString) : Prop :=
  ∃ source, observe file = .ok source ∧ Admission file source request

def buildPlan (file : File n) (source : Observed n) (request : ByteString)
    (hs : observe file = .ok source) (h : Admission file source request) : Plan file :=
  let payload : Field n (request.data.length+1) :=
    ⟨source.dynstrFileOffset+source.dynstrSize,h.payloadFits⟩
  let oldPool : Field n source.dynstrSize := ⟨source.dynstrFileOffset,h.oldPoolFits⟩
  { source, request, payload, oldPool, source_eq := hs,
    payload_offset := rfl, oldPool_offset := rfl, capacity := h.capacity,
    newSizeFits := h.newSizeFits, valuesDisjoint := h.valuesDisjoint,
    payloadRunpath := h.payloadRunpath, payloadStrsz := h.payloadStrsz,
    oldPoolPayload := Or.inl (Nat.le_refl _),
    oldPoolRunpath := h.oldPoolRunpath, oldPoolStrsz := h.oldPoolStrsz,
    runpathRole := h.runpathRole, aliasFieldsDisjoint := h.aliasFieldsDisjoint, sourceSupportDisjoint := h.sourceSupportDisjoint }

def plan (file : File n) (_permission : OwnDynstrTail) (request : ByteString) : Check (Plan file) :=
  match hs : observe file with
  | .error e => .error e
  | .ok source =>
    if h : Admission file source request then .ok (buildPlan file source request hs h)
    else .error "source does not satisfy owned-tail edit admission (capacity, bounds, aliases, or metadata frame)"

theorem supported_plan_success (file : File n) (request : ByteString)
    (supported : Supported file request) : ∃ p, plan file .granted request = .ok p := by
  obtain ⟨source,hs,h⟩ := supported
  unfold plan
  split
  next e he => rw [hs] at he; cases he
  next source' he =>
    have eq : source' = source := Except.ok.inj (he.symm.trans hs)
    subst source'
    simp only [dite_eq_left h]
    exact ⟨_,rfl⟩

theorem plan_request (file : File n) (permission : OwnDynstrTail) (request : ByteString)
    (p : Plan file) (h : plan file permission request = .ok p) : p.request = request := by
  unfold plan at h
  split at h
  next e he => cases h
  next source hs =>
    split at h
    next ha => cases h; rfl
    next ha => cases h

-- All byte production is a generic view update. Numeric writes are projections
-- of the SAME scalar equivalence used by observe; no separately authored writer.
def execute (file : File n) (p : Plan file) : File n :=
  let withText := p.payload.putBytes file.bytes (nulTerminated p.request.data)
  let withRef := p.source.runpathField.write (scalar64 .little) withText
    (UInt64.ofNat p.source.dynstrSize)
  let withSize := p.source.strszField.write (scalar64 .little) withRef
    (UInt64.ofNat (p.source.dynstrSize+p.request.data.length+1))
  ⟨withSize⟩

end ElfDenotation
