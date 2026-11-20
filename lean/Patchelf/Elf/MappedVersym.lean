module

public import Patchelf.Elf.StoredNeeded

@[expose] public section
namespace Patchelf.Elf.MappedVersym
open ClassView StoredNeeded

/-- Symbol ordinals combine the selected dynsym record, its actual runtime
    name and its complete version halfword (including the hidden bit). -/
structure Table where
  pointer : Span
  symbols : ByteArray
  names : Array (Option ByteArray)
  indices : ByteArray

def Table.meaning (t : Table) := (t.symbols,t.names,t.indices)

/-- i386 r_info encodes the symbol ordinal above the low relocation-type byte.
    RELR encodes sites and does not reference a symbol ordinal. -/
def demandedCount (f : Format) (t : RelocationTable) : Nat := Id.run do
  if t.kind != 7 && t.kind != 17 then return 0
  let stride := if t.kind == 7 then 12 else 8
  let mut count := 0
  for i in [:t.records.size/stride] do
    count := max count ((f.read t.records (i*stride+4) 4 >>> 8)+1)
  return count

def atRole (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) :
    Except String (Option Table) := do
  let (dyn,rows) ← v.mappedDynamic bs layers origin
  let tag := 0x6ffffff0
  unless rows.any (·.1 == tag) do return none
  let ix ← uniqueIndex rows (·.1 == tag) "DT_VERSYM"
  let select := fun (k : Nat) => do
    let j ← uniqueIndex rows (·.1 == k) "versioned symbol table coordinate"
    let some (_,address) := rows[j]? | throw "missing versioned symbol coordinate"
    return address
  let syms ← select 6
  let stride ← select 11
  let f := v.format
  need (stride == f.symbol.size) "invalid runtime symbol stride"
  let read := v.runtimeBytes (some layers) bs
  let demands ← v.observeRelocationRows bs (some layers) rows fun fmt _ t _ => demandedCount fmt t
  let mut count := demands.foldl max 0
  let associated := v.sections.zipIdx.filter fun (s,_) => s.kind == 11 && s.addr == syms
  if rows.any (·.1 == 4) then
    let header ← read (← select 4) 8
    count := max count (f.read header 4 4)
  else
    need (!associated.isEmpty) "no declared symbol count for VERSYM"
  for (sym,si) in associated do
    need (sym.file.within bs.size && sym.file.len%stride == 0 &&
      f.field bs f.sectionTable (v.shBase si) .entrySize == stride) "invalid declared symbol extent"
    count := max count (sym.file.len/stride)
  need (count*stride ≤ bs.size) "invalid versioned symbol count"
  let data ← read syms (count*stride)
  let (_,poolBytes) ← v.mappedPool bs layers rows
  let pool := StringTable.mk poolBytes
  let names ← (Array.range count).mapM fun i => do
    let off := f.field data f.symbol (i*stride) .name
    if off == 0 then return none
    let some name := pool.lookup off | throw "invalid versioned dynamic symbol name"
    return some name
  let ptr := f.dynamic.locate .value (dyn + ix*f.dynamic.size)
  let word ← v.runtimeOrigin (some layers) bs ptr.pos ptr.len
  let addr ← select tag
  need (addr%2 == 0) "unaligned runtime VERSYM"
  return some ⟨word,data,names,← read addr (count*2)⟩

def roles (v : View) (bs : ByteArray) : Except String (List (Option Table)) := do
  let some layers := v.i386Pages bs | return []
  (← v.i386ProgramRoles bs layers).mapM (atRole v bs layers)

/-- Extra placement in a read-only page excludes loader-patched dynamic entries,
    reserved GOT words and the sites of the supported i386 relocation forms.
    Variable-size COPY and other unmodelled relocation writes decline rehoming. -/
def phaseExclusions (v : View) (bs : ByteArray) (layers : List LoadPages)
    (origins : List Nat) : Except String (List Span) := do
  let f := v.format
  let mut areas := []
  for i in [:v.segments.size] do
    let p := f.field bs f.program (v.phBase i)
    if p .kind == 1 && p .flags &&& 2 != 0 then
      let layer := loadPages 4096 p
      areas := layer.fileVA :: layer.zeroVA :: areas
  for origin in origins do
    let (dyn,rows) ← v.mappedDynamic bs layers origin
    areas := ⟨dyn,(rows.size+1)*f.dynamic.size⟩ :: areas
    for (tag,addr) in rows do
      if tag == 3 then areas := ⟨addr,12⟩ :: areas
    let tables ← v.observeRelocationRows bs (some layers) rows fun _ _ t _ => t
    for t in tables do
      if t.kind == 36 then
        for addr in relativeOffsets f t.kind t.records do areas := ⟨addr,4⟩ :: areas
      else
        let stride := if t.kind == 7 then 12 else 8
        for j in [:t.records.size/stride] do
          let typ := f.read t.records (j*stride+4) 4 % 256
          need ([0,1,2,6,7,8].contains typ) "unsupported relocation write for VERSYM placement"
          if typ != 0 then areas := ⟨f.read t.records (j*stride) 4,4⟩ :: areas
  return areas

def scan (layers : List LoadPages) (count : LoadPages → Nat) (test : LoadPages → Nat → Bool) : Option Nat :=
  layers.findSome? fun layer =>
    ((0...count layer).iter.find? (test layer)).map (fun i => layer.fileVA.pos+2*i)

def slotCount (size : Nat) (layer : LoadPages) :=
  (min size (layer.fileBase+layer.fileVA.len)-layer.fileBase+1)/2

def selected (bs : ByteArray) (excluded : List Span) (alignment : Nat) (first : Option UInt8)
    (accept : Nat → Nat → Option (List Span)) (layer : LoadPages) (i : Nat) : Bool :=
  let addr := layer.fileVA.pos+2*i
  let pos := layer.fileBase+2*i
  addr%alignment == 0 && addr < 2^32 && bs[pos]? == first &&
    (accept pos addr).any (fun reads => reads.all fun r =>
      r.pos+r.len ≤ 2^32 && excluded.all fun x => !r.overlaps x)

def pointerAllowed (v : View) (origins : List Nat) (ptr : Span) :=
  v.exclusive ptr && !v.ehdr.overlaps ptr && !v.sht.overlaps ptr &&
    !v.pht.overlaps ptr && origins.all (fun p => !(Span.mk p v.pht.len).overlaps ptr)

/-- Elect a stable mapped address by interpreting the consumer at that address.
    The consumer returns the virtual spans on which its observation depends. -/
def storedPointer (bs : ByteArray) (v : View) (layers : List LoadPages) (origins : List Nat)
    (ptr : Span) (alignment : Nat) (first : Option UInt8)
    (accept : Nat → Nat → Option (List Span)) : Except String ByteArray := do
  need (pointerAllowed v origins ptr) "mapped version pointer overlaps another file owner"
  let excluded ← phaseExclusions v bs layers origins
  let some addr := scan layers (slotCount bs.size) (selected bs excluded alignment first accept) |
    throw "no stable stored mapping for version metadata"
  return emit bs [(ptr,encode v.format 4 addr)]

def separate (bs : ByteArray) (v : View) (layers : List LoadPages) (origins : List Nat)
    (ptr : Span) (indices : ByteArray) : Except String ByteArray :=
  storedPointer bs v layers origins ptr 2 indices[0]? fun pos addr => do
    guard (pos+indices.size ≤ bs.size &&
      bs.toByteSlice pos (pos+indices.size) == indices.toByteSlice &&
      (v.runtimeOrigin (some layers) bs addr indices.size).toOption == some ⟨pos,indices.size⟩)
    return [⟨addr,indices.size⟩]

def restore (src candidate : ByteArray) : Except String ByteArray := do
  let before ← roles (← view src) src
  let v ← view candidate
  let some layers := v.i386Pages candidate | throw "mapped VERSYM repair requires i386"
  let origins ← v.i386ProgramRoles candidate layers
  need (before.length == origins.length) "different versioned symbol roles"
  let mut out := candidate
  for (old,origin) in before.zip origins do
    let current ← atRole v out layers origin
    match old,current with
    | none,none => pure ()
    | some a,some b =>
      need (a.symbols == b.symbols && a.names == b.names) "mapped versioned symbols changed"
      if a.indices != b.indices then out ← separate out v layers origins b.pointer a.indices
    | _,_ => throw "different mapped VERSYM presence"
  return out

end Patchelf.Elf.MappedVersym
