module

public import Patchelf.Elf.StoredNeeded
public import Std.Data.HashMap.Basic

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

/-- Coordinates are immaterial once the runtime hash role has been elected.
    Empty filters and empty bucket arrays give the same lookup for every name. -/
inductive Lookup where
  | empty
  | gnu (shift first : Nat) (bloom heads chains : ByteArray)
  | sysv (heads : ByteArray) (edges : Array (Nat × Nat))
  deriving BEq

/-- Earlier GNU buckets either stop before the largest bucket's first symbol or
    reach it and share its terminator. Buckets of zero consult no chain. -/
def gnuLookup (f : Format) (read : Nat → Nat → Except String ByteArray)
    (addr limit : Nat) : Except String (Nat × Lookup) := do
  let header ← read addr 16
  let buckets := f.read header 0 4
  let first := f.read header 4 4
  let blooms := f.read header 8 4
  if buckets == 0 then return (0, .empty)
  need (blooms > 0 && (blooms &&& (blooms-1)) == 0) "invalid GNU hash bloom extent"
  let bloom ← read (addr+16) (4*blooms)
  if bloom.data.all (· == 0) then return (0, .empty)
  let start := addr+16+4*blooms
  let heads ← read start (4*buckets)
  let mut low := limit
  let mut last := 0
  for i in [:buckets] do
    let head := f.read heads (4*i) 4
    need (head == 0 || (first ≤ head && head < limit)) "invalid GNU hash bucket ordinal"
    if head != 0 then low := min low head
    last := max last head
  if last == 0 then return (0, .empty)
  let chains := start+4*buckets
  for i in [last:limit] do
    let word ← read (chains+4*(i-first)) 4
    if (f.read word 0 4).testBit 0 then
      let data ← read (chains+4*(low-first)) (4*(i+1-low))
      return (i+1, .gnu (f.read header 12 4) low bloom heads data)
  throw "unterminated mapped GNU hash chain"

/-- SysV chains carry absolute symbol ordinals. A previous bucket's completed
    path can be reused; revisiting a cell in the current path is a cycle.
    The declared nchain does not bound the loader's linked traversal. -/
def sysvLookup (f : Format) (read : Nat → Nat → Except String ByteArray)
    (addr buckets limit : Nat) : Except String (Nat × Lookup) := do
  let heads ← read (addr+8) (4*buckets)
  let chains := addr+8+4*buckets
  let mut visited : Std.HashMap Nat Nat := {}
  let mut count := 0
  let mut edges := #[]
  for i in [:buckets] do
    let mut symbol := f.read heads (4*i) 4
    for _ in [:limit+1] do
      if symbol == 0 then break
      need (symbol < limit) "invalid SysV hash chain ordinal"
      if let some prior := visited[symbol]? then
        need (prior != i) "cyclic mapped SysV hash chain"
        break
      visited := visited.insert symbol i
      count := max count (symbol+1)
      let word ← read (chains+4*symbol) 4
      let next := f.read word 0 4
      edges := edges.push (symbol, next)
      symbol := next
  return (count, if edges.isEmpty then .empty else .sysv heads edges)

def gnuExportCount (f : Format) (read : Nat → Nat → Except String ByteArray)
    (addr limit : Nat) := Prod.fst <$> gnuLookup f read addr limit

def sysvExportCount (f : Format) (read : Nat → Nat → Except String ByteArray)
    (addr buckets limit : Nat) := Prod.fst <$> sysvLookup f read addr buckets limit

/-- Ordered lookup, symbol identity and version binding are distinct observations.
    An unversioned shared object still exports named symbols through its hash. -/
structure Role where
  lookup : Lookup
  symbols : ByteArray
  names : Array (Option ByteArray)
  objects : Array (Span × ByteArray)
  version : Option (Span × ByteArray)

def Role.table? (r : Role) : Option Table :=
  r.version.map fun (word, indices) => ⟨word, r.symbols, r.names, indices⟩

def Role.exports (r : Role) := (r.lookup, r.symbols, r.names, r.objects)

def observeRows (v : View) (bs : ByteArray) (layers : List LoadPages) (dyn : Nat)
    (rows : Array (Nat × Nat)) (poolBytes : ByteArray) : Except String Role := do
  let tag := 0x6ffffff0
  let select := fun (k : Nat) => do
    let j ← uniqueIndex rows (·.1 == k) "versioned symbol table coordinate"
    let some (_,address) := rows[j]? | throw "missing versioned symbol coordinate"
    return address
  let f := v.format
  let read := v.runtimeBytes (some layers) bs
  let hasVersions := rows.any (·.1 == tag)
  let hasGNU := rows.any (·.1 == 0x6ffffef5)
  let hasSysV := rows.any (·.1 == 4)
  let limit := bs.size / f.symbol.size
  let mut declared := 0
  let mut exports := (0, Lookup.empty)
  if hasSysV && (!hasGNU || hasVersions) then
    let addr ← select 4
    let header ← read addr 8
    declared := f.read header 4 4
    unless hasGNU do exports ← sysvLookup f read addr (f.read header 0 4) limit
  if hasGNU then exports ← gnuLookup f read (← select 0x6ffffef5) limit
  let demands ← v.observeRelocationRows bs (some layers) rows fun fmt _ t _ => demandedCount fmt t
  let mut count := demands.foldl max exports.1
  if !hasVersions && count == 0 then return ⟨exports.2, .empty, #[], #[], none⟩
  let syms ← select 6
  let stride ← select 11
  need (stride == f.symbol.size) "invalid runtime symbol stride"
  if hasVersions then
    count := max count declared
    let associated := v.sections.zipIdx.filter fun (s,_) => s.kind == 11 && s.addr == syms
    need (hasSysV || hasGNU || !associated.isEmpty) "no declared symbol count for VERSYM"
    for (sym,si) in associated do
      need (sym.file.within bs.size && sym.file.len%stride == 0 &&
        f.field bs f.sectionTable (v.shBase si) .entrySize == stride) "invalid declared symbol extent"
      count := max count (sym.file.len/stride)
  need (count*stride ≤ bs.size) "invalid versioned symbol count"
  let data ← read syms (count*stride)
  let pool := StringTable.mk poolBytes
  let mut names := #[]
  let mut objects := #[]
  let mut visited : Std.HashMap (Nat × Nat) Unit := {}
  let mut budget := bs.size
  for i in [:count] do
    let field := f.field data f.symbol (i*stride)
    let off := field .name
    let some name := pool.lookup off | throw "invalid dynamic symbol name"
    names := names.push (if off == 0 && name.isEmpty then none else some name)
    let size := field .fileSize
    if field .info % 16 == 1 && field .link != 0 && size != 0 then
      let va := field .value
      need (field .link < 0xff00 && va+size ≤ 2^32) "unsupported mapped dynamic object extent"
      unless visited.contains (va,size) do
        need (size ≤ budget) "mapped dynamic object reads exceed file-size budget"
        objects := objects.push (⟨va,size⟩, ← read va size)
        visited := visited.insert (va,size) ()
        budget := budget-size
  unless hasVersions do return ⟨exports.2, data, names, objects, none⟩
  let ix ← uniqueIndex rows (·.1 == tag) "DT_VERSYM"
  let ptr := f.dynamic.locate .value (dyn + ix*f.dynamic.size)
  let word ← v.runtimeOrigin (some layers) bs ptr.pos ptr.len
  let addr ← select tag
  need (addr%2 == 0) "unaligned runtime VERSYM"
  return ⟨exports.2, data, names, objects, some (word, ← read addr (count*2))⟩

def atRole (v : View) (bs : ByteArray) (layers : List LoadPages) (origin : Nat) := do
  let (dyn,rows) ← v.mappedDynamic bs layers origin
  let (_,pool) ← v.mappedPool bs layers rows
  Role.table? <$> observeRows v bs layers dyn rows pool

/-- Extra placement in a read-only page excludes loader-patched dynamic entries,
    reserved GOT words and the sites of the supported i386 relocation forms.
    Variable-size COPY and other unmodelled relocation writes decline rehoming. -/
def phaseExclusions (v : View) (bs : ByteArray) (layers : List LoadPages)
    (tables : List (Nat × Array (Nat × Nat))) : Except String (List Span) := do
  let f := v.format
  let mut areas := []
  for i in [:v.segments.size] do
    let p := f.field bs f.program (v.phBase i)
    if p .kind == 1 && p .flags &&& 2 != 0 then
      let layer := loadPages 4096 p
      areas := layer.fileVA :: layer.zeroVA :: areas
  for (dyn,rows) in tables do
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
  let excluded ← phaseExclusions v bs layers (← origins.mapM (v.mappedDynamic bs layers))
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

def restore (before : List (Option Table)) (candidate : ByteArray) : Except String ByteArray := do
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
