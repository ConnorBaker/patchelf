module

public import Patchelf.Elf.ClassPlacement

@[expose] public section
namespace Patchelf.Elf.ClassView

/-- Both GNU Verdef and Verdaux have the same widths in ELF32 and ELF64.
    All auxiliary names participate, including inheritance parents. -/
structure VersionDefinitions where
  index : Nat
  rows : ByteArray
  names : Array (Nat × ByteArray)

def verdefTag (code : Nat) := code == 0x6ffffffc || code == 0x6ffffffd

def versionDefinitionTagValue (rows : Array (Nat × Nat)) (tag : Nat) : Except String Nat := do
  let i ← uniqueIndex rows (fun (k,_) => k == tag) "version-definition coordinate"
  let some (_,value) := rows[i]? | throw "missing dynamic tag"
  return value

/-- A sufficiently bounded profile of the two counted relative chains. Each
    definition owns its auxiliaries up to the next definition. Gaps are allowed.
    The number of iterations and every field read are bounded by actual bytes. -/
def definitionOffsets (f : Format) (bytes : ByteArray) (count : Nat) :
    Except String (Array Nat) := do
  need (count > 0 && count ≤ bytes.size / 20) "invalid VERDEF count"
  let mut atDef := 0
  let mut offsets := #[]
  for i in [:count] do
    need (atDef+20 ≤ bytes.size && f.read bytes atDef 2 == 1) "invalid VERDEF header"
    let n := f.read bytes (atDef+6) 2
    let first := f.read bytes (atDef+12) 4
    let next := f.read bytes (atDef+16) 4
    let last := i+1 == count
    need (last == (next == 0) && (last || (next ≥ 20 && next % 4 == 0))) "invalid VERDEF next link"
    let stop := if last then bytes.size else atDef+next
    need (stop ≤ bytes.size && first ≥ 20 && first % 4 == 0 && n > 0 &&
      atDef+first+n*8 ≤ stop) "invalid VERDEF auxiliary extent"
    let mut aux := atDef+first
    for j in [:n] do
      need (aux+8 ≤ stop) "truncated Verdaux"
      let offset := f.read bytes aux 4
      offsets := offsets.push offset
      let delta := f.read bytes (aux+4) 4
      need (if j+1 == n then delta == 0 else delta ≥ 8 && delta % 4 == 0) "invalid Verdaux next link"
      aux := aux+delta
    atDef := stop
  return offsets

/-- Resolve an ordered occurrence through the selected pool's first terminating NUL. -/
def definitionName (pool : StringTable) (offset : Nat) : Except String (Nat × ByteArray) := do
  let some name := pool.lookup offset | throw "invalid Verdaux name"
  return (offset,name)

def definitionNames (f : Format) (bytes : ByteArray) (count : Nat) (pool : StringTable) :
    Except String (Array (Nat × ByteArray)) := do
  let offsets ← definitionOffsets f bytes count
  offsets.mapM (definitionName pool)

structure DefinitionArea where
  index : Nat
  count : Nat
  table : Span
  strings : Span

/-- The section view independently determines its own linked table and count. -/
def View.linkedDefinitionArea (v : View) (bs : ByteArray) : Except String DefinitionArea := do
  let ix ← uniqueIndex v.sections (·.kind == 0x6ffffffd) "GNU version-definition section"
  let some defs := v.sections[ix]? | throw "missing GNU version definitions"
  let some pool := v.sections[defs.link]? | throw "missing definition string table"
  need (pool.kind == 3 && defs.file.within bs.size && pool.file.within bs.size)
    "invalid linked version-definition storage"
  let count := v.format.field bs v.format.sectionTable (v.shBase ix) .info
  return ⟨ix, count, defs.file, pool.file⟩

/-- Elect the runtime DYNAMIC, definition area and string table from the
    actual program headers, corroborating their file spans and numeric SHT link. -/
def View.definitionArea (v : View) (bs : ByteArray) : Except String DefinitionArea := do
  let f := v.format
  let dyn ← v.section bs ".dynamic"
  let pool ← v.section bs ".dynstr"
  let ds ← uniqueIndex v.sections (· == pool) "dynamic string pool"
  let ix ← uniqueIndex v.sections (·.kind == 0x6ffffffd) "GNU version-definition section"
  let some defs := v.sections[ix]? | throw "missing GNU version definitions"
  let di ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let p := f.field bs f.program (v.phBase di)
  need (dyn.kind == 6 && pool.kind == 3 && dyn.link == ds && defs.link == ds &&
    dyn.addr == p .address && dyn.file.pos == p .offset &&
    (← v.backing bs dyn.addr dyn.file.len) == dyn.file) "inconsistent version-definition DYNAMIC"
  let runtime := Span.mk (p .offset) (p .fileSize)
  need ((← v.backing bs (p .address) runtime.len) == runtime) "inconsistent runtime DYNAMIC backing"
  let active ← f.rows bs runtime
  need ((← f.rows bs dyn.file) == active) "section and runtime DYNAMIC entries differ"
  let count ← versionDefinitionTagValue active 0x6ffffffd
  need ((← versionDefinitionTagValue active 5) == pool.addr && (← versionDefinitionTagValue active 10) == pool.file.len &&
    (← v.backing bs pool.addr pool.file.len) == pool.file) "inconsistent version-definition string pool"
  need ((← versionDefinitionTagValue active 0x6ffffffc) == defs.addr &&
    count == f.field bs f.sectionTable (v.shBase ix) .info &&
    (← v.backing bs defs.addr defs.file.len) == defs.file) "inconsistent version-definition owner"
  return ⟨ix,count,defs.file,pool.file⟩

def DefinitionArea.denote (a : DefinitionArea) (f : Format) (bs : ByteArray) : Except String VersionDefinitions := do
  let rows := a.table.bytes bs
  return ⟨a.index,rows,← definitionNames f rows a.count ⟨a.strings.bytes bs⟩⟩

def View.versionDefinitions (v : View) (bs : ByteArray) : Except String VersionDefinitions := do
  (← v.definitionArea bs).denote v.format bs

def readVersionDefinitions (input : ByteArray) :=
  view input >>= fun v => v.versionDefinitions input

/-- A writer can only use the version references actually elected from its input. -/
abbrev SourceDefinitions (input : ByteArray) :=
  { seen : VersionDefinitions // readVersionDefinitions input = .ok seen }

def VersionDefinitions.retained (src dst : VersionDefinitions) :=
  src.rows == dst.rows && src.names == dst.names

end Patchelf.Elf.ClassView
