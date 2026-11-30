import Editor.Versions
import Editor.Section

namespace ElfTheory.LinkedOwners
open Editor.Header Acquisition

def entriesAt (head : ByteArray) (size : Nat) (program : Bool) : Reading (Array Entry) := do
  let f := format head
  let t ← liftExcept (tableSpec head program)
  unless t.count > 0 && t.stride == f.stride program && t.pos ≥ f.headerSize &&
      t.pos + t.count*t.stride ≤ size do throw "unavailable ELF directory"
  let rows ← fetch ⟨t.pos,t.count*t.stride⟩
  return (← liftExcept (entries f size program t rows)).2

/-- A terminal NUL witnesses that every in-bounds section-name index has a spelling.
    Election compares each possible start with the requested label through its NUL. -/
def label? (head : ByteArray) (ss : Array Entry) (name : String) : Reading (Option Entry) := do
  let a := (← liftExcept (Editor.Section.stringTable head ss)).file
  let want := name.toUTF8
  let last ← if a.len == 0 then pure none else (·[0]?) <$> fetch ⟨a.stop-1,1⟩
  if last != some 0 || want.data.contains 0 then
    let scope : Editor.Section.Scope := (ss,← fetch a)
    return ← liftExcept (scope.lookup? want)
  let bytes := want.push 0
  for s in ss[1:] do
    let i := s.nameIndex
    unless i < a.len do throw "invalid string-table reference"
    if i+bytes.size ≤ a.len then
      if (← fetch ⟨a.pos+i,bytes.size⟩) == bytes then return some s
  return none

def label (head : ByteArray) (ss : Array Entry) (name : String) (missing := s!"cannot find section '{name}'") : Reading Entry := do
  let some s ← label? head ss name | throw missing
  return s

/-- The named tool reader and the linked section reader use the same active words.
    Their independently elected string tables contribute separate demands at different origins. -/
def nameTables (size : Nat) (head : ByteArray) (dynamicFile runtime : Area) (versioned : Bool) :
    Reading (Nat × List {a : Area // a.stop ≤ size}) := do
  let t ← liftExcept (tableSpec head false)
  if t.pos == 0 && t.count == 0 then return (runtime.len,[])
  let ss ← entriesAt head size false
  let named := fun n => label head ss n
  let d ← named ".dynamic"
  unless d.kind == 6 && d.file == dynamicFile && d.file.pos % (format head).width == 0 do
    throw "named and active dynamic tables differ or lack natural alignment"
  let some linked := ss[d.info]? | throw "invalid dynamic string-table link"
  unless linked.kind == 3 && linked.file.pos == runtime.pos do throw "linked and runtime string origins differ"
  if versioned then
    unless (← named ".gnu.version_r").kind == 0x6ffffffe do throw "named version-need table differs"
  let strings ← named ".dynstr"
  unless strings.kind == 3 && strings.file.len > 0 && (← field (format head) (strings.file.stop-1) 1) == 0 do
    throw "invalid named dynamic string table"
  if strings.file.pos == runtime.pos then return (min linked.file.len strings.file.len,[])
  if h : strings.file.stop ≤ size then return (linked.file.len,[⟨strings.file,h⟩])
  throw "named string table outside file"

abbrev Site (size : Nat) := {a : Area // a.stop ≤ size} × {p : Nat // p + 4 ≤ size}

/-- A shared owner word uses the string table selected by its own SHT_GNU_verneed sh_link.
    The ELF64 section directory can be absent. Extended numbering is outside this reader. -/
def sites (size : Nat) (head : ByteArray) (wanted : List {p : Nat // p+4 ≤ size}) :
    Reading (List (Site size)) := do
  let t ← liftExcept (tableSpec head false)
  if t.pos == 0 && t.count == 0 then return []
  let f := format head
  unless t.pos ≥ f.headerSize && t.count > 0 && t.stride == f.stride false &&
      t.pos + t.count * t.stride ≤ size do throw "invalid section directory"
  let row := fun i => t.pos + i*t.stride
  let extent := fun base => do
    let pos ← field f (base + f.rowOffset false) f.width
    let len ← field f (base + f.rowSize false) f.width
    return (⟨pos,len⟩ : Area)
  (List.range t.count).flatMapM fun i => do
    let base := row i
    unless (← field f (base+4) 4) == 0x6ffffffe do return []
    let records ← extent base
    unless wanted.any (fun p => records.covers ⟨p.val,4⟩) do return []
    unless records.stop ≤ size do throw "version section outside file"
    let count ← field f (base + f.rowInfo false + 4) 4
    let owners ← Editor.Versions.chain f records.pos records.stop count 16 fun pos _ => do
      unless (← field f pos 2) == 1 do throw "unsupported verneed revision"
      return (wanted.find? (fun p => p.val == pos+4)).toList
    if owners.isEmpty then return []
    let link ← field f (base + f.rowInfo false) 4
    unless link < t.count && (← field f (row link+4) 4) == 3 do throw "invalid verneed string-table link"
    let pool ← extent (row link)
    if h : pool.stop ≤ size then return owners.map (fun p => (⟨pool,h⟩,p))
    else throw "linked string table outside file"

end ElfTheory.LinkedOwners
