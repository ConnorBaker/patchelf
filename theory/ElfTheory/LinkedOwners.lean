import Editor.Versions

namespace ElfTheory.LinkedOwners
open Editor.Header Acquisition

def entriesAt (head : ByteArray) (size : Nat) (program : Bool) : Reading (Array Entry) := do
  let f := format head
  let t ← liftExcept (tableSpec head program)
  unless t.count > 0 && t.stride == f.stride program && t.pos ≥ f.headerSize &&
      t.pos + t.count*t.stride ≤ size do throw "unavailable ELF directory"
  let rows ← fetch ⟨t.pos,t.count*t.stride⟩
  return (← liftExcept (entries f size program t rows)).2

/-- The linked SHT_DYNAMIC applies a second bound to the same name indices
    when its string table and DT_STRTAB have a common file origin. -/
def nameBound (size : Nat) (head : ByteArray) (dynamicFile runtime : Area) : Reading Nat := do
  try
    let ss ← entriesAt head size false
    let [d] := ss.toList.filter (fun s => s.kind == 6 && s.file == dynamicFile) | return runtime.len
    let some linked := ss[d.info]? | return runtime.len
    if linked.kind == 3 && linked.file.pos == runtime.pos then return linked.file.len
  catch _ => pure ()
  return runtime.len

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
