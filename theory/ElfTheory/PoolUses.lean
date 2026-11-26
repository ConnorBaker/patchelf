import ElfTheory.VersionOwners
import Editor.SymbolHash

namespace ElfTheory.PoolUses
open Editor.Header Acquisition

/-- Acquire precisely the selected suffix, including its first NUL, so another
    live name may begin anywhere inside a string proposed for retirement. -/
private def spelling (f : Format) (pool : Area) (index : Nat) : Reading ByteArray :=
  go (pool.len - index) (pool.pos + index) .empty
where
  go : Nat → Nat → ByteArray → Reading ByteArray
    | 0, _, _ => throw "unterminated retained name"
    | n+1, p, name => do
      let b ← field f p 1
      if b == 0 then return name
      go n (p+1) (name.push b.toUInt8)

private def entriesAt (head : ByteArray) (size : Nat) (program : Bool) : Reading (Array Entry) := do
  let f := format head
  let t ← liftExcept (tableSpec head program)
  unless t.count > 0 && t.stride == f.stride program && t.pos ≥ f.headerSize &&
      t.pos + t.count*t.stride ≤ size do throw "unavailable ELF directory"
  let rows ← fetch ⟨t.pos,t.count*t.stride⟩
  return (← liftExcept (entries f size program t rows)).2

/-- The elected runtime bytes must agree with the file origin on every admitted
    page mapping. An overlapping rounded LOAD can shadow a disjoint nominal segment. -/
private def mapped (ps : Array Entry) (va len : Nat) : Reading Area := do
  let a ← NeededRead.backing ps.toList va len
  let pages := pageSizes.filter (compatible ps)
  unless !pages.isEmpty && pages.all (fun n => filePagesWith ps n (fun flags => flags &&& 4 != 0) a.pos va len) do
    throw "runtime page mapping selects different bytes"
  return a

private def unique (xs : List α) : Reading α :=
  match xs with | [x] => pure x | _ => throw "ambiguous or absent ELF owner"

/-- Extra dynamic string operands and the roots used to match mapped and linked tables.
    The principal name operation already interprets NEEDED and both path tags. -/
private def dynamic (f : Format) (area pool : Area) : Reading (List ByteArray × List (Nat × Nat)) := do
  let mut names := #[]
  let mut roots := #[]
  for i in [:area.len/16] do
    let p := area.pos+16*i
    let k ← field f p 8
    if k == 0 then return (names.toList,roots.toList)
    if [14,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].contains k then
      names := names.push (← spelling f pool (← field f (p+8) 8))
    else if [2,4,5,6,7,8,9,11,17,18,19,20,23,0x6ffffef5,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff].contains k then
      roots := roots.push (k,← field f (p+8) 8)
    else unless [1,3,10,12,13,15,16,21,22,24,25,26,27,28,29,30,
      32,33,35,36,37,0x6ffffff0,0x6ffffff9,0x6ffffffa,0x6ffffffb].contains k do
      throw "uninterpreted dynamic tag"
  throw "unterminated dynamic table"

/-- Check active ELF64 hash and relocation consumers against the declared symbol
    roster. A relocation can demand an ordinal omitted by both hash and section counts. -/
private def symbolDomain (f : Format) (ps ss : Array Entry) (sym : Entry)
    (vals : Nat → List Nat) (names : Array ByteArray) : Reading Unit := do
  for (tag,kind) in [(4,5),(0x6ffffef5,0x6ffffff6)] do
    if (vals tag).isEmpty then continue
    let va ← unique (vals tag)
    let h ← unique (ss.toList.filter (fun s => s.kind == kind && s.va == va))
    unless (ss[h.info]?.map (·.base)) == some sym.base &&
        (← mapped ps va h.file.len) == h.file do throw "symbol hash roots disagree"
    discard <| liftExcept (Editor.SymbolHash.observe f (tag != 4) (← fetch h.file) names)
  for (ptr,sizeTag,strideTag) in [(7,8,9),(17,18,19),(23,2,20)] do
    if (vals ptr).isEmpty && (vals sizeTag).isEmpty then continue
    let va ← unique (vals ptr)
    let len ← unique (vals sizeTag)
    let entry ← unique (vals strideTag)
    let width := if ptr == 23 then (if entry == 7 then 24 else if entry == 17 then 16 else 0) else entry
    unless (width == 16 || width == 24) && (ptr == 23 || width == (if ptr == 7 then 24 else 16)) &&
        len % width == 0 do throw "invalid relocation stride"
    if len == 0 then continue
    let a ← mapped ps va len
    for i in [:len/width] do
      unless (← field f (a.pos+i*width+12) 4) < names.size do throw "relocation escapes symbol roster"

/-- File-backed pieces of a declared, nonempty ELF object whose original mapping
    can observe a write. The unchanged PHT elects the same initial mappings on output. -/
private def objectAt (f : Format) (ps ss : Array Entry) (targets : List Area) (row : Nat) :
    Reading (Option (Area × List (Area × ByteArray))) := do
  unless (← field f (row+4) 1) % 16 == 1 do return none
  let idx ← field f (row+6) 2
  let len ← field f (row+16) 8
  if idx == 0 || len == 0 then return none
  let obj : Area := ⟨← field f (row+8) 8,len⟩
  let spans := fileReaders ps [obj]
  unless spans.any (fun a => targets.any a.overlaps) do return none
  if idx != 0xfff1 then
    let some sec := ss[idx]? | throw "unknown object section"
    unless (← field f (sec.base+8) 8) &&& 2 != 0 do return none
    unless (Area.mk sec.va sec.extent).covers obj do throw "object outside defining section"
  return some (obj,← spans.mapM fun a => return (a,← fetch a))

/-- Compose a visible dynamic definition's address with the elected string-table
    reader. The terminator supplies the extent even for a zero-sized NOTYPE symbol. -/
private def exportedSpelling (f : Format) (pool : Entry) (poolIndex row : Nat) : Reading (Option ByteArray) := do
  let info ← field f (row+4) 1
  let visibility := (← field f (row+5) 1) % 4
  unless [1,2,10].contains (info/16) && [0,1,2].contains (info%16) && [0,3].contains visibility do return none
  let idx ← field f (row+6) 2
  if idx == 0 then return none
  let va ← field f (row+8) 8
  unless pool.va ≤ va && va < pool.va+pool.file.len do return none
  unless idx == poolIndex && (← field f (pool.base+8) 8) &&& 2 != 0 do
    throw "export address in string table has ambiguous defining section"
  return some (← spelling f pool.file (va-pool.va))

abbrev Observation := List ByteArray × List (Area × List (Area × ByteArray))

/-- Section-linked names of the elected dynamic pool. The declared DYNSYM and version
    tables must match the nominal mapped roots. Symbol names are read for every
    declared ordinal. Program-defined arbitrary memory reads are a separate meaning. -/
private def reading (size : Nat) (l : NeededRead.Layout) : Reading Observation := do
  let head ← fetch ⟨0,64⟩
  let f := format head
  unless editFormat head && ![8,10].contains (← liftExcept (f.read head 18 2)) do
    throw "requires standard little-endian ELF64 relocation encoding"
  let ps ← entriesAt head size true
  let ss ← entriesAt head size false
  let pool ← unique (ss.toList.filter fun s => s.kind == 3 && s.file == l.pool)
  let poolIndex := ss.findIdx (fun s => s.base == pool.base)
  unless (← mapped ps pool.va pool.file.len) == l.pool &&
      ss.all (fun s => s.base == pool.base || s.kind == 8 || !s.file.overlaps pool.file) do
    throw "dynamic pool has ambiguous storage"
  let d ← unique (ps.toList.filter (·.kind == 2))
  let ds ← unique (ss.toList.filter (·.kind == 6))
  unless ds.file == d.file && ds.va == d.va && ds.info == poolIndex && (← mapped ps d.va d.file.len) == d.file do throw "dynamic roots disagree"
  let (names,roots) ← dynamic f d.file pool.file
  let vals := NeededRead.values roots
  unless vals 5 == [pool.va] do throw "string table roots disagree"
  let mut result := names.toArray
  let mut objects := #[]
  let targets := l.pool :: l.refs.map (·.word)
  if (← liftExcept (f.read head 62 2)) == poolIndex then
    for s in ss do result := result.push (← spelling f pool.file s.nameIndex)
  for (kind,ptr,num) in [(11,6,11),(0x6ffffffd,0x6ffffffc,0x6ffffffd),(0x6ffffffe,0x6ffffffe,0x6fffffff)] do
    let tables := ss.toList.filter (·.kind == kind)
    if tables.isEmpty && (vals ptr).isEmpty && (vals num).isEmpty then
      if kind == 11 && [4,7,17,23,0x6ffffef5].any (fun k => !(vals k).isEmpty) then
        throw "symbol consumer has no declared table"
      continue
    let s ← unique tables
    let n ← unique (vals num)
    unless vals ptr == [s.va] && (kind != 11 || s.info == poolIndex) &&
        (← mapped ps s.va s.file.len) == s.file do throw "runtime table roots disagree"
    if kind == 11 then
      unless n == 24 do throw "invalid dynamic symbol stride"
    else unless (← field f (s.base+44) 4) == n do throw "version counts disagree"
  for s in ss do
    if s.kind == 11 || s.kind == 2 then
      unless s.file.len % 24 == 0 && (← field f (s.base+56) 8) == 24 do throw "invalid symbol table"
      let rows := (Array.range (s.file.len/24)).map fun i => s.file.pos+24*i
      objects := objects ++ (← rows.filterMapM (objectAt f ps ss targets))
      if s.info == poolIndex then
        let names ← rows.mapM fun p => do spelling f pool.file (← field f p 4)
        if s.kind == 11 then
          symbolDomain f ps ss s vals names
          result := result ++ (← rows.filterMapM (exportedSpelling f pool poolIndex))
        result := result ++ names
    else if s.kind == 0x6ffffffd || s.kind == 0x6ffffffe then
      let some linked := ss[s.info]? | throw "invalid version string table"
      unless linked.kind == 3 do throw "version link is not a string table"
      let active := vals (if s.kind == 0x6ffffffd then 0x6ffffffc else 0x6ffffffe) == [s.va]
      let pools := ((if active then [pool.file] else []) ++ [linked.file]).eraseDups
      let n ← field f (s.base+44) 4
      for (owner,word,_) in ← Editor.Versions.sites f size s.file.pos s.file.len n (s.kind == 0x6ffffffd) do
        if owner && l.extra.any (fun r => r.role == .owner && r.word.pos == word) then continue
        let idx ← field f word 4
        for a in pools do result := result.push (← spelling f a idx)
    else if s.info == poolIndex && s.base != ds.base then throw "uninterpreted section linked to the dynamic pool"
  return (result.toList,objects.toList)

def query (size : Nat) (l : NeededRead.Layout) := (reading size l).run

end ElfTheory.PoolUses
