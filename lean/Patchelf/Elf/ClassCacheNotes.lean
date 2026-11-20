module
public import Patchelf.Elf.ClassPlacement

@[expose] public section
namespace Patchelf.Elf.ClassView

def nixCacheNoteType : UInt32 := 0x63a86cb6
def nixCacheOwner := "NixOS\x00".toUTF8

structure RuntimeNoteArea where
  segment : Nat
  area : Span
  alignment : Nat
  sharedOrigin : Bool
  deriving Repr, BEq

structure RuntimeCacheNote where
  segment : Nat
  area : Span
  record : Span
  descriptor : Span
  deriving Repr, BEq

structure LoadPages where
  fileVA : Span
  fileBase : Nat
  zeroVA : Span
  readable : Bool
  hasFile : Bool

def loadPages (page : Nat) (p : Slot → Nat) : LoadPages :=
  let down := fun n => n/page*page
  let up := fun n => (n+page-1)/page*page
  let va := p .address
  let dataEnd := va+p .fileSize
  let memEnd := va+p .memorySize
  let start := down va
  let zeroStart := if p .fileSize == 0 then start else dataEnd
  ⟨⟨start,up dataEnd-start⟩,down (p .offset),
    ⟨zeroStart,if memEnd > dataEnd then up memEnd-zeroStart else 0⟩,
    p .flags &&& 4 != 0,p .fileSize != 0⟩

/-- Evaluate an ordered page mapping on an interval. A full file-backed map
    establishes an origin even after an earlier conflicting map. Partial maps
    must agree with that origin. Zero fill includes the possible final-page
    tail and therefore conservatively refuses some untouched padding. -/
def pageOrigin (layers : List LoadPages) (window : Span) : Option Nat :=
  layers.foldl (init := none) fun origin layer => Id.run do
    if layer.zeroVA.overlaps window then return none
    let f := layer.fileVA
    if !f.overlaps window then return origin
    if !layer.readable then return none
    if layer.hasFile && f.pos ≤ window.pos && window.pos+window.len ≤ f.pos+f.len then
      return some (layer.fileBase+window.pos-f.pos)
    return origin.filter fun o => o+f.pos == layer.fileBase+window.pos

/-- For DSOs an explicit PT_PHDR, or the first rounded map covering the file
    table, may supply l_phdr. A kernel entry can project the file-table start
    through a nominal LOAD. Check all these supplied addresses against the
    mapped file bytes, allowing the loader's file-copy fallback. -/
def checkedPages (v : View) (program : Nat → Slot → Nat) : Except String (List (List LoadPages)) := do
  let rows := (List.range v.segments.size).map program
  let loads := rows.filter (fun p => p .kind == 1)
  let mut worlds := []
  for page in [4096,8192,16384,32768,65536] do
    if !(loads.all fun p => p .address%page == p .offset%page) then continue
    let layers := loads.map (loadPages page)
    let mut targets := rows.filterMap fun p =>
      if p .kind == 6 && p .address != 0 then some (p .address) else none
    for (p,l) in loads.zip layers do
      let nom := p .offset ≤ v.pht.pos && v.pht.pos < p .offset+p .fileSize
      let inPage := l.fileBase ≤ v.pht.pos && v.pht.pos+v.pht.len ≤ l.fileBase+l.fileVA.len
      if nom || inPage then targets := (l.fileVA.pos+v.pht.pos-l.fileBase) :: targets
    for addr in targets do
      need (pageOrigin layers ⟨addr,v.pht.len⟩ == some v.pht.pos)
        "runtime program table has conflicting page backing"
    worlds := layers :: worlds
  need (!worlds.isEmpty) "no supported page size for LOAD offsets"
  return worlds

/-- The proposed loader walks a PT_NOTE's memory extent at its virtual address.
    Keep every compatible page-world origin until the bytes are interpreted. -/
def runtimeNoteAreas (v : View) (size : Nat) (program : Nat → Slot → Nat) :
    Except String (List RuntimeNoteArea) := do
  let worlds ← checkedPages v program
  let mut areas := []
  for i in [:v.segments.size] do
    let p := program i
    if p .kind != 4 || p .memorySize < 12 then continue
    let align := max 4 (p .alignment)
    if align &&& (align-1) != 0 then continue
    let covered := (List.range v.segments.size).any fun j =>
      let load := program j
      load .kind == 1 && load .address ≤ p .address &&
        p .address+p .memorySize ≤ load .address+load .memorySize
    if covered then
      let window := Span.mk (p .address) (p .memorySize)
      let origins ← worlds.mapM fun layers => do
        let some origin := pageOrigin layers window | throw "mapped NOTE lacks a complete file origin"
        return origin
      let distinct := origins.eraseDups
      for origin in distinct do
        let area := Span.mk origin window.len
        need (area.within size) "mapped NOTE file origin outside the file"
        areas := ⟨i,area,align,distinct.length == 1⟩ :: areas
  return areas.reverse

/-- Decode complete NOTE records using segment-relative alignment. The projection
    receives the record, name and descriptor spans relative to the supplied window. -/
def recordsIn (f : Format) (a : RuntimeNoteArea) (bytes : ByteArray)
    (select : Nat → Span → Span → Span → Option α) : Except String (List α) := do
  need (bytes.size == a.area.len && a.alignment ≥ 4) "invalid runtime NOTE window"
  let align := fun n => (n+a.alignment-1)/a.alignment*a.alignment
  let rec walk (pos : Nat) (acc : List α) : Nat → Except String (List α)
    | 0 => pure acc.reverse
    | fuel+1 => do
      if bytes.size < pos+12 then return acc.reverse
      let nameSize := f.read bytes pos 4
      let descSize := f.read bytes (pos+4) 4
      let kind := f.read bytes (pos+8) 4
      let name := pos+12
      let desc := pos+align (12+nameSize)
      let after := desc+descSize
      -- The loader stops this segment before inspecting an out-of-bounds
      -- name or descriptor. Earlier records and the next PT_NOTE still count.
      if name+nameSize > bytes.size || after > bytes.size then return acc.reverse
      let next := min bytes.size (pos+align (after-pos))
      let selected := select kind ⟨pos,next-pos⟩ ⟨name,nameSize⟩ ⟨desc,descSize⟩
      let acc := match selected with | some value => value :: acc | none => acc
      walk next acc fuel
  walk 0 [] (bytes.size/12+1)

def cacheNotesIn (f : Format) (a : RuntimeNoteArea) (bytes : ByteArray) :
    Except String (List RuntimeCacheNote) := do
  let absolute := fun (s : Span) => Span.mk (a.area.pos+s.pos) s.len
  let notes ← recordsIn f a bytes fun kind record name desc =>
    if kind == nixCacheNoteType.toNat && name.bytes bytes == nixCacheOwner then
      some ⟨a.segment,a.area,absolute record,absolute desc⟩
    else none
  need (a.sharedOrigin || notes.isEmpty) "mapped cache location depends on the loader page size"
  return notes

abbrev NoteMeaning := Nat × ByteArray × ByteArray

/-- Ordered note type, name and descriptor for each program row. Padding and
    placement are erased. All supported page worlds must agree on the result. -/
def View.noteMeanings (v : View) (src : ByteArray) : Except String (Array (List NoteMeaning)) := do
  let program := fun i => v.format.field src v.format.program (v.phBase i)
  let areas ← runtimeNoteAreas v src.size program
  let mut observed : Array (Option (List NoteMeaning)) := Array.replicate v.segments.size none
  for a in areas do
    let bytes := a.area.bytes src
    let notes ← recordsIn v.format a bytes fun kind _ name desc =>
      some (kind,name.bytes bytes,desc.bytes bytes)
    if let some previous := observed[a.segment]! then
      need (previous == notes) "retained NOTE meanings depend on the loader page size"
    observed := observed.set! a.segment (some notes)
  return observed.map (·.getD [])

/-- The requested cache may be removed or rebuilt. Other nonempty NOTE groups
    are observed in program-table order, independently of their numeric indices. -/
abbrev RetainedNotes := List (List NoteMeaning)

def retainedNotes (src : ByteArray) : Except String RetainedNotes := do
  let v ← view src
  let groups ← v.noteMeanings src
  return groups.toList.filterMap fun rows =>
    let kept := rows.filter fun (kind,name,_) =>
      !(kind == nixCacheNoteType.toNat && name == nixCacheOwner)
    if kept.isEmpty then none else some kept

def checkRetainedNotes (expected : RetainedNotes) (out : ByteArray) : Except String Unit := do
  unless (← retainedNotes out) == expected do
    throw "cache edit changes another mapped NOTE"

def RuntimeNoteArea.readAll (f : Format) (src : ByteArray) (areas : List RuntimeNoteArea) :
    Except String (List RuntimeCacheNote) := do
  return (← areas.mapM (fun a => cacheNotesIn f a (a.area.bytes src))).flatten

def View.notesWith (v : View) (src : ByteArray) (program : Nat → Slot → Nat) :
    Except String (List RuntimeCacheNote) := do
  let areas ← runtimeNoteAreas v src.size program
  RuntimeNoteArea.readAll v.format src areas

def View.runtimeCacheNotes (v : View) (src : ByteArray) : Except String (List RuntimeCacheNote) :=
  v.notesWith src (fun i => v.format.field src v.format.program (v.phBase i))

end Patchelf.Elf.ClassView
