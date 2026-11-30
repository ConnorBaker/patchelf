import Editor.Linkage
open Acquisition

namespace Editor.Versions

private abbrev E := Except String
abbrev Named (α : Type) := Bool × Nat × α

/-- Follow the successor offsets in one counted version-record chain. -/
def chain {α : Type} (f : Header.Format) (start stop count width : Nat)
    (visit : Nat → Nat → Reading (List α)) (maxResults : Option Nat := none) : Reading (List α) := do
  if count == 0 || start + count * width > stop then throw "invalid version record count"
  let mut pos := start
  let mut refs := #[]
  for i in [:count] do
    if pos % 4 != 0 || pos + width > stop then throw "invalid version record extent"
    let delta ← field f (pos + width - 4) 4
    let limit := if delta == 0 then stop else pos + delta
    unless (delta == 0) == (i + 1 == count) && pos + width ≤ limit && limit ≤ stop do
      throw "invalid version record link"
    refs := refs ++ (← visit pos limit).toArray
    if maxResults.any (refs.size > ·) then throw "overlapping version records"
    pos := limit
  return refs.toList

/-- Decode one SHT_GNU_verneed or SHT_GNU_verdef section with
    its declared record count. Each result is (is vn_file, file offset, string index).
    The caller elects the linked pool and checks its runtime address and count. -/
private def records {α β : Type} (project : List (Header.Area × Option (Named α)) → β) (nameAt : Nat → Reading α) (f : Header.Format) (pos size count : Nat) (definition : Bool) :
    Reading β := do
  let read := field f
  let head := if definition then 20 else 16
  let auxWidth := if definition then 8 else 16
  let rows ← chain f pos (pos + size) count head (fun base _ => do
    unless (← read base 2) == 1 do throw "unsupported version record revision"
    let n ← read (base + (if definition then 6 else 2)) 2
    let aux ← read (base + head - 8) 4
    if aux < head then throw "version auxiliary overlaps header"
    let names ← chain f (base + aux) (pos + size) n auxWidth fun a _ => do
      let name := if definition then a else a + 8
      return [(Header.Area.mk a auxWidth, some (false, name, ← nameAt name))]
    let file ← if definition then pure none else pure (some (true, base + 4, ← nameAt (base + 4)))
    return (Header.Area.mk base head, file) :: names) (if definition then none else some (size / 8))
  let sorted := rows.mergeSort (fun a b => a.1.pos ≤ b.1.pos)
  let aux := fun (r : Header.Area × Option (Named α)) => r.2.any (fun v => !v.1)
  unless (sorted.zip sorted.tail).all (fun (a,b) => a.1.stop ≤ b.1.pos ||
    (definition && aux a && aux b && a.1.pos == b.1.pos)) do throw "overlapping version records"
  return project rows

def layout {α : Type} (nameAt : Nat → Reading α) (f : Header.Format) (size pos len count : Nat) (definition : Bool) := do
  if pos + len > size then throw "version section exceeds file"
  records (·.filterMap Prod.snd) nameAt f pos len count definition

def sites (f : Header.Format) (fileSize pos size count : Nat) (definition : Bool) :=
  layout (fun _ => pure ()) f fileSize pos size count definition

def wordQuery (f : Header.Format) (fileSize pos size count : Nat) (definition : Bool) : Reading (List (Named Nat)) := do
  let ss ← sites f fileSize pos size count definition
  ss.mapM fun s => return (s.1,s.2.1,← field f s.2.1 4)

def words (b : ByteArray) (pos size count : Nat) (definition : Bool) : Except String (List (Bool × Nat × Nat)) :=
  (wordQuery (Header.format b) b.size pos size count definition).run.run b

/-- Original file intervals of each active version record and selector. Relative
    record offsets are traversed by the same grammar as the named reader. -/
def runtimeAreas (src : ByteArray) (ps ss : Array Header.Entry) : E (List Header.Area) := do
  let f := Header.format src
  let pages := Header.pageSizes.filter (Header.compatible ps)
  let mut held := []
  for p in ps do
    if p.kind != 2 then continue
    let rows ← Dynamic.queryWords f (p.file.bytes src)
    let values := fun k => rows.filterMap fun (t,v) => if k == t then some v else none
    let one := fun k => Dynamic.Linkage.unique (values k) "missing or ambiguous runtime owner"
    let atFile := fun va len => do
      let (_,off) ← Dynamic.Linkage.mapped ps ⟨va,len⟩
      unless off+len ≤ src.size && Dynamic.Linkage.visibleWith 4 ps pages off va len do throw "unavailable runtime field"
      return off
    let stopped : Header.Area := ⟨p.file.pos,2*f.width*rows.length⟩
    unless (← atFile p.va stopped.len) == stopped.pos do throw "DYNAMIC backing differs"
    let unused := if rows.getLast?.any (·.1 == 0) then f.width else 0
    held := ⟨stopped.pos,stopped.len-unused⟩ :: held
    for (ptr,num,defs) in [(0x6ffffffe,0x6fffffff,false),(0x6ffffffc,0x6ffffffd,true)] do
      if (values ptr).isEmpty && (values num).isEmpty then continue
      let va ← one ptr
      let pos ← atFile va 1
      let sites ← (records (·.map Prod.fst) (fun _ => pure ()) f pos (src.size-pos) (← one num) defs).run.run src
      for a in sites do
        unless (← atFile (va+a.pos-pos) a.len) == a.pos do throw "version record backing differs"
      held := sites ++ held
    for (ptr,num) in [(5,10),(0x6ffffeff,0x6ffffdfe),(0x6ffffff0,0)] do
      if (values ptr).isEmpty then continue
      let len ← if num != 0 then one num else do
        let sym ← one 6
        let s ← Dynamic.Linkage.unique (ss.toList.filter fun s => s.kind == 11 && s.va == sym) "missing symbol roster"
        let stride ← one 11
        unless stride == f.pick 16 24 && s.file.len % stride == 0 do throw "invalid symbol stride"
        pure (2*(s.file.len/stride))
      if len > 0 then
        let va ← one ptr
        held := Header.fileReaders ps [⟨va,len⟩] ++ held
  return held

end Editor.Versions
