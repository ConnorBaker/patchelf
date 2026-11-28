import Editor.AreaQuery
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
def layout {α : Type} (nameAt : Nat → Reading α) (f : Header.Format) (fileSize : Nat) (pos size count : Nat) (definition : Bool) :
    Reading (List (Named α)) := do
  if pos + size > fileSize then throw "version section exceeds file"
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
  return rows.filterMap Prod.snd

def sites (f : Header.Format) (fileSize pos size count : Nat) (definition : Bool) :=
  layout (fun _ => pure ()) f fileSize pos size count definition

def wordQuery (f : Header.Format) (fileSize pos size count : Nat) (definition : Bool) : Reading (List (Named Nat)) := do
  let ss ← sites f fileSize pos size count definition
  ss.mapM fun s => return (s.1,s.2.1,← field f s.2.1 4)

def words (b : ByteArray) (pos size count : Nat) (definition : Bool) : Except String (List (Bool × Nat × Nat)) :=
  (wordQuery (Header.format b) b.size pos size count definition).run.run b

end Editor.Versions
