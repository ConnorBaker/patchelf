import OriginalField
open Patchelf Elf ClassView Encoder Writer CLI MappedPathSet
namespace OriginalField

def layout (e edited : ElfFile) (s : PathNameSource) :=
  prepLayoutForEncodeWith (some (s.worlds.foldl (fun p world => max p world.1) 0))
    (syncDtStrszInFile edited) (some (edited.sections.mapIdx fun i _ => some i == e.dynstrIdx))
    (fun t => syncDtAddrTagsInFile t (placedAddress e t)) true

def table (l : ElfFile) (i : Nat) := do
  let d ← l.dynamicIdx
  let header ← l.sections[d]?
  let rows ← l.dynamic
  let row ← rows[i]?
  return (d, (⟨header.offset.val,rows.size*Layout.dynEntrySize⟩ : Span),i,rows,row)

def tail (src : ByteArray) (e : ElfFile) : Span :=
  let n := (FileTrailer.split src e).body.size
  ⟨n,src.size-n⟩

def input (src : ByteArray) (e : ElfFile) (reads : List Span) : FileTrailer.Input :=
  let parts := FileTrailer.split src e
  let t := tail src e
  let cells := (relativeReads t reads).eraseDups
  {parts with holes := parts.holes ++ (cells.map fun r => ⟨t.pos+r.pos,t.pos+r.pos+r.len⟩).toArray}

def finish (src : ByteArray) (e : ElfFile) (reads : List Span) (l : ElfFile) : Except String ByteArray := do
  let out ← FileTrailer.restore src e (input src e reads) (encodeBody l)
  need ((← ownedSectionSymbols src) == (← ownedSectionSymbols out)) "changed section symbol"
  return out

end OriginalField
