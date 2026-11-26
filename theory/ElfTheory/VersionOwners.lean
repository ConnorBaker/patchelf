import ElfTheory.NeededRead
import Editor.Versions

namespace ElfTheory.VersionOwners
open Acquisition Editor.Header

abbrev Layout := NeededRead.Layout

/-- The active Verneed header's vn_file names a provider in the same DT_STRTAB
    as DT_NEEDED. Follow vn_next with the existing counted-chain interpretation.
    The Vernaux records describe another observation (the versions requested). -/
private def reader : NeededRead.OwnerReader where
  wanted k := k == 0x6ffffffe || k == 0x6fffffff
  sites size f ps entries := do
    match NeededRead.values entries 0x6ffffffe, NeededRead.values entries 0x6fffffff with
    | [], [] => return []
    | [va], [count] =>
      let start ← NeededRead.backing ps va 16
      unless va % 4 == 0 do throw "unaligned version-need root"
      Editor.Versions.chain f start.pos size count 16 fun pos _ => do
        let mapped ← NeededRead.backing ps (va+(pos-start.pos)) 16
        unless mapped.pos == pos && (← field f pos 2) == 1 do
          throw "version-need address or revision differs"
        if h : pos+8 ≤ size then return [⟨pos+4,by omega⟩]
        else throw "truncated version-need owner"
    | _, _ => throw "missing or ambiguous version-need metadata"

def route := NeededRead.routeWith reader

def slots (l : Layout) : List (Nat × Nat) :=
  l.slots.map (·,8) ++ l.owners.map (·,4)

def namesAt (src : ByteArray) (l : Layout) : Option (List ByteArray × List ByteArray) := do
  let spell := Indirect.spelling (l.pool.bytes src)
  let group := fun width (ps : List Nat) => ps.mapM fun p => (Word.readAt src p width).bind spell
  return (← group 8 l.slots, ← group 4 l.owners)

def names (src : ByteArray) := (route src).bind (namesAt src)

theorem route_stable {src out : ByteArray} {l : Layout} (h : route src = some l)
    (size : out.size = src.size) (keep : ∀ a ∈ l.frame, a.bytes out = a.bytes src) :
    route out = some l := NeededRead.routeWith_stable h size keep

theorem pool_in_bounds {src : ByteArray} {l : Layout} (h : route src = some l) :
    l.pool.stop ≤ src.size := (NeededRead.routeWith_bounds h).1

theorem slots_in_bounds {src : ByteArray} {l : Layout} (h : route src = some l) :
    ∀ p ∈ slots l, p.1+p.2 ≤ src.size := by
  obtain ⟨_,h8,h4⟩ := NeededRead.routeWith_bounds h
  intro p hp
  rcases List.mem_append.mp hp with hm | hm
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact h8 i hi
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact h4 i hi

end ElfTheory.VersionOwners
