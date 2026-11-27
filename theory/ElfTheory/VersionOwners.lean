import ElfTheory.NeededRead
import ElfTheory.LinkedOwners

namespace ElfTheory.VersionOwners
open Acquisition Editor.Header NeededRead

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
      let start ← NeededRead.mapped ps.toArray va 16
      unless va % 4 == 0 do throw "unaligned version-need root"
      Editor.Versions.chain f start.pos size count 16 fun pos _ => do
        let mapped ← NeededRead.mapped ps.toArray (va+(pos-start.pos)) 16
        unless mapped.pos == pos && (← field f pos 2) == 1 do
          throw "version-need address or revision differs"
        if h : pos+8 ≤ size then return [⟨pos+4,by omega⟩]
        else throw "truncated version-need owner"
    | _, _ => throw "missing or ambiguous version-need metadata"

/-- Runtime owner names alone remain available without a section directory. -/
def names (src : ByteArray) : Option (List ByteArray × List ByteArray) := do
  let l ← NeededRead.routeWith reader src
  let os := l.extra.filter (fun r => r.role == .owner)
  return (← NeededRead.namesAt src l, ← os.mapM (·.name src))

def routeView := NeededRead.routeWithView { reader with linked := LinkedOwners.sites, nameTables := LinkedOwners.nameTables }

abbrev route (src : ByteArray) := routeView src

abbrev Observation := Role × ByteArray

@[inline] abbrev observeRefWith (name : Ref → Option ByteArray) (r : Ref) : Option Observation :=
  (name r).map (r.role,·)

/-- Role tags and multiplicity remain visible, including every RPATH and RUNPATH. -/
def observeWith (layout : Option Layout) (name : Ref → Option ByteArray) : Option (List Observation) := do
  (← layout).refs.mapM (observeRefWith name)

abbrev observeRef (src : ByteArray) := observeRefWith (·.name src)
abbrev observeRefView (v : View) := observeRefWith (·.nameView v)
abbrev observe (src : ByteArray) := observeWith (route src) (·.name src)
abbrev observeView (v : View) := observeWith (routeView v) (·.nameView v)

@[simp] theorem observeView_source (src : ByteArray) : observeView (View.source src) = observe src :=
  congrArg (observeWith (route src)) (funext fun r => Ref.nameView_source r src)

end ElfTheory.VersionOwners
