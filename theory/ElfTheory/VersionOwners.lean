import ElfTheory.NeededRead
import ElfTheory.LinkedOwners

namespace ElfTheory.VersionOwners
open Acquisition Editor.Header NeededRead

abbrev Layout := NeededRead.Layout

/-- The active Verneed header's vn_file names a provider in the same DT_STRTAB
    as DT_NEEDED. Follow vn_next with the existing counted-chain interpretation.
    The Vernaux records describe another observation (the versions requested). -/
private def reader (address : Address) : NeededRead.OwnerReader where
  address := address
  wanted k := k == 0x6ffffffe || k == 0x6fffffff
  sites size f ps entries := do
    match NeededRead.values entries 0x6ffffffe, NeededRead.values entries 0x6fffffff with
    | [], [] => return []
    | [va], [count] =>
      let start ← address ps va 16
      unless va % 4 == 0 do throw "unaligned version-need root"
      Editor.Versions.chain f start.pos size count 16 fun pos _ => do
        let mapped ← address ps (va+(pos-start.pos)) 16
        unless mapped.pos == pos && (← field f pos 2) == 1 do
          throw "version-need address or revision differs"
        if h : pos+8 ≤ size then return [⟨pos+4,by omega⟩]
        else throw "truncated version-need owner"
    | _, _ => throw "missing or ambiguous version-need metadata"

/-- Nominal version-owner names remain available without a section directory. -/
def names (src : ByteArray) : Option (List ByteArray × List ByteArray) := do
  let l ← NeededRead.routeWith (reader backing) src
  let os := l.extra.filter (fun r => r.role == .owner)
  return (← NeededRead.namesAt src l, ← os.mapM (·.name src))

def routeViewAt (address : Address) :=
  NeededRead.routeWithView { reader address with linked := LinkedOwners.sites, nameTables := LinkedOwners.nameTables }
abbrev routeAt (address : Address) (src : ByteArray) := routeViewAt address src
abbrev routeView := routeViewAt backing
abbrev route := routeAt backing

abbrev Observation := Role × ByteArray

@[inline] abbrev observeRefWith (name : Ref → Option ByteArray) (r : Ref) : Option Observation :=
  (name r).map (r.role,·)

/-- Role tags and multiplicity remain visible, including every RPATH and RUNPATH. -/
def observeWith (layout : Option Layout) (name : Ref → Option ByteArray) : Option (List Observation) := do
  (← layout).refs.mapM (observeRefWith name)

abbrev observeRef (src : ByteArray) := observeRefWith (·.name src)
abbrev observeRefView (v : View) := observeRefWith (·.nameView v)
abbrev observeAt (address : Address) (src : ByteArray) := observeWith (routeAt address src) (·.name src)
abbrev observeViewAt (address : Address) (v : View) := observeWith (routeViewAt address v) (·.nameView v)
theorem observeViewAt_source (address : Address) (src : ByteArray) : observeViewAt address (View.source src) = observeAt address src :=
  congrArg (observeWith (routeAt address src)) (funext fun r => Ref.nameView_source r src)

abbrev observe := observeAt backing
abbrev observeView := observeViewAt backing
@[simp] theorem observeView_source (src : ByteArray) : observeView (View.source src) = observe src := observeViewAt_source backing src

namespace Runtime
abbrev routeView := routeViewAt loaded
abbrev route := routeAt loaded
abbrev observe := observeAt loaded
abbrev observeView := observeViewAt loaded
abbrev observeView_source := observeViewAt_source loaded
end Runtime
end ElfTheory.VersionOwners
