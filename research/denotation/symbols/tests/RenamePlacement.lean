import ElfTheory.FirstPath
import OriginalNames

namespace ElfTheory.RenamePlacement
open Editor Editor.Header FirstPath FreshSpellings

private def hashes? (src : ByteArray) (g : Removal.Roots) (sites : List Site)
    (rename : ByteArray → ByteArray) : Option Writes := do
  let old := ((sites.filter (·.symbol)).map (·.old)).toArray
  let wanted := old.map rename
  (g.sections.toList.filter fun s => s.kind == 5 || s.kind == 0x6ffffff6).mapM fun h => do
    let isGNU := h.kind != 5
    let raw := h.file.bytes src
    let observed ← (SymbolHash.observe g.f isGNU raw old).toOption
    let encoded ← ((if isGNU then SymbolHash.gnu else SymbolHash.sysv) g.f raw wanted).toOption
    guard ((SymbolHash.observe g.f isGNU encoded wanted).toOption == some observed)
    return (h.file.pos,encoded)

private def candidate (src : ByteArray) (o : Removal.Original src true) (pool : Entry)
    (l : NeededRead.Layout) (table : ByteArray) (effects : Writes) (mode : Bool) (i : Nat) : Option ByteArray := do
  let g := o.root
  let at_ ← position? o pool table.size i [] mode
  let loc ← ExtendedLoad.offer? src g.programs i at_ table.size
  let p ← backing? src (fun _ => table.size) o pool loc
  let shared := (g.f.read src 16 2).toOption == some 3 &&
    (NeededRead.values o.rows 0x6ffffffb).getLastD 0 &&& 0x08000000 == 0
  guard (!shared || pageSizes.all (preservesMap g.programs loc.programs))
  let ws := p.install table (g.f.putWord l.poolPointerWord 0 loc.va ::
    g.f.putWord l.poolSizeWord 0 table.size :: effects)
  let targets : List Area := ws.map fun w => Area.mk w.1 (ByteArray.size w.2)
  let objects ← ((PoolUses.objectsFor targets src.size g.programs g.sections g.f o.rows).run.run src).toOption
  let relocations ← RelocationTargets.rename? src g.f g.machine g.programs o.rows g.runtime
  let fixed := relocations ++ objects.flatMap fun (_,areas) => areas.map Prod.fst
  guard (targets.Pairwise (fun a b => !a.overlaps b) &&
    fixed.all (·.stop ≤ src.size) && preserves src fixed ws)
  return emit src ws

/-- The map is simultaneous. Field values, new hash and new names belong to
    the same source. The first fitting common backing emits all assignments. -/
def edit? (src : ByteArray) (rename : ByteArray → ByteArray) : Option ByteArray := do
  let o ← Removal.original? src true
  let pool ← FirstPath.pool? o
  let l ← VersionOwners.Runtime.route src
  let sites ← FreshSpellings.original? src
  let names ← sites.mapM (fun s => Site.request s rename)
  let table := pack names
  guard (sites.all fun s => table.bytes.size ≤ 256^s.word.len)
  let assigned := assignments o.root.f sites table.indices
  let edits := assigned ++ (← hashes? src o.root sites rename)
  [false,true].findSome? fun mode => (List.range o.root.programs.size).findSome? fun i =>
    candidate src o pool l table.bytes edits mode i

end ElfTheory.RenamePlacement
