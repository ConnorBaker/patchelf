import Editor.Linkage
import ElfTheory.LoadMapping
import ElfTheory.RemovalNames
import ElfTheory.PoolUses

namespace ElfTheory.FirstPathO32
open Editor Editor.Header Dynamic.Linkage

/-- On GNU o32 the runtime can bind through the implicit primary GOT and an
    independently addressed PLT. Resolve the REL jump entries on the original. -/
private def jumps? (src : ByteArray) (g : Removal.Roots) (rows : List Removal.Row)
    (symbols : Nat) : Option (List Area) := do
  let vals := NeededRead.values rows
  if (vals 23).isEmpty then
    guard ([2,20,0x70000032].all fun t => (vals t).isEmpty)
    return []
  let [va] := vals 23 | none
  let [len] := vals 2 | none
  let [plt] := vals 0x70000032 | none
  guard (vals 20 == [17] && len % 8 == 0)
  if len == 0 then return []
  let table ← ((NeededRead.mapped g.programs va len g.pages).run.run src).toOption
  guard (table.stop ≤ src.size)
  for i in [:len/8] do
    let pos := table.pos + 8*i
    let dest ← (g.f.read src pos 4).toOption
    let info ← (g.f.read src (pos+4) 4).toOption
    guard (0 < info/256 && info/256 < symbols && info%256 == 127 &&
      dest % 4 == 0 && (Area.mk (plt+8) (len/2)).covers ⟨dest,4⟩)
  return [⟨va,len⟩]

/-- Original cells whose initial values the GOT, lazy PLT, debugger and
    declared-object readers require through the proposed LOAD extension. -/
def support? (src : ByteArray) (g : Removal.Roots) (rows : List Removal.Row) (ps : Array Entry)
    (targets : List Area) : Option (List Area × List Area) := do
  let runtime ← g.runtime
  guard (g.machine == 8 && g.pages.contains 4096 && g.pages.all (compatible ps))
  let value := fun t => unique (NeededRead.values rows t) "missing or duplicate dynamic table tag"
  let symVA ← (value 6).toOption
  let [sym] := g.sections.toList.filter (fun s => s.kind == 11 && s.va == symVA) | none
  guard (NeededRead.values rows 11 == [16] && sym.file.stop ≤ src.size)
  let symFile ← ((NeededRead.mapped g.programs sym.va sym.file.len g.pages).run.run src).toOption
  guard (symFile == sym.file)
  let relative := rows.zipIdx.filterMap fun ((tag,v),i) =>
    if tag == 0x70000035 then some (runtime.file.pos+8*i+4,v) else none
  let got ← (mipsGOT src g.programs g.sections runtime sym g.pages (rows.map Prod.fst) value relative).toOption
  let jumps ← jumps? src g rows (sym.file.len/16)
  let objects ← ((PoolUses.objectsFor targets src.size g.programs g.sections g.f rows).run.run src).toOption
  let files := LoadMapping.originalFiles? src g.programs g.pages
  let jumpBytes ← files jumps
  let reads ← files (got.ranges ++ objects.map Prod.fst)
  let writes ← LoadMapping.originalFiles? src g.programs g.pages got.destinations 6
  let inputs := g.named.file :: (g.sections.toList.filter (fun s => s.kind != 1 && s.kind != 8)).map (·.file)
  guard (writes.all fun w => (jumpBytes ++ inputs).all (!w.overlaps ·))
  return ((symFile :: jumpBytes ++ reads ++ writes).eraseDups,got.destinations)

def protect? (src : ByteArray) (g : Removal.Roots) (rows : List Removal.Row) (ps : Array Entry) (targets : List Area) :=
  Prod.fst <$> support? src g rows ps targets

end ElfTheory.FirstPathO32
