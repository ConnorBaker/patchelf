import ElfTheory.FirstPath
import Editor.Dynamic

open ElfTheory Editor Header

private def reads (src : ByteArray) := do
  let o ← Removal.original? src true
  let g := o.root
  let broad := Dynamic.memorySupport src g.programs g.sections (some g.runtime) none (some g.pages)
  let selected := ((RelocationTargets.reading src.size g.f g.machine g.programs o.rows g.runtime).run.run src).toOption
  return (broad, selected, g.programs, NeededRead.values o.rows 3)

private def coordinates (areas : List Area) := areas.map fun a => (a.pos, a.len)

def main (args : List String) : IO Unit := do
  let one :: two :: stride :: stock := args | throw <| IO.userError "expected size-one, size-two, section-stride, stock inputs"
  let some (some a, some (fixed, [(x,xs)]), ps, [got]) := reads (← IO.FS.readBinFile one)
    | throw <| IO.userError "size-one readers"
  let some (some b, some (fixed', [(y,ys)]), _, _) := reads (← IO.FS.readBinFile two)
    | throw <| IO.userError "size-two readers"
  unless a.ranges == b.ranges && a.destinations == b.destinations && fixed == fixed' &&
    x.pos == y.pos && x.len == 1 && y.len == 2 && !xs.isEmpty && !ys.isEmpty &&
    xs == fileReaders ps [x] && ys == fileReaders ps [y] && xs != ys do
    throw <| IO.userError "projection discriminator failed"
  let hooks := Area.mk (got+8) 16
  let cells := fileReaders ps [hooks]
  unless !cells.isEmpty && cells.all (fun c => fixed.any (·.covers c)) &&
      !(a.ranges ++ a.destinations).any (·.overlaps hooks) do
    throw <| IO.userError "lazy hook comparison failed"
  IO.println s!"broad VA (pos,len): ranges {repr (coordinates a.ranges)}, destinations {repr (coordinates a.destinations)}"
  IO.println s!"selected fixed file ranges {repr (coordinates fixed)}; hooks {repr (coordinates cells)}"
  IO.println s!"selected symbol VA/size {repr (coordinates [x,y])}, file ranges {repr (coordinates xs,coordinates ys)}"
  let some (none, some _, _, _) := reads (← IO.FS.readBinFile stride)
    | throw <| IO.userError "runtime RELA stride and section declaration have different readers"
  for path in stock do
    let some (some _, selected, _, _) := reads (← IO.FS.readBinFile path)
      | throw <| IO.userError s!"broad acquisition failed: {path}"
    let amd64 := path.endsWith "-amd64"
    unless selected.isSome == amd64 do throw <| IO.userError s!"unexpected ELF64 RELA election: {path}"
