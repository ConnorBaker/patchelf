import ElfTheory.FirstPathO32

namespace Fixed
open Editor Header ElfTheory

/-- At a fixed table base an old relative row moves one stride to the right. -/
def edit (src : ByteArray) : Except String ByteArray := do
  let some o := Removal.original? src true | throw "original dynamic interpretation"
  let g := o.root
  if o.rows.any (·.1 == 21) then return src
  let mips := g.machine == 8
  let stride := 2*g.f.width
  let table := g.named.file.bytes src
  unless (o.rows.length+1)*stride ≤ table.size do throw "no spare dynamic slot"
  let newRows := (21,0) :: o.rows.map fun (tag,val) =>
    (tag, if mips && tag == 0x70000035 then (val + g.f.limit - stride) % g.f.limit else val)
  let raw := DynamicRows.write g.f table newRows
  let writes := [(g.named.file.pos,raw)]
  let targets := [g.named.file]
  let some held := if mips then FirstPathO32.protect? src g o.rows g.programs targets
    else Removal.subscribers? src g o.rows targets | throw "original memory subscribers"
  -- No direct DYNAMIC operand is adjusted in the supported GNU O32 main.
  let some frame := Removal.licensesStartup? src g o.rows (if mips then o.rows else newRows)
    held (processorTag := fun tag => mips && Dynamic.Linkage.o32Tag tag) | throw "startup frame"
  unless preserves src ((Removal.roots src.size true).run.spans src ++ frame) writes do throw "changed original subscriber"
  let out := emit src writes
  let some after := Removal.original? out true | throw "fresh dynamic interpretation"
  unless after.root.runtime.va == g.runtime.va && after.root.named.file == g.named.file && after.rows == newRows && after.lines == o.lines &&
    ResolutionNote.state out == ResolutionNote.state src do throw "fresh file observations"
  return out

end Fixed
