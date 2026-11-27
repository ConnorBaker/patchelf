import ElfTheory.FirstPathPublication
open ElfTheory Editor Header

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected official AMD64 input")
  let src ← IO.FS.readBinFile path
  let n := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let some (o,pool) := FirstPath.original? src n | throw (IO.userError "no original")
  for i in [:o.root.programs.size] do
    let width := pool.file.len+n.size+1
    let some pos := ExtendedLoad.start? src o.root.programs i pool.alignment width | continue
    let some loc := ExtendedLoad.offer? src o.root.programs i pos width | continue
    let some p := FirstPath.bind? src n o pool loc [] | continue
    unless p.permitted && p.certificate?.isSome do continue
    let g := o.root
    let scalars := o.rows.zipIdx.filterMap fun ((tag,_),j) =>
      if tag == 5 || tag == 10 then some (g.f.putWord g.named.file.pos ((2*j+1)*g.f.width)
        (if tag == 5 then p.va else p.payload.size)) else none
    let ws := p.metadata ++ scalars ++ [(src.size,p.appended)]
    let image := emit src ws
    let some f := Removal.original? image | throw (IO.userError "no rebound directory")
    let some held := Removal.protected? image f.root f.rows f.rows | throw (IO.userError "no rebound subscribers")
    let some old := Removal.protected? src g o.rows o.rows | throw (IO.userError "no old subscribers")
    let word := Addition.Selection.runpath.word f 0
    let before := filePage? g.programs 4096 0x401000 0x401001
    let after := filePage? f.root.programs 4096 0x401000 0x401001
    unless FirstPath.set? src n == some p.output && f.root.named.file == g.named.file &&
        f.root.runtime.va == g.runtime.va && f.lines == o.lines && !LoadMapping.agrees g.programs f.root.programs &&
        before.isNone && after == some (5,4096) && (Addition.supplied? src [n] .runpath ws).isNone &&
        Addition.wordFits src old g.f word pool.file.len && !Addition.wordFits image held f.root.f word pool.file.len &&
        (Addition.resident? image held f.root.f word f.tables (fun _ => n)).isNone do
      throw (IO.userError "comparison changed")
    IO.println s!"LOAD {i}, sizes {src.size}→{image.size}, page {before}→{after}, index {pool.file.len} at {word}, held {held.filter (·.covers ⟨word,g.f.width⟩) |>.map (fun a => (a.pos,a.len))}"
    return
  throw (IO.userError "no source-qualified EOF offer")
