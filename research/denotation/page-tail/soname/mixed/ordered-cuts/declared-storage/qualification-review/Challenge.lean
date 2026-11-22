import Prepared
open Patchelf Elf CLI ClassView MappedPathSet OrdinaryImage BareRunpath
def main (xs : List String) : IO Unit := do
  let [file,raw,dest] := xs | throw (IO.userError "source raw dest")
  let src ← IO.FS.readBinFile file
  let b := raw.toUTF8
  let a := args b dest file
  let o : Options := {outputPath:=some ⟨dest⟩}
  let pe ← ordinaryPathInput a src
  let s ← IO.ofExcept (pathNameSource src)
  if let some v := s then
    let os ← IO.ofExcept (pathObjects src v)
    let relative := os.filter (fun x => x.memory.pos≥0x400198 && x.memory.pos<0x400288)
    IO.println s!"objects={os.length} dynamicObjects={relative.length} extents={relative.map (fun x=>(x.memory.pos,x.memory.len))} pages={v.worlds.map Prod.fst}"
  match classify src b dest file with
  | .error why => IO.println s!"classify-error {why}"
  | .ok p =>
    IO.println s!"classify-ok {p.result.final.clean.size} cut={p.result.cut.cut} reads={p.result.cut.reads.length} clipped={(relativeReads p.result.cut.area p.result.cut.reads).eraseDups.length}"
    IO.FS.writeBinFile (dest++".forecast") p.result.final.clean
  let pref ← (preferredPathOutput a o src).toBaseIO
  IO.println s!"preferred {repr (pref.map ByteArray.size |>.mapError toString)}"
  let ord ← (ordinaryPathBody a o src false pe).toBaseIO
  IO.println s!"ordinary {repr (ord.map ByteArray.size |>.mapError toString)}"
  let y ← (flagFile a o ⟨file⟩).toBaseIO
  IO.println s!"public {repr (y.mapError toString)}"
