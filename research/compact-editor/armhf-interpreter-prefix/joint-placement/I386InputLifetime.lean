import ElfTheory.Removal

open ElfTheory Editor.Header

/-- Isolate the relocation subscriber from the separately qualified symbol roster.
    Both virtual instances use the actual DT_DEBUG bytes of the stock i386 file. -/
def main (args : List String) : IO Unit := do
  let [stock] := args | throw <| IO.userError "pass no-rpath-i386"
  let src ← IO.FS.readBinFile stock
  let some o := Removal.original? src true | throw <| IO.userError "original roots"
  let g := o.root
  let f := g.f
  let some last := g.programs.back? | throw <| IO.userError "last program header"
  let some index := o.rows.findIdx? (fun r => r.1 == 21) | throw <| IO.userError "DT_DEBUG"
  let off := g.runtime.file.pos+8*index
  let debug := g.runtime.va+8*index
  let copy := 0x09000000+off
  let pht := ([1,off,copy,copy,16,16,6,4096].map (f.encode · 4)).foldl (· ++ ·) ByteArray.empty
  let sameBytes := emit src [(last.base,pht)]
  let some original := Removal.original? sameBytes true | throw <| IO.userError "private LOAD"
  let ps := original.root.programs
  let [rel] := NeededRead.values original.rows 17 | throw <| IO.userError "DT_REL"
  let .ok entry := (NeededRead.mapped ps rel 8).run.run sameBytes | throw <| IO.userError "REL table"
  let rows := original.rows.filter fun r => ![23,20,2,3].contains r.1
  for (addr,allowed) in [(debug,false),(copy,true)] do
    let uses := rows.map fun (t,v) => (t,if t == 6 then addr-2*16 else v)
    let sym := (RelocationTargets.reading src.size f 3 ps uses g.runtime).run.run sameBytes
    unless sym.isOk == allowed do throw <| IO.userError s!"symbol row at {addr}: {sym.isOk}"
    let explicit := emit sameBytes [(entry.pos,f.encode (addr+4) 4),(entry.pos+4,f.encode 8 4)]
    let word := (RelocationTargets.reading src.size f 3 ps rows g.runtime).run.run explicit
    unless word.isOk == allowed do throw <| IO.userError s!"implicit word at {addr+4}: {word.isOk}"
    IO.println s!"original symbol row and implicit addend at VA {addr}, admitted {allowed}"
