import ElfTheory.Neutral
open ElfTheory Editor Header
def main (args : List String) : IO Unit := do
  let [file,word,dir,lo,len] := args | throw (IO.userError "expect input, spelling, directory")
  let src ← IO.FS.readBinFile file
  let n := word.toUTF8
  let some o := Removal.original? src true | throw (IO.userError "no original")
  let some (_,i) := o.rows.zipIdx.find? (fun e => e.1.1 == 1) | throw (IO.userError "no NEEDED")
  let addr := o.root.named.file.pos+(2*i+1)*o.root.f.width
  let allow := (Area.mk lo.toNat! len.toNat!).covers
  for (name,held) in [("free",([] : List Area)),("prior",[⟨addr,1⟩]),("adjacent",[⟨addr+7,1⟩])] do
    let stage := Neutral.supply? allow held src [n] false
    IO.println s!"{name} stage={stage.isSome} at {addr} writes={stage.map (List.map Prod.fst)}"
    if let some ws := stage then IO.FS.writeBinFile (dir++"/stage-"++name) (emit src ws)
    for (key,sel) in [("set",Addition.Selection.runpath),("add",Addition.Selection.needed)] do
      let o := Neutral.run? allow src n sel held
      IO.println s!"{name} {key}: {o.map ByteArray.size}"
      if let some b := o then IO.FS.writeBinFile (dir++"/"++key++"-"++name) b
