import HeaderRoles
open HeaderRoles Editor Header
def main (args : List String) : IO Unit := do
  let [file,name,dest] := args | throw (IO.userError "source name destination")
  let src ← IO.FS.readBinFile file
  let b := name.toUTF8
  let some ext := (extensions src b).head? | throw (IO.userError "no extensions")
  let ps := (← IO.ofExcept (readDirectory src)).1.2
  let some l := ps[ext.index]? | throw (IO.userError "missing LOAD")
  let later := l.file.stop+256-(b.size+1)
  let mut made := false
  for pos in [l.file.stop,later] do
    let loc := ElfTheory.ExtendedLoad.offer? src ps ext.index pos (b.size+1)
    let ws := (prepare src (some b) none true (some {ext with pos})).bind (·.choose src)
    IO.println s!"{pos} typed={loc.isSome} admitted={ws.isSome} selected={(extensions src b).any (·.pos == pos)}"
    if let some xs := ws then
      IO.FS.writeBinFile (dest++toString pos) (emit src xs)
      made := true
  unless made do throw (IO.userError "no usable placement")
