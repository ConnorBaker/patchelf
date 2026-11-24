import Editor.Dynamic

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected GNU static IA-64 executable")
  let src ← IO.FS.readBinFile file
  let ((_,ps),(_,ss)) ← IO.ofExcept (Editor.Header.readDirectory src)
  let some m := Editor.Dynamic.memorySupport src ps ss | throw (IO.userError "missing memory support")
  let base := 0x4000000000000000
  let spans := [(0xf0,32), (0x110,16), (0x120,24)]
  unless m.destinations.isEmpty && spans.all (fun (pos,len) => m.ranges.any (·.covers ⟨base+pos,len⟩)) do
    throw (IO.userError "missing original code, recipe or unwind directory")
  IO.println "unwind without dynamic relocations: all three ranges"
