import Source
open Editor Header LoadWindow
def main (args : List String) : IO Unit := do
  let [src,out,request] := args | throw (IO.userError "source output tag")
  let row := if request == "debug" then (21,0) else (0x6ffffffb,2048)
  let original ← IO.FS.readBinFile src
  let ⟨old,predicted,_⟩ ← IO.ofExcept (source original row)
  let (_,final) ← IO.ofExcept (Section.rows (← IO.FS.readBinFile out) true)
  unless predicted = final do throw (IO.userError "different actual program directory")
  IO.println s!"source predicts all {old.size} ordered rows, identical mapped reads on {pageSizes.filter (compatible old)}"
