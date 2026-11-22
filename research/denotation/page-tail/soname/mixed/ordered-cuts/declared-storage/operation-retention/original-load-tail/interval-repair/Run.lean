import TailRepair
open TailFrame
def main (args : List String) : IO Unit := do
  let [src,layout,destination] := args | throw (IO.userError "source layout output")
  let src ← IO.FS.readBinFile src
  let b ← IO.FS.readBinFile layout
  let out ← IO.ofExcept (repair src b)
  IO.FS.writeBinFile destination out.val
