import Reback
open Editor

def main (args : List String) : IO Unit := do
  let [input,dest,path] := args | throw (IO.userError "input dest path")
  let src ← IO.FS.readBinFile input
  let (old,back) ← IO.ofExcept (Reback.copyLoad src)
  let out ← IO.ofExcept (Dynamic.insertName back 29 path.toUTF8 none)
  unless old.bytes out == old.bytes src do throw (IO.userError "changed original table")
  IO.FS.writeBinFile dest out
