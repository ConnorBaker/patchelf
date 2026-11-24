import Reback
open Editor

def main (args : List String) : IO Unit := do
  let [op,input,dest,value] := args | throw (IO.userError "OP SRC DEST NAME")
  let src ← IO.FS.readBinFile input
  let tag ← match op with | "soname" => pure 14 | "needed" => pure 1 | _ => throw (IO.userError "unknown request")
  let out ← IO.ofExcept (Reback.prepend src tag value.toUTF8)
  IO.FS.writeBinFile dest out
