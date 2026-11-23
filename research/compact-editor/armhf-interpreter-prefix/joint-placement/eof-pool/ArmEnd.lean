import Editor.Dynamic
open Editor.Dynamic
def main (as : List String) : IO Unit := do
  let [src,out] := as | throw (IO.userError "placed input and output")
  IO.FS.writeBinFile out (← IO.ofExcept (prependNames (← IO.FS.readBinFile src) 29 ["/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8] (some 4096)))
