import Editor.Dynamic

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected original and output")
  let src ← IO.FS.readBinFile input
  let bytes ← IO.ofExcept (Editor.Dynamic.jointPathFlags src 29 "$ORIGIN/private".toUTF8 none)
  IO.FS.writeBinFile output bytes
