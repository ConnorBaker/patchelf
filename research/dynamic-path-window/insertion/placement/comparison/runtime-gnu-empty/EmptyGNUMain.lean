import RuntimeEmptyGNU
open ElfDenotation

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "INPUT")
  let src := Growth.Buffer.ofByteArray (← IO.FS.readBinFile path)
  let found ← IO.ofExcept (RuntimeEmptyGNU.observe src)
  IO.println (repr found)
