import RuntimeTrailingRemoval
open ElfDenotation Growth RuntimeTrailingRemoval

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected INPUT OUTPUT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let target ← IO.ofExcept (remove source)
  IO.FS.writeBinFile output target.toByteArray
