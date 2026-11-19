import StrippedRemovalSource
open ElfDenotation Growth
def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected INPUT OUTPUT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  match StrippedRemoval.remove src with
  | .error msg => throw (IO.userError msg)
  | .ok dst => IO.FS.writeBinFile output dst.toByteArray
