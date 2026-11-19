import CheckedTrailingRemoval
open ElfDenotation Growth

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "INPUT OUTPUT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  match TrailingPathRemoval.realize source with
  | .error e => throw (IO.userError e)
  | .ok target =>
    IO.FS.writeBinFile output target.val.toByteArray
    IO.println s!"effect=certified;sameSize={source.size==target.val.size}"
