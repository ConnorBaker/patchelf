import IndependentRemoval
open ElfDenotation Growth
def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "INPUT OUTPUT")
  let r ← IO.ofExcept (CommonRemoval.remove (Buffer.ofByteArray (← IO.FS.readBinFile input)))
  IO.FS.writeBinFile output r.target.toByteArray
  IO.println (repr r.policy)
