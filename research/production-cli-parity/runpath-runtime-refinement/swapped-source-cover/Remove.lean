import RolePlacementOperations
open ElfDenotation Growth LocalRoles
def main (args : List String) : IO Unit := do
  let [src,target] := args | throw (IO.userError "INPUT OUTPUT")
  let result ← IO.ofExcept (RolePlacementOperations.remove (Buffer.ofByteArray (← IO.FS.readBinFile src)))
  IO.FS.writeBinFile target result.val.target.toByteArray
