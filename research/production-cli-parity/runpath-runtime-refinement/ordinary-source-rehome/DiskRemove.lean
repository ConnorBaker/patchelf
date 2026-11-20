import RolePlacementOperations
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw (IO.userError "expected middle and removed files")
  let b := Buffer.ofByteArray (← IO.FS.readBinFile src)
  let r ← IO.ofExcept (RolePlacementOperations.remove b)
  IO.FS.writeBinFile dst r.val.target.toByteArray
