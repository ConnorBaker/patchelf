import PackageSequence
open ElfDenotation Growth LocalRoles RoleCore PackageVersions
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "two files required")
  let x := PackageVersions.observe (Buffer.ofByteArray (← IO.FS.readBinFile a))
  let y := PackageVersions.observe (Buffer.ofByteArray (← IO.FS.readBinFile b))
  IO.println (repr (decide (x.toOption = y.toOption), x.isOk, y.isOk))
