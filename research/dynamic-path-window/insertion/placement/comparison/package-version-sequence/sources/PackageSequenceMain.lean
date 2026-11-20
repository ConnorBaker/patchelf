import PackageSequence
open ElfDenotation Growth LocalRoles RoleCore PackageVersions

def main (args : List String) : IO Unit := do
  let [file,value,middle,output] := args | throw (IO.userError "INPUT RUNPATH MIDDLE OUTPUT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let chars := value.toUTF8.data.toList
  if clean : ∀ b ∈ chars, b ≠ 0 then
    let result ← IO.ofExcept (runPackageSequence src ⟨chars,clean⟩)
    IO.FS.writeBinFile middle result.middle.toByteArray
    IO.FS.writeBinFile output result.output.toByteArray
  else throw (IO.userError "embedded NUL")
