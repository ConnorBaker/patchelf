import EagerRehomeSequence
open ElfDenotation Growth LocalRoles RoleCore PackageVersions

def main (args : List String) : IO Unit := do
  let [watch,file,value,middle,output] := args |
    throw (IO.userError "adjacent|jmprel INPUT RUNPATH MIDDLE OUTPUT")
  let policy ← match watch with
    | "adjacent" => pure InsertionContext.WatchPolicy.adjacent
    | "jmprel" => pure InsertionContext.WatchPolicy.jmprel
    | _ => throw (IO.userError "unknown watch policy")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let chars := value.toUTF8.data.toList
  if clean : ∀ b ∈ chars, b ≠ 0 then
    let result ← IO.ofExcept (runPackageSequenceFor policy src ⟨chars,clean⟩ EagerPlaced.policy)
    IO.FS.writeBinFile middle result.middle.toByteArray
    IO.FS.writeBinFile output result.output.toByteArray
  else throw (IO.userError "embedded NUL")
