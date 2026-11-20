import EagerRehomeSequence
open ElfDenotation Growth LocalRoles RoleCore PackageVersions

def main (args : List String) : IO Unit := do
  let [watch,file,value] := args | throw (IO.userError "adjacent|jmprel INPUT RUNPATH")
  let policy ← match watch with
    | "adjacent" => pure InsertionContext.WatchPolicy.adjacent
    | "jmprel" => pure InsertionContext.WatchPolicy.jmprel
    | _ => throw (IO.userError "unknown watch policy")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let chars := value.toUTF8.data.toList
  if clean : ∀ b ∈ chars, b ≠ 0 then
    let a ← IO.ofExcept (qualifyPackageSequenceFor policy src ⟨chars,clean⟩ EagerPlaced.policy)
    have _success := package_sequence_useful a
    IO.println s!"source sequence ready; watch={a.placement.watch.address},{a.placement.watch.size}"
  else throw (IO.userError "embedded NUL")
