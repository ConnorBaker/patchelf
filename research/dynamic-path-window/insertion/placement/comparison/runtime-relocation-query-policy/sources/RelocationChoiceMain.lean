import RelocationChoice
open ElfDenotation Growth LocalRoles RoleCore
instance : ElfDenotation.RelocationNames.QueryPolicy := ElfDenotation.RelocationNames.aarch64Names
def main (args : List String) : IO Unit := do
  match args with
  | [file,out,value] =>
    let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
    let chars := value.toUTF8.data.toList
    if good : ∀ b ∈ chars,b ≠ 0 then
      let result ← IO.ofExcept (RelocationNames.set src ⟨chars,good⟩)
      IO.FS.writeBinFile out result.target.toByteArray
      IO.println (repr result.policy)
    else throw (IO.userError "embedded NUL")
  | _ => throw (IO.userError "INPUT OUTPUT TEXT")
