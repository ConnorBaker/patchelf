import RolePlacementOperations
open ElfDenotation Growth LocalRoles RoleCore

private def pathValue (text : String) : Except String RoleCore.Text :=
  let raw := text.toUTF8.data.toList
  if ok : ∀ b ∈ raw, b ≠ 0 then .ok ⟨raw,ok⟩ else .error "embedded NUL"

def main (args : List String) : IO Unit := do
  match args with
  | ["rehome",input,value,output] =>
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let result ← IO.ofExcept (RolePlacementOperations.rehome src (← IO.ofExcept (pathValue value)))
    IO.FS.writeBinFile output result.val.toByteArray
  | ["remove",input,output] =>
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let result ← IO.ofExcept (RolePlacementOperations.remove src)
    IO.FS.writeBinFile output result.val.target.toByteArray
  | _ => throw (IO.userError "rehome INPUT TEXT OUTPUT | remove INPUT OUTPUT")
