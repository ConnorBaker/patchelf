import RunThenRemove
open ElfDenotation Growth LocalRoles RoleCore
def main (args : List String) : IO Unit := do
  let [file,value,middle,removed] := args | throw (IO.userError "INPUT TEXT MIDDLE REMOVED")
  let raw := value.toUTF8.data.toList
  if valid : ∀ b ∈ raw, b ≠ 0 then
    let result ← IO.ofExcept (ThreePolicyRemoval.run (Buffer.ofByteArray (← IO.FS.readBinFile file)) ⟨raw,valid⟩)
    IO.FS.writeBinFile middle result.set.target.toByteArray
    IO.FS.writeBinFile removed result.removed.target.toByteArray
  else throw (IO.userError "embedded NUL")
