import ThreePolicyAdmission
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let [file,value,middle,removed] := args | throw (IO.userError "INPUT TEXT MIDDLE REMOVED")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let raw := value.toUTF8.data.toList
  if valid : ∀ b ∈ raw, b ≠ 0 then
    let t : Text := ⟨raw,valid⟩
    let _ ← IO.ofExcept (ThreePolicyRemoval.discover src t)
    let set ← IO.ofExcept (RehomeChoice.set src t)
    IO.FS.writeBinFile middle set.target.toByteArray
    let current := Buffer.ofByteArray (← IO.FS.readBinFile middle)
    let del ← IO.ofExcept (StableRemoval.remove current)
    IO.FS.writeBinFile removed del.target.toByteArray
    match set.policy with
    | .pool policy => IO.println (repr policy)
    | .rehome _ _ => IO.println "rehome"
    IO.println (repr del.policy)
  else throw (IO.userError "embedded NUL")
