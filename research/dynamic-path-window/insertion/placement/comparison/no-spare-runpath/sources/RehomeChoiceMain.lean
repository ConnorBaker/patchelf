import RehomeChoice
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let [input,output,value] := args | throw (IO.userError "INPUT OUTPUT TEXT")
  let bytes := value.toUTF8.data.toList
  if valid : ∀ b ∈ bytes, b ≠ 0 then
    let result ← IO.ofExcept (RehomeChoice.set (Buffer.ofByteArray (← IO.FS.readBinFile input)) ⟨bytes,valid⟩)
    IO.FS.writeBinFile output result.target.toByteArray
    match result.policy with
    | .pool policy => IO.println (repr policy)
    | .rehome q _ => IO.println s!"rehome watch={q.watch.address}/{q.watch.size}"
  else throw (IO.userError "embedded NUL")
