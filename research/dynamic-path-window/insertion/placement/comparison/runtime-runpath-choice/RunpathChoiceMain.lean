import RunpathChoice
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  match args with
  | ["read",file] =>
    let (paths,retained) ← IO.ofExcept (RunpathChoice.observe (Buffer.ofByteArray (← IO.FS.readBinFile file)))
    let display (refs : List (Nat × Text)) := refs.map fun (tag,text) => (tag,text.val.map UInt8.toNat)
    IO.println (repr (display paths,display retained))
  | ["set",file,out,value] =>
    let bytes := value.toUTF8.data.toList
    if clean : ∀ b ∈ bytes, b ≠ 0 then
      let result ← IO.ofExcept (RunpathChoice.set (Buffer.ofByteArray (← IO.FS.readBinFile file)) ⟨bytes,clean⟩)
      IO.FS.writeBinFile out result.target.toByteArray
      IO.println (repr result.policy)
    else throw (IO.userError "embedded NUL")
  | _ => throw (IO.userError "read FILE | set FILE OUTPUT TEXT")
