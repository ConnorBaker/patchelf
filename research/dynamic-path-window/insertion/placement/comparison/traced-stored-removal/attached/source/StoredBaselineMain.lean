import StoredBaseline
open ElfDenotation Growth LocalRoles RoleCore
private def input (file : String) := Buffer.ofByteArray <$> IO.FS.readBinFile file
private def text (value : String) : IO Text := do
  let raw := value.toUTF8.data.toList
  if clean : ∀ b ∈ raw, b ≠ 0 then return ⟨raw,clean⟩ else throw (IO.userError "embedded NUL")
def main (args : List String) : IO Unit := do
  match args with
  | ["compose",file,value,middle,removed] =>
    let result ← IO.ofExcept (StoredBaseline.run (← input file) (← text value))
    IO.FS.writeBinFile middle result.set.target.toByteArray
    IO.FS.writeBinFile removed result.removed.target.toByteArray
  | ["remove",file,output] =>
    let result ← IO.ofExcept (StableRemoval.remove (← input file))
    IO.FS.writeBinFile output result.target.toByteArray
  | _ => throw (IO.userError "compose INPUT TEXT MIDDLE REMOVED | remove INPUT OUTPUT")
