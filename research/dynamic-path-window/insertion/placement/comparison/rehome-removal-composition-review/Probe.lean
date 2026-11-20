import RehomeCompositionAdmission
open ElfDenotation Growth LocalRoles RoleCore
private def status (x : Except String α) := match x with | .error e => e | .ok _ => "ok"
def main (args : List String) : IO Unit := do
  let [file,value] := args | throw (IO.userError "need input and text")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let bytes := value.toUTF8.data.toList
  if h : ∀ b ∈ bytes, b ≠ 0 then
    let t : Text := ⟨bytes,h⟩
    IO.println s!"insertion={status (RehomeChoice.qualify src t)}"
    IO.println s!"composition={status (RehomeRemoval.discover src t)}"
  else throw (IO.userError "embedded NUL")
