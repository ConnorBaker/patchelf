import EagerRunpath
open ElfDenotation Growth LocalRoles RoleCore
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names

def main (args : List String) : IO Unit := do
  let [profile,file,out,value] := args | throw (IO.userError "names|eager INPUT OUTPUT TEXT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let chars := value.toUTF8.data.toList
  if good : ∀ b ∈ chars, b ≠ 0 then
    let text : Text := ⟨chars,good⟩
    let result ← IO.ofExcept <| match profile with
      | "names" => RelocationNames.set src text
      | "eager" => EagerVersym.set src text
      | _ => .error "expected names or eager"
    IO.FS.writeBinFile out result.target.toByteArray
    IO.println (repr result.policy)
  else throw (IO.userError "embedded NUL")
