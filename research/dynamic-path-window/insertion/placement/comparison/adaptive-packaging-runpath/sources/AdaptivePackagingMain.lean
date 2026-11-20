import AdaptivePackagingRunpath
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let [input,text,middle,output] := args | throw (IO.userError "INPUT TEXT MIDDLE OUTPUT")
  if input == middle || input == output || middle == output then
    throw (IO.userError "use three distinct file paths")
  let raw := text.toUTF8.data.toList
  if good : ∀ byte ∈ raw, byte ≠ 0 then
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let result ← IO.ofExcept (AdaptivePackagingRunpath.run src ⟨raw,good⟩)
    IO.FS.writeBinFile middle result.middle.toByteArray
    IO.FS.writeBinFile output result.output.toByteArray
    IO.println result.policy
  else throw (IO.userError "embedded NUL")
