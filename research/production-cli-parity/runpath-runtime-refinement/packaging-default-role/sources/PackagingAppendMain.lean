import PackagingAppendUseful
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let (input,text,middle,output) ← match args with
    | [input,text,middle,output]
    | ["--runtime-relocations",input,text,middle,output] =>
      pure (input,text,middle,output)
    | _ => throw (IO.userError "[--runtime-relocations] INPUT TEXT MIDDLE OUTPUT")
  if input == middle || input == output || middle == output then
    throw (IO.userError "use three distinct file paths")
  let raw := text.toUTF8.data.toList
  if good : ∀ byte ∈ raw, byte ≠ 0 then
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let result ← IO.ofExcept (PackagingAppend.run src ⟨raw,good⟩)
    IO.FS.writeBinFile middle result.middle.toByteArray
    IO.FS.writeBinFile output result.output.toByteArray
    IO.println result.policy
  else throw (IO.userError "embedded NUL")
