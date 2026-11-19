import SingleSourceNewText
open ElfDenotation Growth LocalRoles

def main (args : List String) : IO Unit := do
  let [input,output,path] := args | throw (IO.userError "expected INPUT OUTPUT PATH")
  let bytes := path.toUTF8.data.toList
  if clean : ∀ b ∈ bytes, b ≠ 0 then
    let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let target ← IO.ofExcept (SingleSourceNewText.set source ⟨bytes,clean⟩)
    IO.FS.writeBinFile output target.toByteArray
  else throw (IO.userError "NUL in request")
