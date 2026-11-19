import SingleSourceRetained
open ElfDenotation Growth LocalRoles

def main (args : List String) : IO Unit := do
  let [input,output,path] := args | throw (IO.userError "SOURCE OUTPUT TEXT")
  let bytes := path.toUTF8.data.toList
  if clean : ∀ b ∈ bytes, b ≠ 0 then
    let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let target ← IO.ofExcept (SingleSourceRetained.set source ⟨bytes,clean⟩)
    IO.FS.writeBinFile output target.toByteArray
    IO.println "source-elected-retained-admission=ok;actual-one-pass-set=ok"
  else throw (IO.userError "NUL")
