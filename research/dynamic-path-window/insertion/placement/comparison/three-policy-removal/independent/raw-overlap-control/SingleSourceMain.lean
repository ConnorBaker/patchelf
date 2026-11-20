import SingleSourceNewText
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval

def main (args : List String) : IO Unit := do
  let [input,output,path] := args | throw (IO.userError "expected INPUT OUTPUT PATH")
  let bytes := path.toUTF8.data.toList
  if clean : ∀b∈bytes,b≠0 then
    let text : RoleCore.Text := ⟨bytes,clean⟩
    let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let target ← IO.ofExcept (SingleSourceNewText.run source text)
    IO.FS.writeBinFile output target.target.toByteArray
    IO.println s!"certified=true;index={target.index.val};oldRows={target.old.rows.length}"
  else throw (IO.userError "NUL in request")
