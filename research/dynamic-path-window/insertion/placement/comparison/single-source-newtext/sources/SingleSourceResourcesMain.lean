import SingleSourceNewText
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval

def main (args : List String) : IO Unit := do
  let [input,path] := args | throw (IO.userError "expected INPUT PATH")
  let bytes := path.toUTF8.data.toList
  if clean : ∀b∈bytes,b≠0 then
    let text : RoleCore.Text := ⟨bytes,clean⟩
    let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
    match SingleSourceNewText.run source text with
    | .error reason => IO.println s!"resources=false\nconstruct=error:{reason}"
    | .ok result =>
      let target ← IO.ofExcept (runtime result.target)
      IO.println s!"resources=true\nindex={result.index.val}\nrows={result.old.rows.length}"
      IO.println s!"construct=ok;targetRows={target.rows.length}"
  else throw (IO.userError "NUL in request")
