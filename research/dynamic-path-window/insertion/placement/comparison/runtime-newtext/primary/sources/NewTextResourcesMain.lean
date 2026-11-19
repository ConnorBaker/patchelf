import RuntimeNewTextSuccess
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval

def main (args : List String) : IO Unit := do
  let [input,path] := args | throw (IO.userError "expected INPUT PATH")
  let bytes := path.toUTF8.data.toList
  if clean : ∀b∈bytes,b≠0 then
    let text : RoleCore.Text := ⟨bytes,clean⟩
    let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let (order,h) ← IO.ofExcept (runtimeHeader source)
    let programs ← IO.ofExcept (readPrograms source order h)
    let payload ← IO.ofExcept (SharedDynamicFormat.decode owners source order programs)
    let [owner] := programs.filter (fun p=>p.kind.val==2) | throw (IO.userError "expected one DYNAMIC")
    let next ← IO.ofExcept (((Schema.readRow order (dynamic .elf64)
      (owner.offset.val+(payload.rows.length+1)*16)).run source).value)
    IO.println s!"resources={decide (RuntimeNewText.Resources source order h payload owner text next)}"
    IO.println s!"index={RuntimeNewText.poolIndex payload.pool text}"
    IO.println s!"rows={payload.rows.length}"
    match RuntimeNewText.set source text with
    | .error e => IO.println s!"construct=error:{e}"
    | .ok target =>
      let result ← IO.ofExcept (runtime target)
      IO.println s!"construct=ok;targetRows={result.rows.length}"
  else throw (IO.userError "NUL in request")
