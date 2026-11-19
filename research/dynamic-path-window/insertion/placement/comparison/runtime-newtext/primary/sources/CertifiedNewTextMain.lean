import RuntimeNewTextCertificate
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval

def main (args : List String) : IO Unit := do
  let [input,output,path] := args | throw (IO.userError "expected INPUT OUTPUT PATH")
  let bytes := path.toUTF8.data.toList
  if clean : ∀b∈bytes,b≠0 then
    let text : RoleCore.Text := ⟨bytes,clean⟩
    let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let head ← IO.ofExcept (MonadAttach.attach (runtimeHeader source))
    let order := head.val.1
    let h := head.val.2
    let table ← IO.ofExcept (MonadAttach.attach (readPrograms source order h))
    let programs := table.val
    let parsed ← IO.ofExcept (MonadAttach.attach (SharedDynamicFormat.decode owners source order programs))
    let payload := parsed.val
    match selected : programs.filter (fun p=>p.kind.val==2) with
    | [owner] =>
      let next ← IO.ofExcept (((Schema.readRow order (dynamic .elf64)
        (owner.offset.val+(payload.rows.length+1)*16)).run source).value)
      if resources : RuntimeNewText.Resources source order h payload owner text next then
        let target := RuntimeNewText.certified head.property table.property parsed.property selected resources
        IO.FS.writeBinFile output target.val.toByteArray
        IO.println s!"certified=true;index={RuntimeNewText.poolIndex payload.pool text};oldRows={payload.rows.length}"
      else throw (IO.userError "source outside new-text runtime profile")
    | _ => throw (IO.userError "expected one DYNAMIC")
  else throw (IO.userError "NUL in request")
