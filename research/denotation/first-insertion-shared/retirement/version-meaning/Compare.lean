import Definition

open Editor.Dynamic

/-- Consumer-relative retention for one enrolled export. Either failing lookup refuses the comparison. -/
private def sameExport (src out symbol : ByteArray) : Except String Bool := do
  return (← FirstPathDefinition.observe src symbol) == (← FirstPathDefinition.observe out symbol)

private def check : IO Unit := do
  let read := IO.FS.readBinFile
  let symbol := "exported_api".toUTF8
  let orig ← read "vexe-lld"
  let moved ← read "upstream-edited"
  unless ← IO.ofExcept (sameExport orig moved symbol) do throw (IO.userError "export changed on relocation")
  let a ← read "version-one"
  let b ← read "version-two"
  unless (← IO.ofExcept (observe a)) == (← IO.ofExcept (observe b)) &&
      (← IO.ofExcept (retainedOperands a)) == (← IO.ofExcept (retainedOperands b)) do
    throw (IO.userError "original name or numeric observations differ")
  if ← IO.ofExcept (sameExport a b symbol) then throw (IO.userError "export association was lost")
  for (file,version) in [(orig,"MYAPP_1.0"),(moved,"MYAPP_1.0"),(a,"MYAPP_1.0"),(b,"MYAPP_2.0")] do
    let (name,actual,hash,value) ← IO.ofExcept (FirstPathDefinition.observe file symbol)
    unless actual == version.toUTF8 do throw (IO.userError "unexpected version")
    IO.println s!"{String.fromUTF8! name} {version} {hash} {value}"

#eval check
