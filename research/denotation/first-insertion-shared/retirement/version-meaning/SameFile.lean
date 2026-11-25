import Definition

open Editor.Dynamic

private def check (file : String) (original : Nat) : IO Unit := do
  let bytes ← IO.FS.readBinFile file
  let (symbol, version, hash, value) ← IO.ofExcept (FirstPathDefinition.observe bytes "exported_api".toUTF8)
  unless symbol == "exported_api".toUTF8 && version == "MYAPP_1.0".toUTF8 do
    throw (IO.userError "unexpected export")
  let numbered ← IO.ofExcept (retainedOperands bytes)
  let [(_,va)] := numbered.filter (·.1 == 0x6ffffffc) | throw (IO.userError "expected unique VERDEF")
  unless (va == original) == (file == "vexe-lld") do throw (IO.userError "unexpected relocation")
  IO.println s!"{file} {String.fromUTF8! symbol} {String.fromUTF8! version} {hash} {value} {va}"

#eval ["vexe-lld", "callback", "upstream-edited"].forM (check · 0x2003d8)
