import Query
open ElfDenotation ElfDenotation.Symbols
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply one ELF")
  let bs ← IO.FS.readBinFile path
  let file : File bs.size := ⟨fromByteArray bs⟩
  let v ← IO.ofExcept (Symbols.discover file)
  for text in ["alpha","beta","dual","absent"] do
    let q := text.toUTF8.data.toList
    for (label,ctx) in [("any",⟨fun _ _ => true⟩),("default",definedDefaultExport)] do
      let sysv ← IO.ofExcept (lookupAt v file .sysv ctx q)
      let gnu ← IO.ofExcept (lookupAt v file .gnu ctx q)
      IO.println s!"{text} {label} {sysv} {gnu}"
