import QuerySupport
open ElfDenotation ElfDenotation.Symbols

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply one ELF file")
  let bytes ← IO.FS.readBinFile path
  let file : File bytes.size := ⟨fromByteArray bytes⟩
  let any : QueryContext := ⟨fun _ _ => true⟩
  for (name, ctx) in [("all", any), ("default", definedDefaultExport)] do
    for (label, a, b) in [("sysv/sysv", HashKind.sysv, HashKind.sysv),
        ("gnu/gnu", .gnu, .gnu), ("sysv/gnu", .sysv, .gnu)] do
      let result ← IO.ofExcept (equalQueries file file a b ctx ctx)
      IO.println s!"{name} {label} {result}"
