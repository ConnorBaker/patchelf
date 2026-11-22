import ValidatedAdd
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for a in args do
    let src ← IO.FS.readBinFile a
    let showVal := fun (b : ByteArray) => (validateBytes b).mapError (·.message)
    let prior := ((RoleAppend.fromOriginal src "x".toUTF8).map fun q => (q.2.code,q.2.words.length,showVal q.1))
    let got := (RoleAppend.validatedOriginal src "x".toUTF8).map fun q => q.2.val.code
    IO.println s!"{a}: {repr (showVal src)}; {repr prior}; certified={repr got}"
