import NamedValidation
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for x in args do
    let src ← IO.FS.readBinFile x
    let result := do
      let ⟨_,r⟩ ← RoleAppend.fromOriginal src "x".toUTF8
      let n ← RoleAppend.typedNames src r
      return (← Patchelf.CLI.Run.dynStrings n.parsed.elf .runpath).map String.fromUTF8?
    IO.println s!"{x} {repr result}"
