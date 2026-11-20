import Patchelf.Elf.Validate
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    let .ok pe := parse b | throw <| IO.userError "parse"
    IO.println s!"{file} sections={decide pe.elf.sectionsNonOverlapping} sht={decide pe.elf.shdrSectionDisjoint}"
