import Patchelf.CLI.Flags
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for f in args do
    let b ← IO.FS.readBinFile f
    let e ← IO.ofExcept ((parse b).mapError reprStr)
    let check := match validateBytes b with
      | .ok _ => "accepted"
      | .error err => reprStr err
    IO.println (repr (f,check,decide e.elf.sectionsNonOverlapping,decide e.elf.shdrSectionDisjoint,decide e.elf.phdrSectionDisjoint))
