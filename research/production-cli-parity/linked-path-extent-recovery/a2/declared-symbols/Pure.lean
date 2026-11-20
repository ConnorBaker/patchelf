import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let src :: out :: rest := args | return
  let bs ← IO.FS.readBinFile src
  let target ← IO.ofExcept (RuntimePathStop.remove bs)
  IO.FS.writeBinFile out target
  let lower := StoredRunpath.removePreferred bs
  let names := StoredRunpath.observe bs
  IO.println s!"{src} preferredOK={lower.isOk} sourceNamesOK={names.isOk} equalWriters={lower.toOption == some target}"
  main rest
