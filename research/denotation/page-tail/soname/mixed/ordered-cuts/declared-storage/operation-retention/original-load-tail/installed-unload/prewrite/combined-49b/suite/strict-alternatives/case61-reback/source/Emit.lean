import Patchelf.Elf.RebackPath
open Patchelf.Elf.ClassView
def main (files : List String) : IO Unit := do
  for f in files do
    IO.FS.writeBinFile (f++".proposal") (← IO.ofExcept (rebackPath (←IO.FS.readBinFile f) "/x".toUTF8 false))
