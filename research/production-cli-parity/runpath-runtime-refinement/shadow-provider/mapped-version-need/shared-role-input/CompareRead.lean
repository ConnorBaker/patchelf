import Patchelf.Elf.NeededSpelling

open Patchelf.Elf.NeededReplacement

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  for name in args.drop 1 do
    let dst ← IO.FS.readBinFile name
    let result := checkForeignNames src dst [("libchoice.so".toUTF8,"other.so".toUTF8)]
    IO.println (repr result)
