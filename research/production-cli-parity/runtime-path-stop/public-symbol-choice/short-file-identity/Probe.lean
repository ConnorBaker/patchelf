import Patchelf.Elf.PathlessMemory
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let ordinary := (pathNameSource src).map fun _ => ()
    IO.println s!"{path}\t{repr ordinary}\t{repr (pathlessMemory src)}"
