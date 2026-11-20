import Patchelf.Elf.ClassPathSlot

open Patchelf.Elf.ClassView

def main (paths : List String) : IO Unit := do
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    match setClassPath bytes (ByteArray.mk #[0xff]) false none 4096 false with
    | .error reason => IO.println s!"{(System.FilePath.mk path).fileName}: refused {reason}"
    | .ok _ => IO.println s!"{(System.FilePath.mk path).fileName}: direct success"
