import Enroll
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.Research.FittingSlot
def main (args : List String) : IO Unit := do
  for path in args do
    let b ← IO.FS.readBinFile path
    let e := (← IO.ofExcept ((parse b).mapError reprStr)).elf
    let v ← IO.ofExcept ((ofElfFile e).mapError reprStr)
    IO.println s!"{path}: certified original fields: {(certify e v).isSome}; encodeBody original = source: {encodeBody e == b}"
