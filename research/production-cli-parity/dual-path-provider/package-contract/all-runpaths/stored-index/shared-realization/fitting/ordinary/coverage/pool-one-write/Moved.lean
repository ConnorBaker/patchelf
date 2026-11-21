import Patchelf.Elf.MappedPathSet

open Patchelf.Elf ClassView MappedPathSet

def main (args : List String) : IO Unit := do
  let [original,moved,cleaned] := args | throw (IO.userError "original, raw destination, cleaned destination")
  let src ← IO.FS.readBinFile original
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original roles")
  let text := "$ORIGIN/../lib".toUTF8
  let raw ← IO.ofExcept (moveRawPool src s text true)
  IO.FS.writeBinFile moved raw
  let final ← IO.ofExcept (cleanup src s raw (moved := true))
  let _ ← IO.ofExcept (check src s text true final)
  IO.FS.writeBinFile cleaned final
