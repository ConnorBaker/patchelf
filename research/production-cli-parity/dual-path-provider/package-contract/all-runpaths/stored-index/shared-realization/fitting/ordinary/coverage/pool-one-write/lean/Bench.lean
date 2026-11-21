import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "SOURCE OUTPUT")
  let src ← IO.FS.readBinFile input
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "original missing")
  let raw := "$ORIGIN/../lib".toUTF8
  for _ in [:3] do
    let t ← IO.monoNanosNow
    let out ← IO.ofExcept (moveRawPool src s raw true)
    let u ← IO.monoNanosNow
    let checked ← IO.ofExcept (check src s raw true out)
    let v ← IO.monoNanosNow
    IO.FS.writeBinFile output checked
    IO.println s!"{(u-t)/1000000} {(v-u)/1000000}"
