import Patchelf.Elf.MappedPathSet
import Patchelf.CLI.PathSet
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [input, output, operation] := args | throw (IO.userError "expected input output operation")
  let src ← IO.FS.readBinFile input
  let source ← IO.ofExcept (pathNameSource src)
  let text := ("/new/" ++ String.ofList (List.replicate 151 'b')).toUTF8
  if operation == "emit" then
    let ordinary := Patchelf.CLI.PathSet.ordinary src text false 4096 false
    let out ← IO.ofExcept (MappedPathSet.chooseSet src source text false ordinary)
    IO.FS.writeBinFile output out
  else
    let some s := source | throw (IO.userError "missing roles")
    let out ← IO.FS.readBinFile output
    let _ ← IO.ofExcept (MappedPathSet.check src s text false out)
