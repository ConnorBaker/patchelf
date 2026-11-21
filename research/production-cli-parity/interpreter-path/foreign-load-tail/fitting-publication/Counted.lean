import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [a,b,c] := args | throw <| IO.userError "source target operand"
  let src ← IO.FS.readBinFile a
  let out ← IO.FS.readBinFile b
  let path ← IO.FS.readBinFile c
  let v ← IO.ofExcept <| view out
  IO.println <| repr (v.kernelInterpreter out, interpreterWorldValues v out fun layers va =>
    v.runtimeBytes (some layers) out va ((InterpSection.visible path).size+1))
  IO.println <| repr (checkInterpreterNames src out path)
