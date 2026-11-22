import Prepared
open Patchelf Elf CLI OrdinaryImage
def main (args : List String) : IO Unit := do
  let [file,raw,dest] := args | throw (IO.userError "FILE REQUEST OUTPUT")
  match classify (← IO.FS.readBinFile file) raw.toUTF8 dest file with
  | .error why => throw (IO.userError why)
  | .ok p => IO.println s!"prepared {p.result.final.clean.size} bytes (cut {p.result.cut.cut})"
             IO.FS.writeBinFile dest p.result.final.clean
