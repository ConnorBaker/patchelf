import StoredSource
open Patchelf Elf ClassView CLI RoleAppend
def main (args : List String) : IO UInt32 := do
  let [src,dest] := args | return 2
  match fromOriginal (← IO.FS.readBinFile src) "x".toUTF8 with
  | .error msg => IO.println ("refused: " ++ msg)
  | .ok out => IO.FS.writeBinFile dest out.1; IO.println "stored certified"
  return (0 : UInt32)
