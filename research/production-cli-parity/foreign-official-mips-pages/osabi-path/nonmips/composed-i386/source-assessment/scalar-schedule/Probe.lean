import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView

def main (argv : List String) : IO Unit := do
  let base : System.FilePath := argv.head!
  let src ← IO.FS.readBinFile (base/"source")
  let src := src.set! 7 3
  for (name,b,t,tag) in [("ordinary",src,"$ORIGIN/libs".toUTF8,29),
      ("forced",src,"$ORIGIN/libs".toUTF8,15),("empty",src,ByteArray.empty,29),
      ("unrepresentable",src,"x".toUTF8,2^32),
      ("already",src.set! (0x544+24*8) 15,"x".toUTF8,29)] do
    match insertDynamicString b t tag false none 4096 false with
    | .ok out => IO.FS.writeBinFile (base/name) out
    | .error e => IO.FS.writeFile (base/name) e
